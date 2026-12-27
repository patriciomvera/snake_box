import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s43046 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 3227941) (lf 134156257230956) (lf 548875)) (node (lf 128104447402149) (lf 1144014369366499382) (lf 128104447402149) (lf 128104447402149)) (node (lf 128106595131529) (lf 7748326142271943819276) (lf 128106595131529) (lf 128106595131529)) (node (lf 17114587351) (lf 9002758787979561713686) (lf 17114587351) (lf 17114587351))) (node (node (lf 95118293082253) (lf 3195219) (lf 95118293082253) (lf 95118293082253)) (node (lf 16174686383) (lf 7527091316375616405520) (lf 16174686383) (lf 16174686383)) (node (lf 12322848423588720623686) (lf 1163278) (lf 12322848423588720623686) (lf 12322848423588720623686)) (node (lf 13429788191944845393964) (lf 108861986488346) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 1252047979033067543) (lf 3416479) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 16711622825) (lf 5534662808028219293704) (lf 16711622825) (lf 16711622825)) (node (lf 134704738771155) (lf 8707809036785230168078) (lf 134704738771155) (lf 134704738771155)) (node (lf 9372063017957968363702) (lf 7453367402570055188518) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 990895282651873420) (lf 1144001175226966046) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 581699) (lf 8707754990291166740488) (lf 581699) (lf 581699)) (node (lf 16711884953) (lf 108864805060676) (lf 16711884953) (lf 16711884953)) (node (lf 2089087) (lf 9224480030123436720196) (lf 2089087) (lf 2089087)))) (node (node (node (lf 9597689991) (lf 3195187) (lf 9597689991) (lf 9597689991)) (node (lf 8560118005452542083208) (lf 954875284275494988) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 50033081278475) (lf 8707610877302113878028) (lf 50033081278475) (lf 50033081278475)) (node (lf 1892547) (lf 7748542320551616135190) (lf 1892547) (lf 1892547))) (node (node (lf 43433863553039) (lf 3440993) (lf 43433863553039) (lf 43433863553039)) (node (lf 7852171301) (lf 8043600154838469885976) (lf 7852171301) (lf 7852171301)) (node (lf 5436465225) (lf 6125012664882062114830) (lf 5436465225) (lf 5436465225)) (node (lf 132507057660081) (lf 129752707727386) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 7896026205551422750854) (lf 954842291477438480) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1126004373065261210) (lf 107761266884616) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 65426781003847) (lf 9224470993237368012814) (lf 65426781003847) (lf 65426781003847)) (node (lf 136905775456441) (lf 9076707902657212792870) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 122606218043535) (lf 810742495423397932) (lf 122606218043535) (lf 122606218043535)) (node (lf 117111747289221) (lf 9003056017858387312648) (lf 117111747289221) (lf 117111747289221)) (node (lf 122610245066907) (lf 137452242026566) (lf 122610245066907) (lf 122610245066907)) (node (lf 3227907) (lf 9003056051943247773766) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1188989886728962057) (lf 3473729) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 11611185293) (lf 963886874261880899) (lf 11611185293) (lf 11611185293)) (node (lf 42336231399437) (lf 9002902897670079692812) (lf 42336231399437) (lf 42336231399437)) (node (lf 1621361843598065704) (lf 137449020801046) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 783713206245908614) (lf 3178861) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 3691307031) (lf 7896017198347805163550) (lf 3691307031) (lf 3691307031)) (node (lf 14027399313) (lf 7231871352502177021966) (lf 14027399313) (lf 14027399313)) (node (lf 66528305913909) (lf 7305793448880598712356) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 50029859676187) (lf 954870333587488792) (lf 50029859676187) (lf 50029859676187)) (node (lf 16980091061) (lf 7748326140072920563720) (lf 16980091061) (lf 16980091061)) (node (lf 122609976631447) (lf 91269800181786) (lf 122609976631447) (lf 122609976631447)) (node (lf 67627146502203) (lf 9224480013630762303526) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 98967590600869) (lf 918829986596020270) (lf 98967590600869) (lf 98967590600869)) (node (lf 118210990497927) (lf 7453124193896525578252) (lf 118210990497927) (lf 118210990497927)) (node (lf 8389369947) (lf 134155988795496) (lf 8389369947) (lf 8389369947)) (node (lf 3178765) (lf 9224317903835385970762) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1812062219) (lf 3408201) (lf 1812062219) (lf 1812062219)) (node (lf 11745419407) (lf 1117012562409111619) (lf 11745419407) (lf 11745419407)) (node (lf 114912724033677) (lf 9224416948942327840780) (lf 114912724033677) (lf 114912724033677)) (node (lf 7315742795) (lf 9002758790178584969242) (lf 7315742795) (lf 7315742795))) (node (node (lf 114908697043081) (lf 3228023) (lf 114908697043081) (lf 114908697043081)) (node (lf 1107989974220062870) (lf 7822239241346715402292) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 133605092909203) (lf 9224254820455253835790) (lf 133605092909203) (lf 133605092909203)) (node (lf 69827109511255) (lf 111061680865316) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 120409073901723) (lf 1080949679992627228) (lf 120409073901723) (lf 120409073901723)) (node (lf 12819292319) (lf 8707610875103090622472) (lf 12819292319) (lf 12819292319)) (node (lf 5973401673) (lf 127554355527716) (lf 5973401673) (lf 5973401673)) (node (lf 2072701) (lf 8560235113882099269700) (lf 2072701) (lf 2072701))) (node (node (lf 1035927981531660455) (lf 1080962874132160564) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 99135754491495030974873608) (lf 129751768203276) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 16980353181) (lf 8707556839604143472662) (lf 16980353181) (lf 16980353181)) (node (lf 3522841) (lf 8707908153360427843666) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 1597573) (lf 3162407) (lf 9224480052113669275756) (lf 1597573)) (node (lf 128105521160359) (lf 981891933633462330) (lf 128105521160359) (lf 128105521160359)) (node (lf 7969930299079227113608) (lf 9002704739286475030540) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 17114587295) (lf 7748515298953851863062) (lf 17114587295) (lf 17114587295))) (node (node (lf 112710479093893) (lf 3342675) (lf 112710479093893) (lf 112710479093893)) (node (lf 11879653521) (lf 7822320286348798918672) (lf 11879653521) (lf 11879653521)) (node (lf 122609439695047) (lf 5682272792713718054926) (lf 122609439695047) (lf 122609439695047)) (node (lf 139104127393965) (lf 111061009776666) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 118208171548823) (lf 3383707) (lf 118208171548823) (lf 118208171548823)) (node (lf 4094124059) (lf 7305550239107557474312) (lf 4094124059) (lf 4094124059)) (node (lf 134704738771141) (lf 9224317870850037137422) (lf 134704738771141) (lf 134704738771141)) (node (lf 9372058511608756486326) (lf 9076680881059448520742) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 52228882915343) (lf 819747495654899752) (lf 52228882915343) (lf 52228882915343)) (node (lf 1630403) (lf 7748542312855034740744) (lf 1630403) (lf 1630403)) (node (lf 50033349713947) (lf 129755526299716) (lf 50033349713947) (lf 50033349713947)) (node (lf 140204578889951) (lf 111063962566726) (lf 140204578889951) (lf 140204578889951)))) (node (node (node (lf 10134610055) (lf 3424565) (lf 10134610055) (lf 10134610055)) (node (lf 12483674284) (lf 1080976068271767619) (lf 12483674284) (lf 12483674284)) (node (lf 99739700883462732043010058) (lf 7305793435686459179020) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15638257863) (lf 9002920917566147346454) (lf 15638257863) (lf 15638257863))) (node (node (lf 43433863667727) (lf 3162467) (lf 43433863667727) (lf 43433863667727)) (node (lf 103366442524836) (lf 6641539521041959993372) (lf 103366442524836) (lf 103366442524836)) (node (lf 5436448785) (lf 8559982882616152113166) (lf 5436448785) (lf 5436448785)) (node (lf 132506722107568) (lf 134150754304026) (lf 132506722107568) (lf 132506722107568))) (node (node (lf 1261056277933662216) (lf 1116971880478695440) (lf 1261056277933662216) (lf 1261056277933662216)) (node (lf 4094124061) (lf 127552476479496) (lf 4094124061) (lf 4094124061)) (node (lf 103367511432038939215151174) (lf 91269531746326) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 136905641107641) (lf 8707908129171172032550) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 999903581552459926) (lf 918828887084392492) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 954873085387358340) (lf 9224434961141814099976) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 120410684874907) (lf 1654858) (lf 120410684874907) (lf 120410684874907)) (node (lf 3293443) (lf 9224434995226674561094) (lf 3293443) (lf 3293443)))) (node (node (node (lf 110511187435657) (lf 3178821) (lf 110511187435657) (lf 110511187435657)) (node (lf 15906218125) (lf 1080980471888609364) (lf 15906218125) (lf 15906218125)) (node (lf 100344827939109294114947140) (lf 8707773006888699510796) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 136904835915977) (lf 7231862351899992031258) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 927837191354310790) (lf 3342701) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 93696104730989123407757334) (lf 9371765731446508404766) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 50033618231379) (lf 91268994875406) (lf 50033618231379) (lf 50033618231379)) (node (lf 1675407238955171892) (lf 107763145932836) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 50031738740763) (lf 711654507528044572) (lf 50031738740763) (lf 50031738740763)) (node (lf 1564735) (lf 9002704737087451774984) (lf 1564735) (lf 1564735)) (node (lf 135804653068487) (lf 115459056353306) (lf 135804653068487) (lf 135804653068487)) (node (lf 13946297033705294348346) (lf 8707755023276515573828) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 1368103) (lf 981891932828155950) (lf 1368103) (lf 1368103)) (node (lf 127008023044231) (lf 9002650696090946486284) (lf 127008023044231) (lf 127008023044231)) (node (lf 6241820701) (lf 134156257230956) (lf 6241820701) (lf 6241820701)) (node (lf 3211535) (lf 9076843030437243453514) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1155085) (lf 3539273) (lf 1155085) (lf 1155085)) (node (lf 1450033) (lf 1117024657037197379) (lf 1450033) (lf 1450033)) (node (lf 130305886822541) (lf 137448349712396) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129722712141) (lf 7453367395972985421850) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 936845489248256136) (lf 3342711) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 3825639449) (lf 8043681236124437119030) (lf 3825639449) (lf 3825639449)) (node (lf 8929188018558074372242) (lf 108861181181966) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1684412239320891446) (lf 8560235096289913225252) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 981886983952629915) (lf 878300893987373086) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 17114325151) (lf 9224119709167897591816) (lf 17114325151) (lf 17114325151)) (node (lf 8120901705) (lf 135250937036836) (lf 8120901705) (lf 8120901705)) (node (lf 14020088509751603462204) (lf 8707908145663846449220) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 1384489) (lf 1135014320561684532) (lf 1384489) (lf 1384489)) (node (lf 119310502125765) (lf 137448349712396) (lf 119310502125765) (lf 119310502125765)) (node (lf 8523604059) (lf 9224065673668950442006) (lf 8523604059) (lf 8523604059)) (node (lf 3293467) (lf 129756465823826) (lf 3293467) (lf 3293467))))) (node (node (node (node (lf 106662426886276) (lf 3326247) (lf 106662426886276) (lf 106662426886276)) (node (lf 101716168319113) (lf 1144016568389754938) (lf 101716168319113) (lf 101716168319113)) (node (lf 8560262142083443753096) (lf 7748371178268217606156) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1827025) (lf 9002893895968383074326) (lf 1827025) (lf 1827025))) (node (node (lf 918820095555379332) (lf 3424599) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 3959873589) (lf 6641539518842936737816) (lf 3959873589) (lf 3959873589)) (node (lf 999913480378728646) (lf 7305586271203111387150) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 1135039063399170220) (lf 9002956948562189631514) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 118209782145171) (lf 711647910458277904) (lf 118209782145171) (lf 118209782145171)) (node (lf 11585104751533025091610) (lf 78074452492296) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 1098997070630109380) (lf 9224416950041839468558) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 13872496543863466164312) (lf 9002902911963730853926) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10551960982613777367054) (lf 954855485616971816) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 46734412161093) (lf 9076707886164538376200) (lf 46734412161093) (lf 46734412161093)) (node (lf 121510733439179) (lf 137452107808836) (lf 121510733439179) (lf 121510733439179)) (node (lf 140204511772894) (lf 8560235114981610897478) (lf 140204511772894) (lf 140204511772894)))) (node (node (node (lf 13355901063) (lf 3391803) (lf 13355901063) (lf 13355901063)) (node (lf 1523886) (lf 954876376337989699) (lf 1523886) (lf 1523886)) (node (lf 120410416455883) (lf 8707745985290935238668) (lf 120410416455883) (lf 120410416455883)) (node (lf 15503777959) (lf 9002956946363166375958) (lf 15503777959) (lf 15503777959))) (node (node (lf 9961593105864873598986) (lf 3309923) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 134153036538020) (lf 8043591149838238384156) (lf 134153036538020) (lf 134153036538020)) (node (lf 14027448525) (lf 9076491716680959082510) (lf 14027448525) (lf 14027448525)) (node (lf 16443662547) (lf 9224470999834437779482) (lf 16443662547) (lf 16443662547))) (node (node (lf 119309428007049) (lf 756688304778575896) (lf 119309428007049) (lf 119309428007049)) (node (lf 8389107765) (lf 135249057988616) (lf 8389107765) (lf 8389107765)) (node (lf 119311441748167) (lf 115458787917846) (lf 119311441748167) (lf 119311441748167)) (node (lf 1121530463204868280) (lf 129753513033766) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 29140078370853) (lf 1080958476085649452) (lf 29140078370853) (lf 29140078370853)) (node (lf 12027664488512367419458) (lf 9076897037348888281096) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 8191345281055680184474) (lf 127557442535506) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3449251) (lf 9076897071433748742214) (lf 3449251) (lf 3449251)))) (node (node (node (lf 7379382255801213173892) (lf 3293509) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8707709976289488437388) (lf 1144030862041055299) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 114912724082829) (lf 9224281840953506480140) (lf 114912724082829) (lf 114912724082829)) (node (lf 132506789159081) (lf 90170288537626) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 26939175854089) (lf 3441009) (lf 26939175854089) (lf 26939175854089)) (node (lf 105015642742935) (lf 7822320299542938452008) (lf 105015642742935) (lf 105015642742935)) (node (lf 1522266157846519874) (lf 7305793436785970806798) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 136905641074869) (lf 7748524313849688014884) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 10404369013426366930954) (lf 819740898585133084) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 8523341883) (lf 7231862342004387381256) (lf 8523341883) (lf 8523341883)) (node (lf 9076798002144061571270) (lf 134150754304026) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 139105067032763) (lf 9224263857341322543172) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 161631833538599) (lf 1144009971319988270) (lf 161631833538599) (lf 161631833538599)) (node (lf 8486466154191170060422) (lf 84671790792716) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 14832853197) (lf 2015350) (lf 14832853197) (lf 14832853197)) (node (lf 3211543) (lf 9076861044835752968266) (lf 3211543) (lf 3211543)))) (node (node (node (lf 42334217805837) (lf 3293515) (lf 42334217805837) (lf 42334217805837)) (node (lf 3288702993) (lf 1144050653250650179) (lf 3288702993) (lf 3288702993)) (node (lf 8707800064226900869260) (lf 90169483231246) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 59930564993069) (lf 107762474844186) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 14161240211) (lf 3506553) (lf 14161240211) (lf 14161240211)) (node (lf 12416639157) (lf 76974940848136) (lf 12416639157) (lf 12416639157)) (node (lf 48933972369477) (lf 7748542316153569624078) (lf 48933972369477) (lf 48933972369477)) (node (lf 140204444672183) (lf 127554355527716) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 33537051025421) (lf 918821190502998046) (lf 33537051025421) (lf 33537051025421)) (node (lf 1564857) (lf 8707745983091911983112) (lf 1564857) (lf 1564857)) (node (lf 14564384969) (lf 111061815083046) (lf 14564384969) (lf 14564384969)) (node (lf 139104664527069) (lf 9224416979728653418564) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 57727112241189) (lf 927841584031490102) (lf 57727112241189) (lf 57727112241189)) (node (lf 114912455614601) (lf 82472767504396) (lf 114912455614601) (lf 114912455614601)) (node (lf 6376054815) (lf 90170020102166) (lf 6376054815) (lf 6376054815)) (node (lf 3490077) (lf 135254024044626) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 11074117765) (lf 3457325) (lf 11074117765) (lf 11074117765)) (node (lf 128105521160329) (lf 1080973869248479299) (lf 128105521160329) (lf 128105521160329)) (node (lf 58829979623499) (lf 7305658327697637818380) (lf 58829979623499) (lf 58829979623499)) (node (lf 122060556402896) (lf 7748524306153106620438) (lf 122060556402896) (lf 122060556402896))) (node (node (lf 1171471) (lf 3473755) (lf 1171471) (lf 1171471)) (node (lf 20535787574) (lf 7895963151853741735960) (lf 20535787574) (lf 20535787574)) (node (lf 999913480378695822) (lf 82472901722126) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 1657386792259289136) (lf 127553684439066) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 7895918115861830975622) (lf 837748700024881168) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12819325083) (lf 82472499068936) (lf 12819325083) (lf 12819325083)) (node (lf 48934106587207) (lf 134149948997646) (lf 48934106587207) (lf 48934106587207)) (node (lf 136905775554793) (lf 8560199068592405823526) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 105014032031887) (lf 1116985074618228776) (lf 105014032031887) (lf 105014032031887)) (node (lf 1459212463857246274) (lf 115457848393736) (lf 1459212463857246274) (lf 1459212463857246274)) (node (lf 121510733373595) (lf 129755660517446) (lf 121510733373595) (lf 121510733373595)) (node (lf 3162371) (lf 9076743949046417866822) (lf 3162371) (lf 3162371)))) (node (node (node (lf 40133852274697) (lf 3350935) (lf 40133852274697) (lf 40133852274697)) (node (lf 11879686309) (lf 1080977167783411779) (lf 11879686309) (lf 11879686309)) (node (lf 119860593516738) (lf 7748524300655548481548) (lf 119860593516738) (lf 119860593516738)) (node (lf 66528037642281) (lf 9076843001849941131286) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 113811198713999) (lf 3309929) (lf 113811198713999) (lf 113811198713999)) (node (lf 3825655831) (lf 6862963501421172195358) (lf 3825655831) (lf 3825655831)) (node (lf 14027432137) (lf 90169483231246) (lf 14027432137) (lf 14027432137)) (node (lf 1126035163149394130) (lf 91270471270436) (lf 1126035163149394130) (lf 1126035163149394130))) (node (node (lf 972878684850667656) (lf 837753098071392280) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 12685107357) (lf 82472499068936) (lf 12685107357) (lf 12685107357)) (node (lf 119311441649815) (lf 134150485868566) (lf 119311441649815) (lf 119311441649815)) (node (lf 68727731871803) (lf 135251071254566) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 160532187676709) (lf 810743594935025710) (lf 160532187676709) (lf 160532187676709)) (node (lf 118211393167559) (lf 5534662810227242549260) (lf 118211393167559) (lf 118211393167559)) (node (lf 9224371956382669815962) (lf 135254024044626) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3211529) (lf 8707809069770579001418) (lf 3211529) (lf 3211529)))) (node (node (node (lf 7379454317793767399556) (lf 3227975) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 11879702695) (lf 1135024766928781398) (lf 11879702695) (lf 11879702695)) (node (lf 130306960629963) (lf 9076743917160580661260) (lf 130306960629963) (lf 130306960629963)) (node (lf 1080992019110232232) (lf 7305658335394219212826) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 97316511015053) (lf 3277173) (lf 97316511015053) (lf 97316511015053)) (node (lf 855785096552431766) (lf 8043618180232095678508) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 133605361361107) (lf 8707745986390446866446) (lf 133605361361107) (lf 133605361361107)) (node (lf 1117027414004367540) (lf 9076689887159191650340) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 120407060603027) (lf 954848888547205148) (lf 120407060603027) (lf 120407060603027)) (node (lf 12819325103) (lf 7231871349203642138632) (lf 12819325103) (lf 12819325103)) (node (lf 9076798002144061472918) (lf 107763145932836) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1144052860663513274) (lf 111063828348996) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 100617059360903) (lf 918833285130903604) (lf 100617059360903) (lf 100617059360903)) (node (lf 40136939708425) (lf 108861046964236) (lf 40136939708425) (lf 40136939708425)) (node (lf 16980353237) (lf 137455463252086) (lf 16980353237) (lf 16980353237)) (node (lf 3375385) (lf 137452510462026) (lf 3375385) (lf 3375385)))) (node (node (node (lf 9887797121271134814221) (lf 3539277) (lf 9887797121271134814221) (lf 9887797121271134814221)) (node (lf 7583703057) (lf 6420223621556246741008) (lf 7583703057) (lf 7583703057)) (node (lf 1695823) (lf 111060204470286) (lf 1695823) (lf 1695823)) (node (lf 68726792233005) (lf 7453376403172240179226) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 47830836387863) (lf 3244411) (lf 47830836387863) (lf 47830836387863)) (node (lf 12416622761) (lf 7748263089678137262088) (lf 12416622761) (lf 12416622761)) (node (lf 102762974726248130400632900) (lf 9002920913168100835342) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 140204310323415) (lf 134151425392676) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1279072875734867980) (lf 981891931754414110) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 1515697) (lf 9224254817156718952456) (lf 1515697) (lf 1515697)) (node (lf 16711885013) (lf 1359910) (lf 16711885013) (lf 16711885013)) (node (lf 1139548161054703804) (lf 135253084520516) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 89464347826477860678582280) (lf 981891933365026870) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 128107132035269) (lf 6125012663782550487052) (lf 128107132035269) (lf 128107132035269)) (node (lf 14967070927) (lf 7453232285785140805654) (lf 14967070927) (lf 14967070927)) (node (lf 3490079) (lf 135255500439656) (lf 3490079) (lf 3490079)))))) (node (node (node (node (node (lf 17314627594) (lf 3260709) (lf 135255768875116) (lf 17314627594)) (node (lf 97318121824393) (lf 918836583665786938) (lf 97318121824393) (lf 97318121824393)) (node (lf 128107132035209) (lf 8559982881516640485388) (lf 128107132035209) (lf 128107132035209)) (node (lf 14967038111) (lf 9224119716864478986262) (lf 14967038111) (lf 14967038111))) (node (node (lf 112710479126669) (lf 3227987) (lf 112710479126669) (lf 112710479126669)) (node (lf 11879686313) (lf 8043600150440423374864) (lf 11879686313) (lf 11879686313)) (node (lf 114912858300615) (lf 134149948997646) (lf 114912858300615) (lf 114912858300615)) (node (lf 139104396091597) (lf 9002902905366661087258) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1252047979033116695) (lf 3506557) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 16711622809) (lf 5682236760618164142088) (lf 16711622809) (lf 16711622809)) (node (lf 121510330785989) (lf 115458251046926) (lf 121510330785989) (lf 121510330785989)) (node (lf 9372063017957968232630) (lf 7748515307749944885286) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 120958896808076) (lf 774711499381112872) (lf 120958896808076) (lf 120958896808076)) (node (lf 614467) (lf 108860778528776) (lf 614467) (lf 614467)) (node (lf 9150562459341049888920) (lf 111063828348996) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 69827243728991) (lf 7748542346939895201862) (lf 69827243728991) (lf 69827243728991)))) (node (node (node (lf 10134560903) (lf 3277107) (lf 10134560903) (lf 10134560903)) (node (lf 8560118009301034123400) (lf 963882476215304259) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 58829174300683) (lf 91268860657676) (lf 58829174300683) (lf 58829174300683)) (node (lf 1990851) (lf 8560199059796312801302) (lf 1990851) (lf 1990851))) (node (node (lf 25840603750411) (lf 3473761) (lf 25840603750411) (lf 25840603750411)) (node (lf 11363716799950966136868) (lf 9371765728147973521432) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 7583965263) (lf 7231817309306648477710) (lf 7583965263) (lf 7583965263)) (node (lf 132506990739664) (lf 9003074042152501477402) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 1253401) (lf 963849490866397200) (lf 1253401) (lf 1253401)) (node (lf 1548349) (lf 108860778528776) (lf 1548349) (lf 1548349)) (node (lf 47834326425623) (lf 9224480000436622770190) (lf 47834326425623) (lf 47834326425623)) (node (lf 136905775325369) (lf 9224281855247157641254) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 122608365592719) (lf 819749694678155308) (lf 122608365592719) (lf 122608365592719)) (node (lf 954875284611965122) (lf 9076842994153359736840) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 138003676356811) (lf 115462277578826) (lf 138003676356811) (lf 138003676356811)) (node (lf 3252619) (lf 9076843028238220197958) (lf 3252619) (lf 3252619)))) (node (node (node (lf 84122371432581) (lf 3506497) (lf 84122371432581) (lf 84122371432581)) (node (lf 15906218149) (lf 963886881576763476) (lf 15906218149) (lf 15906218149)) (node (lf 59928551710733) (lf 9076689873965052117004) (lf 59928551710733) (lf 59928551710733)) (node (lf 136905372803303) (lf 9076897045045469675542) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 927828394321764486) (lf 3195245) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 7986405415) (lf 8043591150937750011934) (lf 7986405415) (lf 7986405415)) (node (lf 16174948497) (lf 7453232281387094294542) (lf 16174948497) (lf 16174948497)) (node (lf 68727329169461) (lf 7453367401470543560740) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 50031738724379) (lf 1080947480969371672) (lf 50031738724379) (lf 50031738724379)) (node (lf 12684992669) (lf 8559982879317617229832) (lf 12684992669) (lf 12684992669)) (node (lf 135804116164807) (lf 107762474844186) (lf 135804116164807) (lf 135804116164807)) (node (lf 13946306041455445885018) (lf 7453376426261984362564) (lf 13946306041455445885018) (lf 13946306041455445885018))) (node (node (lf 94569275629700) (lf 927837185984978990) (lf 94569275629700) (lf 94569275629700)) (node (lf 127008023109831) (lf 7748272099076415275020) (lf 127008023109831) (lf 127008023109831)) (node (lf 6241869853) (lf 135255500439656) (lf 6241869853) (lf 6241869853)) (node (lf 3244301) (lf 8707908148962381332554) (lf 3244301) (lf 3244301)))) (node (node (node (lf 5033287691) (lf 3424585) (lf 5033287691) (lf 5033287691)) (node (lf 12819226767) (lf 1135026965952036954) (lf 12819226767) (lf 12819226767)) (node (lf 130306155323533) (lf 129751768203276) (lf 130306155323533) (lf 130306155323533)) (node (lf 8255266891) (lf 9076545766473557393434) (lf 8255266891) (lf 8255266891))) (node (node (lf 792713258540826760) (lf 3252619) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 1515577) (lf 7896026217641687826484) (lf 1515577) (lf 1515577)) (node (lf 133605361344659) (lf 7453376396575170412558) (lf 133605361344659) (lf 133605361344659)) (node (lf 69827109511223) (lf 9002920925262728740900) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 120409073868947) (lf 1116978477548462108) (lf 120409073868947) (lf 120409073868947)) (node (lf 17114325175) (lf 91268592222216) (lf 17114325175) (lf 17114325175)) (node (lf 5973401625) (lf 129753378816036) (lf 5973401625) (lf 5973401625)) (node (lf 68727732084845) (lf 115461874925636) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1035923583082487942) (lf 1116991671687995444) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 99135754527527676485877768) (lf 1146892) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1826911) (lf 84672461881366) (lf 1826911) (lf 1826911)) (node (lf 3195163) (lf 127557442535506) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 1204359) (lf 3211559) (lf 135256305746036) (lf 1204359)) (node (lf 128104447402121) (lf 1080966172667043898) (lf 128104447402121) (lf 128104447402121)) (node (lf 8560226109437932765320) (lf 9076491715581447454732) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1585318752055656528) (lf 8560172038198548529174) (lf 1585318752055656528) (lf 1585318752055656528))) (node (node (lf 112711552835717) (lf 3391829) (lf 112711552835717) (lf 112711552835717)) (node (lf 16174686377) (lf 8855364976076177129488) (lf 16174686377) (lf 16174686377)) (node (lf 113813078204559) (lf 6051207674188580175886) (lf 113813078204559) (lf 113813078204559)) (node (lf 138554573168844) (lf 8560235090792355086362) (lf 138554573168844) (lf 138554573168844))) (node (node (lf 118209782161559) (lf 3539327) (lf 118209782161559) (lf 118209782161559)) (node (lf 8254890043) (lf 7453124191697502322696) (lf 8254890043) (lf 8254890043)) (node (lf 134705007206597) (lf 127552879132686) (lf 134705007206597) (lf 134705007206597)) (node (lf 2039929) (lf 7748524314949199642662) (lf 2039929) (lf 2039929))) (node (node (lf 34636696838159) (lf 900812289283219496) (lf 34636696838159) (lf 34636696838159)) (node (lf 1663171) (lf 8560199052099731406856) (lf 1663171) (lf 1663171)) (node (lf 67626072694811) (lf 1605700) (lf 67626072694811) (lf 67626072694811)) (node (lf 140204578889919) (lf 9002920943954426413126) (lf 140204578889919) (lf 140204578889919)))) (node (node (node (lf 11208351879) (lf 3506485) (lf 11208351879) (lf 11208351879)) (node (lf 12483674284) (lf 1117004865827602499) (lf 12483674284) (lf 12483674284)) (node (lf 99740291179273090748661770) (lf 7453367388276404027404) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15638257831) (lf 9076707893861119770646) (lf 15638257831) (lf 15638257831))) (node (node (lf 9961448981879765196810) (lf 3195235) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 1098981675520925860) (lf 6862963500321660567580) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 7583965257) (lf 8707556835206096961550) (lf 7583965257) (lf 7583965257)) (node (lf 1085497268139327664) (lf 135250265948186) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 101715094462601) (lf 1134986279256612880) (lf 101715094462601) (lf 101715094462601)) (node (lf 8389107771) (lf 129751499767816) (lf 8389107771) (lf 8389107771)) (node (lf 103366625961301253300994070) (lf 107762206408726) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1121531563521933528) (lf 127554489745446) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 999903581552459918) (lf 927836086473351212) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 954875284410613892) (lf 134149546344456) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 138003407855771) (lf 134153975529546) (lf 138003407855771) (lf 138003407855771)) (node (lf 3318163) (lf 134153707094086) (lf 3318163) (lf 3318163)))) (node (node (node (lf 110512261177481) (lf 3195205) (lf 110512261177481) (lf 110512261177481)) (node (lf 130304007577741) (lf 1117009263874179139) (lf 130304007577741) (lf 130304007577741)) (node (lf 100344827939109294114947084) (lf 111060070252556) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 136904835915945) (lf 7453223280784909303834) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1187857) (lf 3285391) (lf 1187857) (lf 1187857)) (node (lf 101717107859607) (lf 7379481348182792060968) (lf 101717107859607) (lf 101717107859607)) (node (lf 12470404365078758056002) (lf 9002758783581515202574) (lf 12470404365078758056002) (lf 12470404365078758056002)) (node (lf 136905641320661) (lf 9076680879959936892964) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 50031738707979) (lf 756690503801831452) (lf 50031738707979) (lf 50031738707979)) (node (lf 4228341815) (lf 9076491713382424199176) (lf 4228341815) (lf 4228341815)) (node (lf 122609976533143) (lf 127553684439066) (lf 122609976533143) (lf 122609976533143)) (node (lf 13946306040904549089338) (lf 108864805060676) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 1324087980348211239) (lf 1080959575597277230) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 8486466157489772093634) (lf 9076437672385918910476) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 6241755165) (lf 135255768875116) (lf 6241755165) (lf 6241755165)) (node (lf 3244303) (lf 9224416983027188301898) (lf 3244303) (lf 3244303)))) (node (node (node (lf 42334217674763) (lf 3162443) (lf 42334217674763) (lf 42334217674763)) (node (lf 3288719405) (lf 1135039055815114819) (lf 3288719405) (lf 3288719405)) (node (lf 130306960629901) (lf 9224479999337111142412) (lf 130306960629901) (lf 130306960629901)) (node (lf 62129722712109) (lf 7748515301152875118618) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 936845489248239752) (lf 3375481) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 8120639541) (lf 8855401025763917086774) (lf 8120639541) (lf 8120639541)) (node (lf 8929206032956583854226) (lf 9002902898769591320590) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 1684415537855774774) (lf 115459727441956) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 981886983818403986) (lf 819741998096760862) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 9371806279240076607646) (lf 7305793433487435923464) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 5973286937) (lf 137449960325156) (lf 5973286937) (lf 5973286937)) (node (lf 139105067245805) (lf 127556503011396) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 26940786663461) (lf 1144021519816441908) (lf 26940786663461) (lf 26940786663461)) (node (lf 128106595147973) (lf 5682272791614206427148) (lf 128106595147973) (lf 128106595147973)) (node (lf 6376087583) (lf 7231862349700968775702) (lf 6376087583) (lf 6376087583)) (node (lf 3391773) (lf 9003074072938827055186) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 9463472261) (lf 3424553) (lf 9463472261) (lf 9463472261)) (node (lf 128105521160357) (lf 918844280247222339) (lf 128105521160357) (lf 128105521160357)) (node (lf 1663051) (lf 90169349013516) (lf 1663051) (lf 1663051)) (node (lf 1810649) (lf 9076680872263355498518) (lf 1810649) (lf 1810649))) (node (node (lf 918828891648401540) (lf 3490135) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 168229171806260) (lf 6420223625954293252120) (lf 168229171806260) (lf 168229171806260)) (node (lf 8191291231262545068174) (lf 7453160223793056235534) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 138554371571884) (lf 9076743924857162055706) (lf 138554371571884) (lf 138554371571884))) (node (node (lf 118208171532423) (lf 756683906732064784) (lf 118208171532423) (lf 118208171532423)) (node (lf 12685107355) (lf 9002650693891923230728) (lf 12685107355) (lf 12685107355)) (node (lf 1098999269653364932) (lf 129751902421006) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 13872496543863466033208) (lf 9076689888258703278118) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 87421577519247) (lf 963862685005930536) (lf 87421577519247) (lf 87421577519247)) (node (lf 11953868503918762827842) (lf 9224281838754483224584) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 138003542139091) (lf 111063962566726) (lf 138003542139091) (lf 138003542139091)) (node (lf 1148555360443547838) (lf 8707809067571555745862) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 13356032135) (lf 3473723) (lf 13356032135) (lf 13356032135)) (node (lf 1417261) (lf 954876383787122766) (lf 1417261) (lf 1417261)) (node (lf 981897982156300482) (lf 107761535320076) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 1108013067185733798) (lf 9076743922658138800150) (lf 1108013067185733798) (lf 1108013067185733798))) (node (node (lf 113809185431687) (lf 3342691) (lf 113809185431687) (lf 113809185431687)) (node (lf 1098981675520925860) (lf 7527091322972686172188) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 14027448521) (lf 6125057700878335901710) (lf 14027448521) (lf 14027448521)) (node (lf 16846348531) (lf 7231871364596804927524) (lf 16846348531) (lf 16846348531))) (node (node (lf 101165338640520) (lf 774702703288090648) (lf 101165338640520) (lf 101165338640520)) (node (lf 8389107741) (lf 137448081276936) (lf 8389107741) (lf 8389107741)) (node (lf 135804250415315) (lf 127553416003606) (lf 135804250415315) (lf 135804250415315)) (node (lf 2056315) (lf 9076861025044543668262) (lf 2056315) (lf 2056315))) (node (node (lf 1315079681447624741) (lf 1116987273641484332) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1468216364308684866) (lf 9224470989938833129480) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 9224371956933029675162) (lf 129756465823826) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3482023) (lf 9224471024023693590598) (lf 3482023) (lf 3482023)))) (node (node (node (lf 7379454313395251101828) (lf 3342661) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1433647) (lf 981902379597906006) (lf 1433647) (lf 1433647)) (node (lf 121509793849541) (lf 8560235083095773691916) (lf 121509793849541) (lf 121509793849541)) (node (lf 136904835670185) (lf 9002749782979330211866) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 10035389090457605750796) (lf 3482023) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 135802505322663) (lf 7822230229749414133804) (lf 135802505322663) (lf 135802505322663)) (node (lf 120410953392339) (lf 7453367389375915655182) (lf 120410953392339) (lf 120410953392339)) (node (lf 139104664330421) (lf 8560181053094384680996) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10404369013426501148682) (lf 837755297094647836) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 4228243487) (lf 7453223270889304653832) (lf 4228243487) (lf 4228243487)) (node (lf 8191327264458147414166) (lf 135250265948186) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 140204578660539) (lf 7748542345840383574084) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 100617059377319) (lf 819754092724666420) (lf 100617059377319) (lf 100617059377319)) (node (lf 8486466157489704943750) (lf 90169349013516) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16980353243) (lf 2048122) (lf 16980353243) (lf 16980353243)) (node (lf 3277079) (lf 9224434997425697816650) (lf 3277079) (lf 3277079)))) (node (node (node (lf 9887652997286160605194) (lf 3342667) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 7583703085) (lf 1144052852273938499) (lf 7583703085) (lf 7583703085)) (node (lf 8707854109071898132620) (lf 91268994875406) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 68727060930637) (lf 9002893898167406329882) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 115459056910483) (lf 3539321) (lf 115459056910483) (lf 115459056910483)) (node (lf 12416639145) (lf 5682227753418909384712) (lf 12416639145) (lf 12416639145)) (node (lf 51132995625029) (lf 8560199055398266290190) (lf 51132995625029) (lf 51132995625029)) (node (lf 136905775440087) (lf 9224416962136467374116) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 51129237069837) (lf 927828389891956766) (lf 51129237069837) (lf 51129237069837)) (node (lf 1564849) (lf 107761266884616) (lf 1564849) (lf 1564849)) (node (lf 16711885015) (lf 115459861659686) (lf 16711885015) (lf 16711885015)) (node (lf 139104664527037) (lf 129755526299716) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 57727112241161) (lf 954863182198366262) (lf 57727112241161) (lf 57727112241161)) (node (lf 128107668906183) (lf 9002686724887965515788) (lf 128107668906183) (lf 128107668906183)) (node (lf 8523604047) (lf 9076536757075279380502) (lf 8523604047) (lf 8523604047)) (node (lf 3522845) (lf 137453047332946) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 13221601413) (lf 3522861) (lf 13221601413) (lf 13221601413)) (node (lf 6789194545579406164104) (lf 1117002666804314179) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 50032947060747) (lf 7453232280287582666764) (lf 50032947060747) (lf 50032947060747)) (node (lf 876611) (lf 8560181045397803286550) (lf 876611) (lf 876611))) (node (node (lf 43431850270731) (lf 3318163) (lf 43431850270731) (lf 43431850270731)) (node (lf 1482805) (lf 7379481339386699038744) (lf 1482805) (lf 1482805)) (node (lf 999912930287337614) (lf 9002686725987477143566) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 13577312604388730732592) (lf 9003056027753991962650) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 7896026205551489900690) (lf 900799095143686160) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 16845889723) (lf 84671522357256) (lf 16845889723) (lf 16845889723)) (node (lf 48934106587159) (lf 135249460641806) (lf 48934106587159) (lf 48934106587159)) (node (lf 136905775554777) (lf 8707773021182350671910) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 122606218076303) (lf 1134999473396146216) (lf 122606218076303) (lf 122606218076303)) (node (lf 117111747322053) (lf 9002956938666584981512) (lf 117111747322053) (lf 117111747322053)) (node (lf 138003542139035) (lf 1622086) (lf 138003542139035) (lf 138003542139035)) (node (lf 3187075) (lf 9224317901636362715206) (lf 3187075) (lf 3187075)))) (node (node (node (lf 40134926016521) (lf 3375425) (lf 40134926016521) (lf 40134926016521)) (node (lf 11879686285) (lf 1117005965339246659) (lf 11879686285) (lf 11879686285)) (node (lf 1679437) (lf 8560181039900245147660) (lf 1679437) (lf 1679437)) (node (lf 62129453998121) (lf 129752439291926) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 96217938911367) (lf 3342697) (lf 96217938911367) (lf 96217938911367)) (node (lf 4228309031) (lf 8043555122140730982430) (lf 4228309031) (lf 4228309031)) (node (lf 16174948557) (lf 9002749776382260445198) (lf 16174948557) (lf 16174948557)) (node (lf 2007157) (lf 9002758795676143108132) (lf 2007157) (lf 2007157))) (node (node (lf 118759605084296) (lf 900803493190197272) (lf 118759605084296) (lf 118759605084296)) (node (lf 16980091067) (lf 9076473698983914684424) (lf 16980091067) (lf 16980091067)) (node (lf 135804250415255) (lf 135249997512726) (lf 135804250415255) (lf 135804250415255)) (node (lf 69827243630683) (lf 137450094542886) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 99517413531813) (lf 819750794189783086) (lf 99517413531813) (lf 99517413531813)) (node (lf 127007486189767) (lf 5682236762817187397644) (lf 127007486189767) (lf 127007486189767)) (node (lf 1810525) (lf 137453047332946) (lf 1810525) (lf 1810525)) (node (lf 3293449) (lf 115462277578826) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1006739467) (lf 3260743) (lf 1006739467) (lf 1006739467)) (node (lf 11879702671) (lf 1144031961552699459) (lf 11879702671) (lf 11879702671)) (node (lf 121509793849485) (lf 127552744914956) (lf 121509793849485) (lf 121509793849485)) (node (lf 1117020816129196200) (lf 7748380193164053757978) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 97316511015049) (lf 3309941) (lf 97316511015049) (lf 97316511015049)) (node (lf 1107989974287311014) (lf 9150539918246993887276) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 120410819158163) (lf 107761669537806) (lf 120410819158163) (lf 120410819158163)) (node (lf 1135041812513849524) (lf 7748542328248197529636) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 120409073885339) (lf 954870333855924252) (lf 120409073885339) (lf 120409073885339)) (node (lf 12819325087) (lf 7305658325498614562824) (lf 12819325087) (lf 12819325087)) (node (lf 9076798001593970114710) (lf 108862657576996) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1144052860663316666) (lf 9002920942854914785348) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 127005875364007) (lf 954870335466537012) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729259986953) (lf 111060070252556) (lf 57729259986953) (lf 57729259986953)) (node (lf 14832803997) (lf 7305604289999667413014) (lf 14832803997) (lf 14832803997)) (node (lf 3408153) (lf 9076897073632771997770) (lf 3408153) (lf 3408153)))) (node (node (node (lf 86321394720901) (lf 3359055) (lf 86321394720901) (lf 86321394720901)) (node (lf 11879702701) (lf 7379454313390888255504) (lf 11879702701) (lf 11879702701)) (node (lf 44535523139655) (lf 115458251046926) (lf 44535523139655) (lf 44535523139655)) (node (lf 13429788193594314408012) (lf 7748524308352129875994) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 47832447000599) (lf 3277179) (lf 47832447000599) (lf 47832447000599)) (node (lf 12416622745) (lf 76974940848136) (lf 12416622745) (lf 12416622745)) (node (lf 12544200349672429731908) (lf 9076707889463073259534) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 140204310323383) (lf 135250937036836) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 103914386186381) (lf 1080950779504255006) (lf 103914386186381) (lf 103914386186381)) (node (lf 104466222612656) (lf 7453376393276635529224) (lf 104466222612656) (lf 104466222612656)) (node (lf 14564368537) (lf 134151559610406) (lf 14564368537) (lf 14564368537)) (node (lf 1139548161054572732) (lf 137452107808836) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 97318121824421) (lf 1080963973643788342) (lf 97318121824421) (lf 97318121824421)) (node (lf 114912455598217) (lf 7231817308207136849932) (lf 114912455598217) (lf 114912455598217)) (node (lf 17114587355) (lf 7748380190965030502422) (lf 17114587355) (lf 17114587355)) (node (lf 3522847) (lf 137454523727976) (lf 3522847) (lf 3522847)))))) (node (node (node (node (node (lf 1106053) (lf 3309861) (lf 137454792163436) (lf 1106053)) (node (lf 128104984289447) (lf 954865381221621818) (lf 128104984289447) (lf 128104984289447)) (node (lf 128107668906121) (lf 8707556834106585333772) (lf 128107668906121) (lf 128107668906121)) (node (lf 17114587343) (lf 7305793441184017317910) (lf 17114587343) (lf 17114587343))) (node (node (lf 112711552868493) (lf 3277139) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879686289) (lf 8855256889685120040976) (lf 11879686289) (lf 11879686289)) (node (lf 114912858300559) (lf 135249460641806) (lf 114912858300559) (lf 114912858300559)) (node (lf 139104396091565) (lf 9076689881661633511450) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 100615582834835) (lf 3539325) (lf 100615582834835) (lf 100615582834835)) (node (lf 9150418326558640242840) (lf 6051171642093026263048) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 134705007206611) (lf 9002956941965119864846) (lf 134705007206611) (lf 134705007206611)) (node (lf 9150697582724241866934) (lf 8560172046994641551398) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1302559) (lf 783718698635870248) (lf 1302559) (lf 1302559)) (node (lf 680003) (lf 9002902895471056437256) (lf 680003) (lf 680003)) (node (lf 1794139) (lf 115461874925636) (lf 1794139) (lf 1794139)) (node (lf 1720444884831944766) (lf 8560199086184591867974) (lf 1720444884831944766) (lf 1720444884831944766)))) (node (node (node (lf 11208302727) (lf 3309875) (lf 11208302727) (lf 11208302727)) (node (lf 8560118009301034107016) (lf 981896874993221699) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 58829979607051) (lf 9076545758776975998988) (lf 58829979607051) (lf 58829979607051)) (node (lf 16242229442) (lf 8707773012386257649686) (lf 16242229442) (lf 16242229442))) (node (node (lf 43432789794827) (lf 3514795) (lf 43432789794827) (lf 43432789794827)) (node (lf 134702591025317) (lf 7822320290746845429784) (lf 134702591025317) (lf 134702591025317)) (node (lf 5436448841) (lf 7305604285601620901902) (lf 5436448841) (lf 5436448841)) (node (lf 132506990739632) (lf 9076861018447473901594) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 1261056277933662230) (lf 981863889644314640) (lf 1261056277933662230) (lf 1261056277933662230)) (node (lf 4094124085) (lf 111059801817096) (lf 4094124085) (lf 4094124085)) (node (lf 65426781003799) (lf 84672461881366) (lf 65426781003799) (lf 65426781003799)) (node (lf 136905641238745) (lf 115459861659686) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 855771350710796430) (lf 837764093187670060) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 7822338331541218279556) (lf 9224416946743304585224) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 122610245001371) (lf 127556905664586) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260675) (lf 129755660517446) (lf 3260675) (lf 3260675)))) (node (node (node (lf 92918464454789) (lf 3522881) (lf 92918464454789) (lf 92918464454789)) (node (lf 12684992653) (lf 981901280086278228) (lf 12684992653) (lf 12684992653)) (node (lf 59928551661581) (lf 7748542315054057996300) (lf 59928551661581) (lf 59928551661581)) (node (lf 132506789404873) (lf 9224470997635414523926) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 927837190414786694) (lf 3244397) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 7986405399) (lf 7896026205547059920926) (lf 7986405399) (lf 7986405399)) (node (lf 8855378520966094717072) (lf 7748380186566983991310) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1675407239156768820) (lf 7748515306650433257508) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 32437673615371) (lf 1116976278525206552) (lf 32437673615371) (lf 32437673615371)) (node (lf 16980091053) (lf 8707556831907562078216) (lf 16980091053) (lf 16980091053)) (node (lf 118211661586583) (lf 108861986488346) (lf 118211661586583) (lf 118211661586583)) (node (lf 13946306041455445884986) (lf 7748524331441874059332) (lf 13946306041455445884986) (lf 13946306041455445884986))) (node (node (lf 98967322140804) (lf 963865983540813870) (lf 98967322140804) (lf 98967322140804)) (node (lf 118211393151111) (lf 8559928838321111941132) (lf 118211393151111) (lf 118211393151111)) (node (lf 6241820749) (lf 137454523727976) (lf 6241820749) (lf 6241820749)) (node (lf 3293453) (lf 127556905664586) (lf 3293453) (lf 3293453)))) (node (node (node (lf 5033385995) (lf 3457353) (lf 5033385995) (lf 5033385995)) (node (lf 105015105872015) (lf 1144034160575987779) (lf 105015105872015) (lf 105015105872015)) (node (lf 130306960629957) (lf 134149814779916) (lf 130306960629957) (lf 130306960629957)) (node (lf 1630370142566047818) (lf 9224119719063502241818) (lf 1630370142566047818) (lf 1630370142566047818))) (node (node (lf 936828446616682632) (lf 3277175) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 8120639543) (lf 8043618184630142189620) (lf 8120639543) (lf 8120639543)) (node (lf 8929206034056162730178) (lf 7748524301755060109326) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 66528440148023) (lf 9076707901557701165092) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 837756402579759250) (lf 756691603313459230) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12819226783) (lf 9002758780282980319240) (lf 12819226783) (lf 12819226783)) (node (lf 5973385289) (lf 1343524) (lf 5973385289) (lf 5973385289)) (node (lf 14020088513050675216444) (lf 9076743947946906239044) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1035927981128999046) (lf 1116999922052169780) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 99135754527527676485861384) (lf 134149814779916) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 6376087639) (lf 9002704744784033169430) (lf 6376087639) (lf 6376087639)) (node (lf 3244315) (lf 9003056058540317540434) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 1597575) (lf 3260711) (lf 137455329034356) (lf 1597575)) (node (lf 97318121808009) (lf 1116994970222878778) (lf 97318121808009) (lf 97318121808009)) (node (lf 8560262138234951729288) (lf 9224065668171392303116) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1827037) (lf 8707745990788493377558) (lf 1827037) (lf 1827037))) (node (node (lf 112711552966797) (lf 3424597) (lf 112711552966797) (lf 112711552966797)) (node (lf 16174686353) (lf 9150512881256066826256) (lf 16174686353) (lf 16174686353)) (node (lf 122609439694991) (lf 6124994650483552600078) (lf 122609439694991) (lf 122609439694991)) (node (lf 138554573168812) (lf 8707809043382299934746) (lf 138554573168812) (lf 138554573168812))) (node (node (lf 100615985488019) (lf 684626312694005776) (lf 100615985488019) (lf 100615985488019)) (node (lf 8254906427) (lf 7748272096877392019464) (lf 8254906427) (lf 8254906427)) (node (lf 990910679573217476) (lf 9003056021156922195982) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 66528440393833) (lf 8707755006783841157158) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10551960982613777399830) (lf 918826688061136936) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1728707) (lf 111059801817096) (lf 1728707) (lf 1728707)) (node (lf 67626072629275) (lf 134153572876356) (lf 67626072629275) (lf 67626072629275)) (node (lf 140204578693311) (lf 9076707920249398837318) (lf 140204578693311) (lf 140204578693311)))) (node (node (node (lf 13355835527) (lf 3522871) (lf 13355835527) (lf 13355835527)) (node (lf 1425580) (lf 1135019264605519939) (lf 1425580) (lf 1425580)) (node (lf 99740291233316286277107722) (lf 7748515293456293724172) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16577781959) (lf 8707809041183276679190) (lf 16577781959) (lf 16577781959))) (node (node (lf 9961593097067841052682) (lf 3228003) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 134153036562613) (lf 8043555121041219354652) (lf 134153036562613) (lf 134153036562613)) (node (lf 5436416017) (lf 84671925010446) (lf 5436416017) (lf 5436416017)) (node (lf 16577896691) (lf 137449289236506) (lf 16577896691) (lf 16577896691))) (node (node (lf 119307280507017) (lf 1143993478645571600) (lf 119307280507017) (lf 119307280507017)) (node (lf 4094074925) (lf 1114120) (lf 4094074925) (lf 4094074925)) (node (lf 103367511432038939215151126) (lf 108861718052886) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1121531563521802424) (lf 9076843010646034153510) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 999903581552427150) (lf 954857684640227372) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1630279) (lf 135249057988616) (lf 1630279) (lf 1630279)) (node (lf 138003407790235) (lf 135253487173706) (lf 138003407790235) (lf 138003407790235)) (node (lf 3326211) (lf 135253218738246) (lf 3326211) (lf 3326211)))) (node (node (node (lf 110512261243017) (lf 3227973) (lf 110512261243017) (lf 110512261243017)) (node (lf 130303739076749) (lf 1117009268907638868) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912724082885) (lf 9002920912068589207564) (lf 114912724082885) (lf 114912724082885)) (node (lf 136905372803273) (lf 7748371185964799000602) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 9346855575561) (lf 3375473) (lf 9346855575561) (lf 9346855575561)) (node (lf 135802102669479) (lf 7896026211044618059816) (lf 135802102669479) (lf 135802102669479)) (node (lf 1522263958689046594) (lf 9076545759876487626766) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 139104664576213) (lf 9224254832549881741348) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10404368998033204142090) (lf 783712101566103580) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 4228341807) (lf 9224065665972369047560) (lf 4228341807) (lf 4228341807)) (node (lf 135804653068439) (lf 129752707727386) (lf 135804653068439) (lf 135804653068439)) (node (lf 140204713140443) (lf 9002902928456405270596) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 161631296618535) (lf 1116988373153112110) (lf 161631296618535) (lf 161631296618535)) (node (lf 7896134315035445444742) (lf 9224011624975863758860) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8389369885) (lf 137454792163436) (lf 8389369885) (lf 8389369885)) (node (lf 3457297) (lf 129755928952906) (lf 3457297) (lf 3457297)))) (node (node (node (lf 42333143965709) (lf 3195211) (lf 42333143965709) (lf 42333143965709)) (node (lf 3288719401) (lf 1144046255204073539) (lf 3288719401) (lf 3288719401)) (node (lf 8707854109071898132676) (lf 82472901722126) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 68726792478797) (lf 8560172040397571784730) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 10403111059) (lf 3424633) (lf 10403111059) (lf 10403111059)) (node (lf 8120639529) (lf 9372062982216054931510) (lf 8120639529) (lf 8120639529)) (node (lf 8929206034056095482002) (lf 9076689875064563744782) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 136905775538391) (lf 9076743930354720194596) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 981886983952621714) (lf 837756396606275614) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1441185969646010416) (lf 7453367386077380771848) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 8120901657) (lf 107763280150566) (lf 8120901657) (lf 8120901657)) (node (lf 139105067245789) (lf 9003056050843736145988) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 31338833174565) (lf 900819985864613942) (lf 31338833174565) (lf 31338833174565)) (node (lf 110514274869385) (lf 7231799293808627335180) (lf 110514274869385) (lf 110514274869385)) (node (lf 6376054863) (lf 7453223278585886048278) (lf 6376054863) (lf 6376054863)) (node (lf 3440925) (lf 9076861049233799479378) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 11074084997) (lf 3391789) (lf 11074084997) (lf 11074084997)) (node (lf 128104447385737) (lf 954873077803057219) (lf 128104447385737) (lf 128104447385737)) (node (lf 58829174317131) (lf 9076536751577721241612) (lf 58829174317131) (lf 58829174317131)) (node (lf 1810641) (lf 9224254824853300346902) (lf 1810641) (lf 1810641))) (node (node (lf 918828892453732493) (lf 3539287) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 20535754804) (lf 6715371531134182948888) (lf 20535754804) (lf 20535754804)) (node (lf 936862535504150670) (lf 8559964868217642598414) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 1974385) (lf 9224317877447106904090) (lf 1974385) (lf 1974385))) (node (node (lf 118209782210711) (lf 774698305241579536) (lf 118209782210711) (lf 118209782210711)) (node (lf 16845873339) (lf 9076437670186895654920) (lf 16845873339) (lf 16845873339)) (node (lf 1098999269854716100) (lf 9003074035555431710734) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 13872496543862660726840) (lf 9224263840848648126502) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 105014032031895) (lf 981891932425502760) (lf 105014032031895) (lf 105014032031895)) (node (lf 1459208065542299714) (lf 8560235080896750436360) (lf 1459208065542299714) (lf 1459208065542299714)) (node (lf 121510733439131) (lf 115462009143366) (lf 121510733439131) (lf 121510733439131)) (node (lf 140204511576254) (lf 115462009143366) (lf 140204511576254) (lf 140204511576254)))) (node (node (node (lf 1122313) (lf 3506491) (lf 1122313) (lf 1122313)) (node (lf 59926403915789) (lf 963883575726948419) (lf 59926403915789) (lf 59926403915789)) (node (lf 113263389532354) (lf 9224254819355742208012) (lf 113263389532354) (lf 113263389532354)) (node (lf 1908841) (lf 127553416003606) (lf 1908841) (lf 1908841))) (node (node (lf 96217938927759) (lf 3178857) (lf 96217938927759) (lf 96217938927759)) (node (lf 1499191) (lf 6715371534432717832222) (lf 1499191) (lf 1499191)) (node (lf 16174948559) (lf 7453223274187839537166) (lf 16174948559) (lf 16174948559)) (node (lf 16577880275) (lf 7453232293481722200100) (lf 16577880275) (lf 16577880275))) (node (node (lf 118757524684936) (lf 783709902542848024) (lf 118757524684936) (lf 118757524684936)) (node (lf 12685107381) (lf 7453160220494521352200) (lf 12685107381) (lf 12685107381)) (node (lf 119311441748119) (lf 129752439291926) (lf 119311441748119) (lf 119311441748119)) (node (lf 69827377979483) (lf 9224434977634488516646) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 160531650773029) (lf 1135001672419401772) (lf 160531650773029) (lf 160531650773029)) (node (lf 1468220762355195970) (lf 9224479997138087886856) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 9224371956933029609626) (lf 1720402) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3547567) (lf 9224480031222948347974) (lf 3547567) (lf 3547567)))) (node (node (node (lf 7379454317793297612932) (lf 3162439) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 34637770711055) (lf 1080981565829988419) (lf 34637770711055) (lf 34637770711055)) (node (lf 130305886871749) (lf 115458116829196) (lf 130305886871749) (lf 130305886871749)) (node (lf 1117024664621465800) (lf 9076536759274302636058) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 10035389090457605750792) (lf 3506545) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 135802505322647) (lf 9150395803058917769260) (lf 135802505322647) (lf 135802505322647)) (node (lf 133605092925651) (lf 7748515294555805351950) (lf 133605092925651) (lf 133605092925651)) (node (lf 1135043461982863572) (lf 108862657576996) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 120407194837147) (lf 900805692213452828) (lf 120407194837147) (lf 120407194837147)) (node (lf 8523341855) (lf 7748371176069194350600) (lf 8523341855) (lf 8523341855)) (node (lf 9076798002144061571222) (lf 137449289236506) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 138005018534075) (lf 8560199085085080240196) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 96218610196615) (lf 878301994975412276) (lf 96218610196615) (lf 96218610196615)) (node (lf 1646665) (lf 91268860657676) (lf 1646665) (lf 1646665)) (node (lf 14832853149) (lf 135256305746036) (lf 14832853149) (lf 14832853149)) (node (lf 3293463) (lf 134153975529546) (lf 3293463) (lf 3293463)))) (node (node (node (lf 9887797121270329483274) (lf 3440973) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 3288670225) (lf 6420151563962208682000) (lf 3288670225) (lf 3288670225)) (node (lf 8707854107422429315212) (lf 107761669537806) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 68727060930605) (lf 9076680874462378754074) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1237015) (lf 3187075) (lf 1237015) (lf 1237015)) (node (lf 12416639129) (lf 6124949611188743929864) (lf 12416639129) (lf 12416639129)) (node (lf 64327672045651) (lf 8707773007988211138574) (lf 64327672045651) (lf 64327672045651)) (node (lf 136905775308983) (lf 129753378816036) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1279072875734867994) (lf 954849988058832926) (lf 1279072875734867994) (lf 1279072875734867994)) (node (lf 1548473) (lf 9002893888271801679880) (lf 1548473) (lf 1548473)) (node (lf 14564384921) (lf 127554489745446) (lf 14564384921) (lf 14564384921)) (node (lf 139104127525053) (lf 9224434994127162933316) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 26940786647049) (lf 963870381587324982) (lf 26940786647049) (lf 26940786647049)) (node (lf 119310502125705) (lf 9076473701182937939980) (lf 119310502125705) (lf 119310502125705)) (node (lf 8523603999) (lf 7231871356900223533078) (lf 8523603999) (lf 8523603999)) (node (lf 3359007) (lf 129757942218856) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 13221798021) (lf 3457327) (lf 13221798021) (lf 13221798021)) (node (lf 8560118009301034123428) (lf 1135017065582231619) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 58829040082955) (lf 7748380185467472363532) (lf 58829040082955) (lf 58829040082955)) (node (lf 23757406274) (lf 108861718052886) (lf 23757406274) (lf 23757406274))) (node (node (lf 25840603766799) (lf 3375457) (lf 25840603766799) (lf 25840603766799)) (node (lf 3825639461) (lf 6715425574329711493144) (lf 3825639461) (lf 3825639461)) (node (lf 1712209) (lf 9076473702282449567758) (lf 1712209) (lf 1712209)) (node (lf 132507057856721) (lf 9076843004048964386842) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 7896026202252887867526) (lf 918813493921603600) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 138001528610971) (lf 90169080578056) (lf 138001528610971) (lf 138001528610971)) (node (lf 52232641470535) (lf 137448483930126) (lf 52232641470535) (lf 52232641470535)) (node (lf 136905775554745) (lf 111061815083046) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 122608365592731) (lf 1144006672785104936) (lf 122608365592731) (lf 122608365592731)) (node (lf 112713432342661) (lf 9076743914961557405704) (lf 112713432342661) (lf 112713432342661)) (node (lf 122610245066955) (lf 134153707094086) (lf 122610245066955) (lf 122610245066955)) (node (lf 3195139) (lf 8707908146763358076998) (lf 3195139) (lf 3195139)))) (node (node (node (lf 40134926082057) (lf 3408193) (lf 40134926082057) (lf 40134926082057)) (node (lf 15906250925) (lf 1135020364117164099) (lf 15906250925) (lf 15906250925)) (node (lf 44535388921925) (lf 8707754992490189996044) (lf 44535388921925) (lf 44535388921925)) (node (lf 66527500509225) (lf 134150485868566) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 113810124955783) (lf 3457387) (lf 113810124955783) (lf 113810124955783)) (node (lf 4228309015) (lf 6715425577628246376478) (lf 4228309015) (lf 4228309015)) (node (lf 14027432081) (lf 9076536752677232869390) (lf 14027432081) (lf 14027432081)) (node (lf 68727597867093) (lf 9076545771971115532324) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1269787) (lf 918817891968114712) (lf 1269787) (lf 1269787)) (node (lf 12685058221) (lf 7305604282303086018568) (lf 12685058221) (lf 12685058221)) (node (lf 122609976631495) (lf 137449020801046) (lf 122609976631495) (lf 122609976631495)) (node (lf 69827243630651) (lf 9076897053841562697766) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 95119098552453) (lf 837765192699297838) (lf 95119098552453) (lf 95119098552453)) (node (lf 113812943986823) (lf 6124958620587021942796) (lf 113812943986823) (lf 113812943986823)) (node (lf 6241869909) (lf 129757942218856) (lf 6241869909) (lf 6241869909)) (node (lf 3326217) (lf 9002956974950468698186) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1812045835) (lf 3293511) (lf 1812045835) (lf 1812045835)) (node (lf 97318524477583) (lf 1080983764853276739) (lf 97318524477583) (lf 97318524477583)) (node (lf 130305886871693) (lf 9003056020057410568204) (lf 130305886871693) (lf 130305886871693)) (node (lf 1117024664621220008) (lf 8707610884998695272474) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 114908697059465) (lf 3342709) (lf 114908697059465) (lf 114908697059465)) (node (lf 1107989974287310998) (lf 9298113870836938735660) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 133605361377491) (lf 9002893891570336563214) (lf 133605361377491) (lf 133605361377491)) (node (lf 1135043461982617780) (lf 8560199067492894195748) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 102815008776339) (lf 963856087936163868) (lf 102815008776339) (lf 102815008776339)) (node (lf 17114325179) (lf 7453232278088559411208) (lf 17114325179) (lf 17114325179)) (node (lf 1777753) (lf 111061680865316) (lf 1777753) (lf 1777753)) (node (lf 1135045111048782010) (lf 9076707919149887209540) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 127005338427527) (lf 963877534721294388) (lf 127005338427527) (lf 127005338427527)) (node (lf 57729259970569) (lf 115458116829196) (lf 57729259970569) (lf 57729259970569)) (node (lf 16980353229) (lf 7748326147769501958166) (lf 16980353229) (lf 16980353229)) (node (lf 3424537) (lf 9224471026222716846154) (lf 3424537) (lf 3424537)))) (node (node (node (lf 95117487743109) (lf 3457359) (lf 95117487743109) (lf 95117487743109)) (node (lf 11879702697) (lf 7822176171160722800656) (lf 11879702697) (lf 11879702697)) (node (lf 43435743043599) (lf 127552879132686) (lf 43435743043599) (lf 43435743043599)) (node (lf 13429788193594314407980) (lf 8560181047596826542106) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 47832447049751) (lf 3342715) (lf 47832447049751) (lf 47832447049751)) (node (lf 16711622837) (lf 9076428662987640897544) (lf 16711622837) (lf 16711622837)) (node (lf 12544308438262711230532) (lf 9224281842053018107918) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 140204310192311) (lf 137449960325156) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 121506572230797) (lf 1116979577060089886) (lf 121506572230797) (lf 121506572230797)) (node (lf 1597507) (lf 7748524298456525225992) (lf 1597507) (lf 1597507)) (node (lf 16711885001) (lf 135251071254566) (lf 16711885001) (lf 16711885001)) (node (lf 1139548160517701820) (lf 9076897070334237114436) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 101716168335525) (lf 1116992771199623222) (lf 101716168335525) (lf 101716168335525)) (node (lf 128107668906181) (lf 7305604284502109274124) (lf 128107668906181) (lf 128107668906181)) (node (lf 14967070879) (lf 8707610882799672016918) (lf 14967070879) (lf 14967070879)) (node (lf 3178789) (lf 9076897090125446414440) (lf 3178789) (lf 3178789)))))) (node (node (node (node (node (lf 1204357) (lf 3326245) (lf 9224471044914414518380) (lf 1204357)) (node (lf 101716168335497) (lf 963872580610580538) (lf 101716168335497) (lf 101716168335497)) (node (lf 8560262142083443769540) (lf 84671790792716) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 14966972575) (lf 7453367393773962166294) (lf 14966972575) (lf 14966972575))) (node (node (lf 95118293049477) (lf 3293523) (lf 95118293049477) (lf 95118293049477)) (node (lf 16174686381) (lf 7600959357463881646096) (lf 16174686381) (lf 16174686381)) (node (lf 114912858267791) (lf 137448483930126) (lf 114912858267791) (lf 114912858267791)) (node (lf 132507057627309) (lf 9224263834251578359834) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 100615985504407) (lf 3359103) (lf 100615985504407) (lf 100615985504407)) (node (lf 1531963) (lf 7231763262812585050120) (lf 1531963) (lf 1531963)) (node (lf 134704470319301) (lf 9076743918260092289038) (lf 134704470319301) (lf 134704470319301)) (node (lf 9372063017957162926262) (lf 107763280150566) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 17044242358287) (lf 810740296400142376) (lf 17044242358287) (lf 17044242358287)) (node (lf 1614019) (lf 9076689871766028861448) (lf 1614019) (lf 1614019)) (node (lf 67626072694859) (lf 127556503011396) (lf 67626072694859) (lf 67626072694859)) (node (lf 1720444884563509310) (lf 8707773038774536716358) (lf 1720444884563509310) (lf 1720444884563509310)))) (node (node (node (lf 13355786375) (lf 3326259) (lf 13355786375) (lf 13355786375)) (node (lf 12550791341) (lf 981896882039767116) (lf 12550791341) (lf 12550791341)) (node (lf 99740291233317385855918146) (lf 9224119711366920847372) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16577798375) (lf 111060741341206) (lf 16577798375) (lf 16577798375))) (node (node (lf 43433863536651) (lf 3539297) (lf 43433863536651) (lf 43433863536651)) (node (lf 134702859460773) (lf 6346391615862070296604) (lf 134702859460773) (lf 134702859460773)) (node (lf 7583965261) (lf 7748326143371455447054) (lf 7583965261) (lf 7583965261)) (node (lf 132506990543024) (lf 9224434971037418749978) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 10330573028832560988168) (lf 1080943082922860560) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 4094124077) (lf 115457848393736) (lf 4094124077) (lf 4094124077)) (node (lf 65426780905495) (lf 90170020102166) (lf 65426780905495) (lf 65426780905495)) (node (lf 136905641238713) (lf 9076743931454231822374) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 999886538786652302) (lf 900814488306475052) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 918844288368394372) (lf 129751499767816) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 138003407855819) (lf 129755928952906) (lf 138003407855819) (lf 138003407855819)) (node (lf 3285391) (lf 9076861042636729712710) (lf 3285391) (lf 3285391)))) (node (node (node (lf 110511187370117) (lf 3547567) (lf 110511187370117) (lf 110511187370117)) (node (lf 15906349229) (lf 1080980466318344259) (lf 15906349229) (lf 15906349229)) (node (lf 59929625468941) (lf 8560199054298754662412) (lf 59929625468941) (lf 59929625468941)) (node (lf 132506789404841) (lf 9224480004834669281302) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 927837191354318991) (lf 3309933) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 65424633159703) (lf 9297978755151535980574) (lf 65424633159703) (lf 65424633159703)) (node (lf 1728595) (lf 8707610878401625505806) (lf 1728595) (lf 1728595)) (node (lf 1675405039931916340) (lf 8560172045895129923620) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 50029859659787) (lf 1143997876692082712) (lf 50029859659787) (lf 50029859659787)) (node (lf 16980091037) (lf 84671522357256) (lf 16980091037) (lf 16980091037)) (node (lf 135804116164759) (lf 111061009776666) (lf 135804116164759) (lf 135804116164759)) (node (lf 13946306041455445753914) (lf 8560181070686570725444) (lf 13946306041455445753914) (lf 13946306041455445753914))) (node (node (lf 98967590576260) (lf 981880382318731310) (lf 98967590576260) (lf 98967590576260)) (node (lf 127007486173319) (lf 78074720927756) (lf 127007486173319) (lf 127007486173319)) (node (lf 8389369941) (lf 1933420) (lf 8389369941) (lf 8389369941)) (node (lf 3326221) (lf 9003056054142271029322) (lf 3326221) (lf 3326221)))) (node (node (node (lf 9814001127880497659915) (lf 3490121) (lf 9814001127880497659915) (lf 9814001127880497659915)) (node (lf 855780697969049742) (lf 1144034165206794330) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 121509793800333) (lf 135249326424076) (lf 121509793800333) (lf 121509793800333)) (node (lf 1941613) (lf 7305793443383040573466) (lf 1941613) (lf 1941613))) (node (node (lf 936845489248256140) (lf 3309943) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 3825639465) (lf 7896107283534492270646) (lf 3825639465) (lf 3825639465)) (node (lf 8043744303020015894674) (lf 8560181040999756775438) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 69826975031351) (lf 9224281854147646013476) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 981871590655615122) (lf 783713201077731358) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 17114325167) (lf 9076545756577952743432) (lf 17114325167) (lf 17114325167)) (node (lf 5973385241) (lf 134151425392676) (lf 5973385241) (lf 5973385241)) (node (lf 14020088513050138345532) (lf 9224317900536851087428) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1035927981531652230) (lf 1135006070465912884) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 114912455614661) (lf 135249326424076) (lf 114912455614661) (lf 114912455614661)) (node (lf 6376087631) (lf 9076491721079005593622) (lf 6376087631) (lf 6376087631)) (node (lf 3277083) (lf 9076843034835289964626) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 1597587) (lf 3309863) (lf 137455463252086) (lf 1597587)) (node (lf 128104984289445) (lf 1135009369000796218) (lf 128104984289445) (lf 128104984289445)) (node (lf 8560262142083443769480) (lf 7453223273088327909388) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1827033) (lf 107762206408726) (lf 1827033) (lf 1827033))) (node (node (lf 774704907479523460) (lf 3359063) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 8855234388183685070992) (lf 6198817661073102192664) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 122609439662223) (lf 7231799294908138962958) (lf 122609439662223) (lf 122609439662223)) (node (lf 131957301805228) (lf 115459056353306) (lf 131957301805228) (lf 131957301805228))) (node (node (lf 118208171532435) (lf 702640711203520528) (lf 118208171532435) (lf 118208171532435)) (node (lf 8254873627) (lf 8559928836122088685576) (lf 8254873627) (lf 8254873627)) (node (lf 1098999269854716114) (lf 9076842997451894620174) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 66528440295513) (lf 108862791794726) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 10551960982613777399822) (lf 927833887450095656) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1613893) (lf 9002920909869565952008) (lf 1613893) (lf 1613893)) (node (lf 104576584825608357357895706) (lf 135253084520516) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 140204310257855) (lf 9224281872839343685702) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 11208417415) (lf 3359035) (lf 11208417415) (lf 11208417415)) (node (lf 1523884) (lf 1144026463994478659) (lf 1523884) (lf 1523884)) (node (lf 99740291233317385788735498) (lf 8560172032700990390284) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16577781927) (lf 115458787917846) (lf 16577781927) (lf 16577781927))) (node (node (lf 9961593105863934074890) (lf 3260771) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 134152768102564) (lf 6862999529118679597084) (lf 134152768102564) (lf 134152768102564)) (node (lf 7583965201) (lf 9002704740385986658318) (lf 7583965201) (lf 7583965201)) (node (lf 16846332147) (lf 9076897047244492931098) (lf 16846332147) (lf 16846332147))) (node (node (lf 119309428007063) (lf 702645109250031640) (lf 119309428007063) (lf 119309428007063)) (node (lf 4094074909) (lf 134149546344456) (lf 4094074909) (lf 4094074909)) (node (lf 103367511432038939215052822) (lf 111060741341206) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1121531562716496056) (lf 9224416963235979001894) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 1351717) (lf 981891932693938220) (lf 1351717) (lf 1351717)) (node (lf 47834058006599) (lf 137448081276936) (lf 47834058006599) (lf 47834058006599)) (node (lf 9224371956933029675210) (lf 137452510462026) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3350935) (lf 137452242026566) (lf 3350935) (lf 3350935)))) (node (node (node (lf 6198790635083801870468) (lf 3260741) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 130304812884109) (lf 1135023667417153620) (lf 130304812884109) (lf 130304812884109)) (node (lf 130306155323595) (lf 9076707888363561631756) (lf 130306155323595) (lf 130306155323595)) (node (lf 136905372803241) (lf 8707601877799440515098) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 26939175854093) (lf 3408241) (lf 26939175854093) (lf 26939175854093)) (node (lf 135802102669463) (lf 9297978760649094119464) (lf 135802102669463) (lf 135802102669463)) (node (lf 1522266157712302146) (lf 9224119712466432475150) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 139104933028053) (lf 7453376408669798318116) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10404369013426501156891) (lf 810733699330375708) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 4228341791) (lf 6125057697579801018376) (lf 4228341791) (lf 4228341791)) (node (lf 135804116066455) (lf 1261594) (lf 135804116066455) (lf 135804116066455)) (node (lf 139105067229371) (lf 9076689904751377694788) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 161631833489447) (lf 1135002771931029550) (lf 161631833489447) (lf 161631833489447)) (node (lf 8486430125394151096454) (lf 82472767504396) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 14832853205) (lf 1998964) (lf 14832853205) (lf 14832853205)) (node (lf 3522833) (lf 9003074068540780544074) (lf 3522833) (lf 3522833)))) (node (node (node (lf 42334217707533) (lf 3244363) (lf 42334217707533) (lf 42334217707533)) (node (lf 3288703017) (lf 1135043453861691459) (lf 3288703017) (lf 3288703017)) (node (lf 8117504253868195217548) (lf 84671925010446) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 68726792478765) (lf 8707745992987516633114) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 14161207443) (lf 3449251) (lf 14161207443) (lf 14161207443)) (node (lf 8120639513) (lf 5239505895649074839560) (lf 8120639513) (lf 8120639513)) (node (lf 1744981) (lf 9224263827654508593166) (lf 1744981) (lf 1744981)) (node (lf 140204444672215) (lf 9224317882944665042980) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1286173) (lf 900806791725080606) (lf 1286173) (lf 1286173)) (node (lf 1564861) (lf 8560172030501967134728) (lf 1564861) (lf 1564861)) (node (lf 14564384981) (lf 108862791794726) (lf 14564384981) (lf 14564384981)) (node (lf 139105067245757) (lf 9076843027138708570180) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 22542605918217) (lf 918834384642531382) (lf 22542605918217) (lf 22542605918217)) (node (lf 128107132035271) (lf 7453160222693544607756) (lf 128107132035271) (lf 128107132035271)) (node (lf 8523604055) (lf 7748371183765775745046) (lf 8523604055) (lf 8523604055)) (node (lf 3473693) (lf 134154512400466) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 13221568645) (lf 3440941) (lf 13221568645) (lf 13221568645)) (node (lf 128104984289417) (lf 981894675969933379) (lf 128104984289417) (lf 128104984289417)) (node (lf 43435877294091) (lf 7231871351402665394188) (lf 43435877294091) (lf 43435877294091)) (node (lf 1777873) (lf 7453376400973216923670) (lf 1777873) (lf 1777873))) (node (node (lf 918828892453707908) (lf 3359067) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 20535787572) (lf 7822176175558769311768) (lf 20535787572) (lf 20535787572)) (node (lf 999913480378728590) (lf 8707538820807587446798) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 1657386792527724592) (lf 8707908122574102265882) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 6715326495144419672198) (lf 783705504496336912) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 138001394393243) (lf 9224011622776840503304) (lf 138001394393243) (lf 138001394393243)) (node (lf 1761367) (lf 9224434964440348983310) (lf 1761367) (lf 1761367)) (node (lf 13872496542763149099064) (lf 7748542329347709157414) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 122606218076311) (lf 1080956277062393896) (lf 122606218076311) (lf 122606218076311)) (node (lf 1459212463588810818) (lf 8707809033486695284744) (lf 1459212463588810818) (lf 1459212463588810818)) (node (lf 138003542139083) (lf 127556637229126) (lf 138003542139083) (lf 138003542139083)) (node (lf 140204243140798) (lf 9002956972751445442630) (lf 140204243140798) (lf 140204243140798)))) (node (node (node (lf 22541666230281) (lf 3522875) (lf 22541666230281) (lf 22541666230281)) (node (lf 11068532865974057410572) (lf 981897981551394894) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 119860459299010) (lf 7453376395475658784780) (lf 119860459299010) (lf 119860459299010)) (node (lf 66528037642313) (lf 9003056025554968707094) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 113810124972175) (lf 3211625) (lf 113810124972175) (lf 113810124972175)) (node (lf 3825655847) (lf 7895963155152276619294) (lf 3825655847) (lf 3825655847)) (node (lf 14027448465) (lf 8560027918612425900046) (lf 14027448465) (lf 14027448465)) (node (lf 16846315731) (lf 8707610890496253411364) (lf 16846315731) (lf 16846315731))) (node (node (lf 118759605084310) (lf 878300893584719896) (lf 118759605084310) (lf 118759605084310)) (node (lf 12685107373) (lf 7748308125674411048968) (lf 12685107373) (lf 12685107373)) (node (lf 135804250415303) (lf 1228822) (lf 135804250415303) (lf 135804250415303)) (node (lf 69827377979451) (lf 134151559610406) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 160532187643941) (lf 1144008871808360492) (lf 160532187643941) (lf 160532187643941)) (node (lf 1468220762757849154) (lf 78074720927756) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 9224362949183415074970) (lf 134154512400466) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3178761) (lf 8560235117180634153034) (lf 3178761) (lf 3178761)))) (node (node (node (lf 7379454317793767399558) (lf 3211591) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1360121175547961358) (lf 1117010363385823299) (lf 1360121175547961358) (lf 1360121175547961358)) (node (lf 112713566560397) (lf 9002956940865608237068) (lf 112713566560397) (lf 112713566560397)) (node (lf 1117024664621465768) (lf 9224110711864247484442) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 79724190736521) (lf 3178869) (lf 79724190736521) (lf 79724190736521)) (node (lf 135801968320663) (lf 9297969755648862617644) (lf 135801968320663) (lf 135801968320663)) (node (lf 118211795902611) (lf 8560172033800502018062) (lf 118211795902611) (lf 118211795902611)) (node (lf 1135043461982863540) (lf 9002902910864219226148) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 102814874558611) (lf 918820090991370268) (lf 102814874558611) (lf 102814874558611)) (node (lf 12819325111) (lf 90169080578056) (lf 12819325111) (lf 12819325111)) (node (lf 9076770979996205891734) (lf 91270471270436) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1144052860663513306) (lf 8707773037675025088580) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 127005338443943) (lf 837768491234181172) (lf 127005338443943) (lf 127005338443943)) (node (lf 57729259987013) (lf 107761535320076) (lf 57729259987013) (lf 57729259987013)) (node (lf 14832804045) (lf 137455329034356) (lf 14832804045) (lf 14832804045)) (node (lf 3326231) (lf 135253487173706) (lf 3326231) (lf 3326231)))) (node (node (node (lf 9887797121271134789642) (lf 3490125) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 7583703081) (lf 7822104113566684741648) (lf 7583703081) (lf 7583703081)) (node (lf 8707854109071898083468) (lf 108861181181966) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 62129722466349) (lf 9224254827052323602458) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 30238650343447) (lf 3219847) (lf 30238650343447) (lf 30238650343447)) (node (lf 16711622839) (lf 7231754255613330292744) (lf 16711622839) (lf 16711622839)) (node (lf 64327135158341) (lf 111060204470286) (lf 64327135158341) (lf 64327135158341)) (node (lf 135805995245751) (lf 9224434976534976888868) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 10478164998020038606860) (lf 963857187447791646) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1548465) (lf 9076680864566774104072) (lf 1548465) (lf 1548465)) (node (lf 14564368585) (lf 129753513033766) (lf 14564368585) (lf 14564368585)) (node (lf 1139548161054703836) (lf 134153572876356) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 57727112224777) (lf 963877534855512118) (lf 57727112224777) (lf 57727112224777)) (node (lf 128106595147913) (lf 9224047653772882788364) (lf 128106595147913) (lf 128106595147913)) (node (lf 14967070935) (lf 7305658333195195957270) (lf 14967070935) (lf 14967070935)) (node (lf 3440927) (lf 134155988795496) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 882795696314450053) (lf 3162419) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 8560081976655523119240) (lf 1144024264971190339) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 58829979639883) (lf 8560036924712169029644) (lf 58829979639883) (lf 58829979639883)) (node (lf 1990887) (lf 9076689879462610255894) (lf 1990887) (lf 1990887))) (node (node (lf 43432789811215) (lf 3408225) (lf 43432789811215) (lf 43432789811215)) (node (lf 4094074917) (lf 7896017195049270280216) (lf 4094074917) (lf 4094074917)) (node (lf 5436465229) (lf 9224047654872394416142) (lf 5436465229) (lf 5436465229)) (node (lf 132507057856689) (lf 9224416956638909235226) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 7896026205551489900678) (lf 927820693310562320) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 16845856923) (lf 91268592222216) (lf 16845856923) (lf 16845856923)) (node (lf 52232641470487) (lf 9076897040647423164430) (lf 52232641470487) (lf 52232641470487)) (node (lf 136905775456473) (lf 9002920926362240368678) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 105014031999119) (lf 783720897659125804) (lf 105014031999119) (lf 105014031999119)) (node (lf 117111478853765) (lf 127552476479496) (lf 117111478853765) (lf 117111478853765)) (node (lf 138003676356819) (lf 135253218738246) (lf 138003676356819) (lf 138003676356819)) (node (lf 3219847) (lf 127556637229126) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1188989886728896521) (lf 3440961) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 12684992677) (lf 1144027563506122819) (lf 12684992677) (lf 12684992677)) (node (lf 59928551710789) (lf 108861046964236) (lf 59928551710789) (lf 59928551710789)) (node (lf 1621357445551554600) (lf 135249997512726) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 113811198828687) (lf 3506539) (lf 113811198828687) (lf 113811198828687)) (node (lf 7986470967) (lf 6862999530218191224862) (lf 7986470967) (lf 7986470967)) (node (lf 16174948553) (lf 9224110705267177717774) (lf 16174948553) (lf 16174948553)) (node (lf 68727597867061) (lf 9224119724561060380708) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 32437673631771) (lf 954846689523949592) (lf 32437673631771) (lf 32437673631771)) (node (lf 12685058205) (lf 7453178234893030866952) (lf 12685058205) (lf 12685058205)) (node (lf 135804653068499) (lf 90170288537626) (lf 135804653068499) (lf 135804653068499)) (node (lf 69827243499579) (lf 9224471006431507546150) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 99517413499013) (lf 900815587818102830) (lf 99517413499013) (lf 99517413499013)) (node (lf 127008023060679) (lf 7231763265011608305676) (lf 127008023060679) (lf 127008023060679)) (node (lf 6241869901) (lf 1900648) (lf 6241869901) (lf 6241869901)) (node (lf 3358987) (lf 9076743951245441122378) (lf 3358987) (lf 3358987)))) (node (node (node (lf 5033271307) (lf 3342663) (lf 5033271307) (lf 5033271307)) (node (lf 12819226791) (lf 1080983770423492698) (lf 12819226791) (lf 12819226791)) (node (lf 130306155323589) (lf 9076842996352382992396) (lf 130306155323589) (lf 130306155323589)) (node (lf 8255283307) (lf 91269800181786) (lf 8255283307) (lf 8255283307))) (node (node (lf 97316510998665) (lf 3211639) (lf 97316510998665) (lf 97316510998665)) (node (lf 1107986675685179542) (lf 9298276000423524368428) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 120410953375891) (lf 9076680867865308987406) (lf 120410953375891) (lf 120410953375891)) (node (lf 2023543) (lf 8707773020082839044132) (lf 2023543) (lf 2023543))) (node (node (lf 120407194820755) (lf 963877533110681628) (lf 120407194820755) (lf 120407194820755)) (node (lf 12819292335) (lf 7748380183268449107976) (lf 12819292335) (lf 12819292335)) (node (lf 5973401685) (lf 115459727441956) (lf 5973401685) (lf 5973401685)) (node (lf 1144052310303523002) (lf 9224281871739832057924) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 819750800968704134) (lf 981891933230809140) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 99135754527527676485877828) (lf 127552744914956) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 14832738461) (lf 8559982887014198624278) (lf 14832738461) (lf 14832738461)) (node (lf 3490073) (lf 9224480033421971603530) (lf 3490073) (lf 3490073)))) (node (node (node (lf 112709673787525) (lf 3162451) (lf 112709673787525) (lf 112709673787525)) (node (lf 11879702673) (lf 7379481334988652527632) (lf 11879702673) (lf 11879702673)) (node (lf 52232104501263) (lf 129751902421006) (lf 52232104501263) (lf 52232104501263)) (node (lf 13429734148749316948012) (lf 8707755000186771390490) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 1252030385236410391) (lf 3391869) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 12416524441) (lf 78074452492296) (lf 12416524441) (lf 12416524441)) (node (lf 119311307530437) (lf 8560235084195285319694) (lf 119311307530437) (lf 119311307530437)) (node (lf 9372063017957968363734) (lf 7305793449980110340134) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 120958896808090) (lf 1134993975838007326) (lf 120958896808090) (lf 120958896808090)) (node (lf 565315) (lf 8560181037701221892104) (lf 565315) (lf 565315)) (node (lf 14564270233) (lf 137450094542886) (lf 14564270233) (lf 14564270233)) (node (lf 1139544861982818492) (lf 9224471022924181962820) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 92919941079177) (lf 1135007169977540662) (lf 92919941079177) (lf 92919941079177)) (node (lf 119310502109321) (lf 7453178237092054122508) (lf 119310502109321) (lf 119310502109321)) (node (lf 14967038159) (lf 91269531746326) (lf 14967038159) (lf 14967038159)) (node (lf 3195173) (lf 9224471042715391262824) (lf 3195173) (lf 3195173)))))))
set_option maxRecDepth 524288 in
private def p43046 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x461e1128045018146161309154a307022c008518184c200ac0f3517f871618928bec31f046145ee1299154a2f31d8c33d5177a03a20821d9d023076545d629383b680b3018402c508d804a42328b9c70d0dd110e62d48438a2e303bc090516f87020edc374885b11cb232c47248fb919623ea8b6c01720f5215e47b885722d70e041d9516980fa094287bc1b90ffb187487b87fca2cf0a6c36b5165803a070a8b1c0650f494586809884aa037406c47c515f88f242928adc02922b545761299092a2b703b40c98120a2b303b40c9816ca04b0e0481248af915e13428abc80b039d45560148193019122ce459861ca2a71b9c3a55033802a004280fc02121192b66310801b074d21a60a08ad88f9722b481947a18c3a407c1d94059830e02c400187a10f95015e02c800500ad1f8609483e310d21f82366c6cd0c491a6e1a1818284ef09dc31d869aa2a30a14073514f8bf61e5a8a6c6010aa11036261828d01d1102e20586170819452e1a3877ca29312e48a3c5d10c31451608481aca287130407346d38da645062ec877aa25b1acc896510b802e442a89fc60d0c2211ca89ec5710bfe44ee2598618a23b0de41b8911ca27300a406047f58c161fd40c847cd8c161f3409251378aea04da89ac0292201204640881cea267098411847cf8f9e21a6423886881a709e425780d2a263004c008512f8d5a44b63138624a2570e2400b83ed074d44a60ba912792061fc645287f0a24b18a4208512387da0152890c6ad0c49447e3578758a23b18c413350178712122c21c47fb871203bc35890168f6b1ed43fd511b87da014a479c1290fb71f6c0ba412786da049c41f87dd91de1f72416c83f06d90b2647982c90f6a20b288cc8f10fbf22943ef51178056004288ac10b02711fd63fa889c8f9b1f7447788a08f671ecc3e647f592121fd2889c6eb2223208446fc8f711bd443e1879048a21b07fc0e2510b88020e9a884c39911d743ec0db482f905e23aa467d01f0c3920564678814a02b21241cc48a9915218723f5c61d202a10aa3edc7eb12021f6a432c8d310c9441e00c801091a3218c47788d0a20b00548135103842a070a880c0ed002143fe3588624a1fb40d442a48ff920223fa87dc80510a3226c42850f9872a212630e884921ef23d445450f58706018c215488589a21e96001888511961e92879c19302cd425e01f88090f6f23d43db48119022425c1da50f18a8a0f4a877c03107a543b60788010a1c7181430c43d387120f4a865c4b921c513f630590cb09f943ae19f815902fd43a61c68552a1cf0d5c1bd50e58d5e1892871c39b081143862fc8618a1a70e1c25985f921ba434c30c84310aee0eaa86fc39b0bae11ba86ec5cf0ba20eaa41ec83d06d9434e25990d30c31436e27384e90d6e16d286cc43108e5435e10d82250c56079a86ac38707514326864836ca1a70fa4249470787120ef400847038e06187c38350d1858235f2834c7b5114d23b60e982d88fa341a43e847b18f6223b2867c901102906062ef808d0301433630584fb2197227c445c901111521de4528876a19320ec483c909120d431e21885b08fc71f8c862c8f70fa13bbe77785891dcd430e2be872ea183054c44187e591c61f9285fc613082142f626380f29053194c36a47ed82f20a8c3f688ef105142ee3598624a17306ec85bc33d055542d63158624a1670cf4141837aa16315dc25c839b082142be2fe85b0a15b17743bf50ab86b60692854c86f1105429e47187caa14b0e2c21c482f921220ba1e5c3890795233e48088cea147238c47c50a1870e0fac1e548cd8c1614a444e888f9212223a43dc8cd121221ea3d5c8870d921eac46d48c191ea230284fc80b039922ae455861ca13b20343e9c8cb0fa5217644d885c8f5f204426887af1111426e8288808a1331ebc40850978f5e217a3cfc79f0702215c1db5089870a42223e4c8f70f9142562a280310241424e83181d0a0bf0b0c82f9056a1230e04811482390ba226c40747a790461e9c847c7a50005423600b8010a1170e142909089876e1344843c85711ee2202437c8e310dd421602e908387321e6e424879b0f331e6400148078f5e201a840c38b0036115c1d544cf870a133a83fd03510fd40a60019029037141f6161852120dd41ee0118010a0f3226c44348af915e187283bc61d099e22be457907591962212839c3eb0ca9202e30e880b11ee22aa838c4550d1541be1c284d120db0a64835c88711362092834c8f71041419e16190498c3a412414c506580360042831c80b0f3e208414c50618526417e0e8905da026208282dc82120b31e7c40581cea0af0b0c14c5055915e1872829c81f20a323d43fe504fa09a412430e504d85420a5a3e0c8f50f81412e1c186610f45405680a886ea09322bc823c8cb10451e8647187a0a08b035c01080c4a08740ec2174871913621c2820c383087e10b281fc02d00211e8e216886f0f4640f63d08002a077406c4375039a03a21b281bc86b206b23d4424503387061872818c1d120434084405502f8c3a22c43d4c7ab0f52000a816c029002140ae00190298ffa23d43cc502780420042812c3b72047215c810c79f0f3b1e74001501f9156407647b8856a0371e8c80cc8ad0c39405e2a284eca02b238c456501391ee202a265c38509951a6625582770c761a62808c3b9080d) (q (ReplayFast.packedGroup 6 0x15ec09b52b7850e1a9a95ac29b03894ace161923b839e07a491d52b191ca203291dd23b0389432631590c8a55f045c2ba8550a443149491052ad8a420ed2955c4b5079d432610081e28f0b43243c252a987ba238a953c86f08594a9617c8222a54711e4950c51707994a7e8e188d2a53b0a34062529b854a071294cc585099d4a5e25e9150a52b145c2665293842a0fdc32c5291899a4a3e1ea851707a14a3628b83b6a51718a41e7528986e6089290bc401242d4a1e2c29244a50b151486f83d109660f4492283f324a94a0e81e923f10de446a940c6b709d613a42989254a4ff40ac0da527d8eba1d641b1914ea4f71d7c3ab833b0efd49e61a0877ea4ef0bdc396527587b2238a939c395239f43ec0da50db88fa436a170c4eb09ca001c28b91ce85bf0b841b882dea1b7436c8b5527187ae0e52937c6e50c8149b61839056a4d7094c0e85267885a16149335269858a4122933c4eb09de0e62932c1f3039d498e1f583a6a4c3141c1d5511b87aa446a92fc5850a2e491292ec2c52359496e180872ca4b3006c00b8afaa4af491c27552558b26167c30c525380360e9a928c75d0efe0dbc3cb524f918222a2926d0512431492e283924989d2491e00383aaa48b1adc276524381b2023a920d035072946ce266888310fe21bc81a842b23660e4a91ec62b247948fe3cd8394a47b082416581e4a4770a6c14a47cb885621bc3e5523989761a9a91bc4b50d4d48d61ea83a2a46742a4267523186e60de416e522f90ba0ed2916c7810dd546fe2c491bea457005c0295229858a47da913c3ab244b13bc267522380664822910c2c70205469e1e983d108f20f548d3521f802e0fb486a521d87ce0f3a90dc62907d60f3a90cc1ef0369485e00b90d4a42b12c41d352098c524822909c3830f5148460168031191d483e16381d0a41b4314081520b91ca22fa81cd039085d443688688e6906b1fe441a487d90fa2272904c3eb07a1481e46783b4a40b10ec27783aa8fd70e0c21f87eaa4070e9c2b792018bae18628ffc6590caa0c048fec5730e5947ee2c284d0a3f30e1c31251f785420a528fac3d509de43528f9c1ef213d47c6374863d039d477e1ea91df21a947be1ed83b4a3db1c3436351eba21a18728f4c3a707560f5427791e7876a479684384cca3c704043e9908ea3c31ea44128294a3bf13bc266431d85e60b7218bc3170639477615281fd0389476e25e80e8863b0c741bd51d98bc20d1c0c151d788ce0eaa8eac0cd00e9474e23e9024a3a30a6c14b51cfa1aa0f541da51cd85361b628e5c3d90769446e88d83cea39313dc6ac51c783ee06d28e2c42f2387145c23c83d2a38316241e783d108f2145c8dfc42f2152234a8ded079100946ee1ea8394a3730d143bf51b7899a46d68358294a3670f5423c83cea3631abc3b6875ca35f033481e87c300e946b615091ab852a46a682981b8a34f10ac8d2d0370729468e42688b10d0146861c38010a33f0e1c872519d9156466e46f86e8a3331d8434a867aa32f20743d65145803a0eaa891c43f073123b6018838911d9446e23c842aa21b41e4266510b803a071a86dc42b07aa10ec1d350b3a03a0ed2484c4cd20fe0e623e8c2950fa20402465c389119524061f6802700a123de221842a91eb10ac81b839291df209c43948ed80324402471c43f0729236623c842e91af0a6c0dc48d38b121342465c0312201231623e83b6917f1bac26887810b0a1d7a45ec29103711ebe1c287ae8fc315ac3f047ed865e1fb245bc38d21b5229600b91229137005c88d489385f242ca423c2f311d90e661bf839887270dfc1c9439786fe0e5a1cac37f07290ec61c083b0876b0e041da442b870610aa216c383085910a61c18428884f0e0c213442f870610ba41bc847106d206e423881a8fe7211c3f94867914a224a41cc8a510cd1fe645287f8800720e400148279072209a3ebc8390fad1f1e41c87c68f7b20e43de47e991361fa23eac89b0fa91f1644d87c48f77226c3dd489f91a6227a43ec8d310f92076469881c9033234c40c489191de2242446c8ef1119218e47788629063240441840679212019a44bc909112d22d646588d88fcf232c3f348b191c623123e1c8e30f85229e47b88b68f7323dc3dc48a391ea235a450c8f51169199645f8664913f22f4332461d91621872305c8a70c152276451860a908722843054841913e182a3dfc89d0c150db6421836c8f5b21041b640678f7e019a001c7ad000513361c284cc89a30e142685065870e41921dbc381076d09de2558276a1e3180c8a2469b810e1a6a1d4c01d075143ae00a910ca1bf00c487850dd870e4372865c577219542e625c90dea0d30be485c43a7870e0e9a21ac38b08690e961c383a487570e1c1d544e9871a13a2273c38d09cd13961c684e487470e1c1d143d187120f421e6c38907990f3e1c483ce89d70e3427544ed871a13b2219c38b086510de1c58436907f0e1c88548138baa43aa0c0c343030107e60fc836d107e23bc409484586da182c8348844907720ec1b6519586da211c42251538326030a47cc02d07a522b606b8092910f035c061449b8c3a412445888ad1136238c44388f922a6134224ac49b0c221252825c065087e412a408c3811021464e80e87fea3230ad414c518f860e08cc117518d84c200ac064518b802e103a8c4c249045d) (ReplayFast.packedGroup 6 0x523613e837aa917177c0c154898bb6060aa43c1c705f2070aa42c0150422070a9d5c4cf275647b2a41c01504220712a40c3dd072951fe120801926ca0be40e3541180665042a3ec4350d1a113c354547b897e1aa2a3cc01503fe070c19e81c4a8ef153c08e5475840218ac0e19473800a0792a38c03307a551be11f822ea8db0cec117546b866a08baa34c819106511d6258849688e311d430a8470a8cf1c0438485730e6151961ec8394a8c718143cb546185fe045aa2fc025040e077a987c631261d512e2c3944a809b15fc026545d8c564392a2dc5a72489516611883370459515e3028794a8ab0c4c0b28343045d514ea2385e102d151461059320a89f130c14680e726661a9aa26c5712291512e2179449a1521342a23c31f0eb61d7c11781690d5e0d143bf9189030551161239443862a08baa20c249231202540adc33902b605faa1fc45307d21862a1dc631006650eaa1ec22d06ae0bcca17543b83c60bcc1188357286350c4118543986c20454a1bc603035950d624a803306c2181c24a8497035a18c4259811507a150ce122822ea86308b4a17c283066e0deaa16c1df28570d5c1185429847208b2a12c02b2849509ea108398a84b098406053d38c5a4f4aa11c43b0731508683f84cea113148c844541f83de0734a0ed24d1011506e346868f068250662ee877aa82f12d414086a8a82b0f5c31f916b2827217445c54118c620f3aa07c693281b1a34a05c4bb0d51502625f86a2a80f180c0d3540582060edc3eb885ea807008c88054018ade4ffe2ff8618a7fb0d6c2fe816103514fee331858d085d45a61429168a0870e0c821486d858221b29fcc0d700261f3c04893f7868605fa9fac0eb27e709fc11653f18dea49da9f7c5730e5d4fb62b784d30aa94fae07785470d6a13a29f4c56302494f9e0838136a7cb18041b186fd0f254f8e118822d066e0a1412853e188aa10d29efc3450d121df29eec581060604ea9edc28d01d54d460f9864126a2073a9ecc5710afe04729ebc581026d4f560098182a7a700c42a783d2a7a31604398411f87fa196a08dc11b0016047a9e7c6210cad4f362d38436a4a711a492953cb845a0d6411753c98ba2175c27553c7812e024414280e885631f2486280b12386040a157c2b106ea0aba9e2c013005204b49cc53c38a420ec29e0c6a90d460a049dfc23d04594ef611681e303ce08f49ddc2f306f54ee60c382c51589457e2c2915ea76f10ec9dac47908694ece0f481caa7630c1c11853af80b61ea29d6c08b08ed4eae83c88daa75323ac1cb53a788f245aa9d2c457107d4e8e0f481c4a7430dfc817539f846608b29cec4731577006c2364ab989ee2422553caa71576050c55c539b89a616c29ccc0d700a11fbe20d902e8f670c7c11740d382ee034c3d987eea72f07cc0e6535b87064064437905520ea4d6c21348d991b20f4a9adc47926b60f4a9cac01321d94e4e1608294a05740ac90c53918a8a13b29c7c7c9015d22b60bf80948f9f004c45643e38f9e0f8a9c6d051036d4e2e2c484cea7130194217503ba076109a9c3c3d5072d4e1627b8396a70700cc0f25381a0aa4dfe8238294a6fb18ec0da51cfa39e0e5a3d0c3d70f414dee1178437060e16143a4537984a608b23f1c18700c2054c3f18102a6ef14944575375870240ba9b9c02121d94dc60128010a6df16a421b536d88ae10d23cfc79f0ffd4dae33087ca90af11f442b90f4a6d300cc1e853678c3a484e0319212a6cb090400c81c2a6c7094c9655361856a46028cec2c523394d7e012801503fe01529abc01526ad4d7635b8624a6b7145c268524fa49e1a0244dc02711354d660f881cca6af07fc0e15329a6520a5a9aac1f1036a4d4e84d81cca6a3426445d534f844e1d623d1c3830f454d3618f9188a56b07a495a534b804e44c29a4d1e5076d4d1e8fd90a4a68b060c0b350fba1f606e28dac4cd054246d29a1c1e9268308cc0da533f85ba079299ec43b07294cee47d874aa67301843d444cba0f2214427b84cb266f4a3c1cb44cb89ee132a99ac02707a14cce124822ca66321241cb532f821a06a247fc0270021210647f884080f7059403d80c0a65b161c268532b858241228eac05b23a946be02d91aea65341ac2675327836a416682c87fe90db40840e7485790ae21b2992c1ff26414c8e22e8434a64300940f1531f87ae4c6a98ed0fd22d54c6e8b5924110a943e61eb90f8a6330bdc39753178b9e16d298ac231086a02fc9865313803a0e9a988c2810d4d4c3e01981e6a61b0d940d5404d809a0bfc09d530b8aee15bc1e553098a120fa4983c01b21a94c1607784e8a6071adc2d5930181e213aa97fc3d50cb14bf606480c325f709fc07552f98e161ba297bd07909a14bd629083b6a5e745dc14a52f185e20b72977c3d507a14bb63e38872a5d714942665267887e499a974c4ef25cf161427552e5856a0792949c21507ee4a4c0e183cf050e48da971c2c3039d4b8616381cea5bf145c96ec4ef09d14b6e28b84ef09c94b662d580f124894b5e1bb837905594b561a082aca5a70b1414c50ed871a43b2968c1a901914b3e19e827b06f54a0e1c19282a4f31d7c3ac85d324f14b363868640a5970b0c0e552c989ee1b22963c2c305294b1638686c4a58707a40e652c189761aaa95fd01303954af627b8d7aa577110c21f8c16a573))) (q (ReplayFast.packedGroup 6 0x558ab01c243292d545e2b69516a72303bc9c853e785ea4f9a9f6c5f727d94fee03293fa914b009c452484786be211aaeec02f2bb956561a19594a8e318c4a38551f8c0a547aa92c6292a491e4e1b48792aa2b0da4a8a53698c624da2a88c3812a214f4618193d0a97b0e1ca5e53f18ae64fc29edc4c327b54f5e18193d6a7bf17749ef523d805e48f234dc5db0d35452e2f0914aac0310ec21a51e589ee4ab429091e4abff161428b84ecabfb0f741cb55fb83ca079c0fe81fb29ad57e6008805101da57de17f8136abeb12dc07355f38a1a185c23b55f1868a17643be55ef871218c431255ed88aa44aaaf5c2a7038157a619a82b2abcf0a8464155e589660e9aaf1c50709d2578600390d48b730dcc1bc82d88b6f16e430685b6abbf149c1da55dd8c5e0b5c0f355db8ba61deaaecc33b0e9e1deaaebc2e91079575614586472af5574e1bc83770551574622683a72b9f12cc21a55cd8bf61e52ae5c06f046d1da62e68768ab93090c1154ab1827e2ac23d5c2a10f561332ae3c52123d1518e3178624920b1d743ad86b328c520de41b8904ab8b11e482155c3848608ba34bc6b50a8613b213cc2790d2d570622e8436ab7f1c6432a55bd8e32195aa24d449085940ee81d87a2aa7f197ca9f55bb8efe1d72adcc6f10f2d56dea9e8128ab6b1abc3af48439086224429655b388ae006c9b684372a0656c686983a6ab5f1adc2d390a528c61d7aad6d50d0c3156ae13d8250a36317448d855a98baa05faad3c00b079e0f4c1ea85172a0d47268e48d66a7ef17549fb55a58f4a133aad1c38506fe3d82a71d58929c556863109026ab3f17dc2a9559d8fca0532903c38107ae481aacdc2fb2b3315ec09d559784c2078aacac08d2915564e14280eaab230184001558f8a12142c30c558d88aa10da8dfc065237d562e24190a4ab130f4425983d2ab0f19bc3645585826a15d42bd84e4ab070cf41545581886e12c4852557f8d5e1dac3ae557da1e215d40848371026d2aee2e88472812b025404785d1157555ee25a86a8a66b0fb499a557990e610ba879c00721e51e4e3048792aaef13dc8f655758ba20ea425c94ac88730e2c21c557384c6096c1bd51d78036475aab8c6d505fa1b6a0abc00702ae025aab7c45708654496307861107a644941e6556d837255ae8c78296aad30c1c117556787d24352a00c4b10d6e4f2435b9245280213aaab2c395082a45aaab1c4ff21a90ea61c383a8aac3004c813555f86fe4052aaed3e10bf210daaadc62723f15566357876b0eba1d641b3914ea0ef0dbc18d94bf296d20d61c29076831f0d3c1888835031d555e31483eb0cb155561008658aaa70c1c9944a97846a06d253eca7d00722a5aaa8c1d12a9f0a64aa6c2532761552e292906e8f5f1ebc0e655498d4e1972aa3c3d503d2196aaa2c02d0916030aaa1c7190dad550635a8624a0770004331903aaa7f1d8c927553d8fba20b23b2c3330ec954ee38c865aaa731e9c14c5537804a081c02b953585ea0792a63c4b7298d54ce103813100ad54c617c82f103c954be1bf87a8aa0b0f7438683972a0a1902126c019049a071a9cdc5cf0bee4e6aa96c58b09a154ae0c9915901da54a60b295278baa060aa92c3f7004e0f3aa91c055009e54862b884c10c314f3e13e8281279d547e1c4838b096a12422adc6230daa1b641a082f906f5155e2ad860f0aad54761c383890c261854203551b871a0e242b88550895312a42e28842aa330e1c1c486110c1e101aa8bc2ef0e25545630481acaa27008c090551186fe0e0c7a1550f8b16133a56cc45715b154362bb856f07a1542e3068615092d542627b9507899a41fe83f83968dfb0d8c30086fd0f2d1b4e1a086d2aa0b214445c5503891610d2a80c389077252ac98985d7075153fea3d92ab0d5153f6140941728f65042a7dc62b0cb153e631790baa9ef15cc39554f58f6e00faa79c02f05a2079aa78c523099953be26080e8a9db17e424c54eb896a1a8aa74c70b22dd539e0ff8015004a18ac86481c526ae53960f2835f05e24b3a8a1c025002a450c17d81c4a6bf09041175143809e450c9af54e388220f42a70c3690c1206aaa6fc5d30ef942fe25c90bf08ed4c6e1ec931aa9bb07f417d81c0a9b71df436d54d38472534aa68c259044e5342a6cc22f046208fc11c94d784be0deaa6ac62b04020bf417b9473a8e60712a69c23f0c56080411390c903c200141ab81c505e20deaa68c20128eb08b411794750382097c178949aa91b0904a4654cf896a505c116823904861aaaa66c2430d1d4a4e3148015042a009c0e182432525532ea5f8794a91b08b411793cb2919532631393c0a9671774a5954c784fe02e407354c589ee509aa61c241048611daa60c60d08ed52fe1b3835d046152f62be8579075152ee1af942aa9730d9ca3154b78eb61d7c357877ea96b0074a4a54b3a7be51b43be54b18c0a0d8c3c954a9a95210d2a57c2810d5552b62fb86190ae215bc1d454aba27a17fc1d4856f0c3152a600e83ab086e4c4c2bb85f90b9e44eaa53c435294b42941e783d3289b17dca2654a3897a03aaa50c2430d25527e301930ca93b4f2c133548d803209049b2947f291a071aa4dc33506f521064208764a933161c2675497800a5256117822d0386523e0e39487066a523aa46c3352919524e18f816aa92308bc116948f86b2) (q (ReplayFast.packedGroup 6 0xd0c09b5735916219eab99c30f0cbe126a0afc00b0862057c0615731800e10dc0ac8090ae5f579424c572d861e197c82748fd904e23f2b88c0d7000e10dcb8893f8ae57579421b97298b461262b93c1f72e4b1ea4b36563da38e58f41ca57238cc222cab90c5230702598ab81c43b2e0519ae335863eae3f0f6427b96f6ae3b15d409a571781ae002c0039716ae370f648b5571989ee56962c480652b4946fe33091beae2f4e64afbd5f700a55c563068615092104ce099804eae270f64b2857118baa0242b87c65f1fd142b6856875cae1b035cb7e85fd01855c2e32f8fa4adfb002cb7e537da6fa19fab84c523076d5c1e9388dbeae0b08cc0658092ae070f541d2570189ee3672b7fc4f71b9d582eb058dce8f371e6cafe56fd81ae4114b7dc0c306ca06a2b7cc52307ae5abeb7a96af10aa10ec92052a78f4a53c2426d2a71099580623c9601247d5bde1cb90fd2de958f633b863ea39f0f5c0f8963d26f2473ab7ac52307695bceb5783b50876215481a9270826f05fc0468136ade305fc04181378baa10da099c133026e15fc02956ef8ade1432b76c60d0c26154ab75c08f0126177c0bf56e9847608ba235c46b0c314c5e2fc9316adcf145ca3856e58a8a0f42b71c1f103de2c3ab70c4510c32120c21a48498cc22122b6fc43f25055b7667c84f719e15b6e85284350bee17442d956d9891211428edc08f23b6025ab6bc00b000e0fdc02a53a987ba4ea2b6ac8492bf94ea60fb93a8ad230f5cb484ae5867e0cf45728377067e0cf4074808eada715bc28a56d18f762012b67c4350bf216cab66c2f12bd15b2e102837aad93185424c56c7867a51aab62c7630e915b0e0dc86812d8322c440056bf87ae4cc61bf9330ad7b464c8b55587852a46ac364c8210466404c935822c8cdb1b243369586ad774b1cb5cd06b09995ade1ec93a8a1f743ec1cc56b5a05e5ace42f88532ac95ac642f83b4ad5f10dc21a858508f2134484383b0ad5b33ac27b8ce4a67f0dcc1bc8205267d58761b3870095cb025c25e808e88a31144b0e4ac3891214f48924abf86ae5ab2558c36f06ee0dd416e822503c92abe386919c95532abc5588aa902862b0a558c14915612abe5578ae502822afab56c359261d5aae19c817ead531d4419d877aaa0b07dca8253ffa14a56049ff5461805e0b2ca3081e4ad4f0dec1668ae2ad4b18343078514ad47185430b8514a72b00940f24ae3840e079255ec853072d2a765718abd01f22a72560c5fd034d2a7e012939495232a4456080f7153d5a8617a8136952303f407d8a90ad3713a4b4d84ecad3f0d940d6569d84fe03a2b4dc5cf0a295a6621884e4ad2f14c41f99368ad2b07a415a81e0a6ff06dc9bf8802849f0d9c3ca424b849e092c1bd5693961257f4673569187b22c3ab47c7810e015a36403882725c95a2e15092e4a84350841cb5689a0a240d445181b7072e18f43635687904a5a1642890792d070e64b0784cead031624216567f900a2094972d2e5036d1eae15084cd0f5621fc8289035037219e41cc52e583d24b9414a567d84160152b3dc3010e6159e645988072cf158d6b1a9332acf307bc90c9379213d59dea208436aceb0f641cb56738a4247aab38c597086d59be01883f30a720f42b36c805036d59ae22e93232b8217e424c8615096e5102b34c5cf0bae10dab33c43f084d59960f892b0acc7598444488d2acc30194001565f858641ba958c2c7039e4ac48b9565dacba5834682565d89ee31eab2dc2a1258d5966b1d8c78a73f4e7c0dc565781de31b2b2ac85d20f2594e1db934788f24d1ab28d31d072d593e1168253039941ee009907aac9b07bc90c81cd26f308cc9bc564b87ae4792a00c5a7279a500485247ef86fe557c3f78834ac93414440f904ca5df4bbc1cb5625ac4a0a52b23c02707ee0f4220dc3990836133a9c9c2a127254e3614a81ef271a207ab22c54f0a2700c41e845118a26184c2885643863e1d7ab20c1f12c7f0a840db563d87ae4d648b08396ac77198463f55878732214c4278807116a561c0dc46c986fe4154459955f116a201c364867903710a4e18382b5052558e6adf88b2ac6f01943d4467188321074ad2466d8ce219b40dc92c9116a200a80ac37f0cc210fc80a563584a64d62b18c2a12c6133d6b1a86630cbe33d2b1accfd0cc2345ab19c5870cc620d2b18c1f107ae4ea2b17c8b3058258b684c962ba09258a6aa681d0ac4f4144823956cac4b0ad43825623848a510ab10c30f0b1641bab0fc45d231209240ab561d88b61862b0dc2a12c330c3c2c59328ac2f513485256158b4e4f34ae0845b24f5584e21a90a508761614a135611906a557cb07c585087610dab06c4f71905582e291960789ee581ab04c5232c0f1334440887f203a40d41cc93b7076d436e03190daa3d70e148f5523f86fe48fa8e0c065238157ce03191d280f7001403d47eb8cc21faa942c6292509572e2eb95f284e309c4ae5514383fe450aabac3872ae952b61c394aca9570e1ca55543f87ce50fab02c37f207944261bf9108abcb12c4af255e38d62578aadfc3810005557622a955ca807004ca0153e985d24fa2a16c25f28594fd6ac993f4a87750ec987542984b250a29ccc013273145d61c0917484f312bc13c55bd8c4e56faacbc6272b791d962e68764844300acacb421f84420de410f556387fa) (ReplayFast.packedGroup 6 0x8e4140822cb11313dcbc758879a5a03bc6ca588586fe5692c41c8f508361872571c2cb15c56206ac88c98b0ff0c3c24d537d86fe111411a937cb0fb36d40778d36b0f70c1c14c429383d208cc149508586fe4212c3cc2c123c161de19a82acb0eb09048b9935ea2bb4ccc8ae9188b0e70b04a9c587187ba48fac37c0f11a9d11ae0f88c5288c7118c235585781ae5c5c04883f130ad61b621d8156b0d710fc330911ab0d3114409b58678c32495428284e4b0cb198478e56df80ca5b7ac31c2a92b0651aac30d6c72a620aa2158c00b03ca078c15a82b0b0bf150c1e9585d891e121c30c585b8a92123c1e9511b90a221c488d8394b0b316b4ae047e98fd20a6220dc85120f2106ac2bc17d0c3157e6afc8052909b21341cc585586fe58bac29c5ad086d5a9e12c96a6aeeb07c4bba5851a6f206d2b21d4b90b5a590abc7d6852f1d613e02e8c4ab09b01745e0584b8466094c9aa56a784be5a9ac24c80f039d611e1bf844500b6420ac22c00b2949610e27b929980c20dfcac8929921056106b6c85a30b2e5b82c1fd1fb086d60f6a528c80b077145c602583986fe420a825c589209560de0a980fd053146ce3f381528563094c15848f5a366145c1e883d307aa11e447a52418b124d6a435d1c110d60f549205173845a4576183915ca21b1494162910d22e55b6685296d9086d60d629b983387ea0f42860c187218160c638685252339430686084ceb05f0ad414d9380af2b529cbca943ab05b22244299290b057214483c9291a5220e5ac14c52523d5609e852981708696096a528cb890fb21f4240582386fe5e22c10c14709a1553e3d4879d104a553c15855b7ab6e03fab15c2c12c55607e3748395046618f40da581d83e20b04bae8809101a414482381b5231e0a62c0dc70530330d8ca2b581788625044a269470b02b0fccc09c53707a1604611a91aeb01f31f4a52d50309165292c06d50309165044b0b9470afe356540b4504180ca16243309040ad030194b405163a2c65fc2abcc06508fa5d9cabc580b827a5d8ac04c2f70e61601e1ad81a8a4ff07c493f503988fa40e446257fd8a465ff2c02c42109a1600e16098018f525ec2bffc31b04615ff61c0861d10ba41e4b8484d1084240babfdcd2901de35cabd3d7a71a515fe609e80f2afef107c26851d380c6148c8e957f5a0c65d72bf9d20d05315fc629188d2afdf35cc0788d40afdb0a84ba357eb827a5d4abf4c38108fa0162855cac1215654543af57e78206052414c5787af0e352a602c4f723d51f3e6028b450f9e32aabf2cda301de34babf1cd2701de357abf0c3d72de95f7e6d980ef1a695f766d980f11a9938b671680f101de378241bc83706215f26bee97c901de3492beec13d01e25f22b5ac38100065ad2811c38120465bd26a3cd4701da34ba9c5c4f727155f6e1c0959108fa21cc87a50f9870243e2becc7c510094e9e9d39044afaf197c6d757d589ee4052be9c3810cc210fc87c57d185825542be7c8272f055f3602e8bd2aaa342644139550adf75bec0625793830e5e4abe5c061180138b671680ed1d195f0e09197c2af9334c40768d48af8f2f740778bceaf2f5e5cbbb57c58c0e06a2946c47925195f0e1ea8054af8303c46a857bf888a08d403b556d8f5255b2bdec4f729e142162229084af77017400157b9af565822953c381254d5ede02880552beb0a24afa56c58b160c3c80dc65f20365b12bdad76b2f670b04bd8c80f104a5542bd7c44500ba48fab00d60107655eb627b8dc88d570a1c35557ab89ee2f92b07d60f11095ea68418003253310ec4449299086d414e8298296af4f03b46a057a5979e03b45e857a3888a49c2bd0c05d0f515e7eac08476a0bb4e4c82e975caf3b1f2405647e982a61fa4412579b904a0a5abccc5a721495e5e1eb885d10a25e02bcac25308f20162bc9c527020558b6b1688b2af230c1c824578f854255b2ac3c2a12b0d589e150962691e316b4852486790ce23c2bc6c2c12719416682c81b6af170f64594578980c240babc3c0f11fc55b0e3b096c2af0b0f5c91f573788765cda9dcc52727714ed621d93b522d555b640288252ad95e0e1eb885f10a65e068b593b724e15dfe28084e4a21f197c887577d8e16190299cc38126715dee0f881b6aef3197c7bd577783e220144079775836a4de49ac5773aece5d32bb8c1d12edf094c8be575d83e25d72bb6c1e705e6078abb5c52310ba41e49a39708a41b4834410576981ae013abb3c3812b215d9606b808eaec703d4079576189ee3702bafc1e925c55d7616081ceaeb7048c08057599a7203b46a85757859a079abaac0cb00a15d4e07a90bcaea35644ba6574f80065d3642f88892ca55d2e6a680ed1a69421e29190872de95d2669980ed1a9549ce69b88a781da353a335c3951096229c3359272a87b09848c08221287a44caba3c807104e55b2336c4f7054219b298ed31d28c95d1613095dcae8737c40768e50ae83078c0f382f304495cfe77a865f1df95cf6130822cae0b001c0f792192e0a00fa3d5c4f70f55508627b9420a6fb187480c88a910a222c4828937d07295b06b60867eae7722048379739a18a5bc60a28102826f001c21b8435026e12dc07493c706ee0564b784293845e0a4c0f2573788f24c7ab13d0552c4e22a2843d08709a15cc6334863e826f001cb9880930122)))) (q (q (ReplayFast.packedGroup 6 0x374c2c59732b19b002cc6647ab914e1eac318862924e660766bc960fb03a36fa3d5d8dd114e003c1bf87ab0cda49cc0c7865f26b7374c472c6250d5e373a0c7c5250586419c459861d20aa4e0481787d7213241e4472829f2442483c26886eb0bd6028c39f818e8f576374453935b2c1e14943d58dceac1f4d6cbd392ef2eb14d6e00786250d5e63749398525058a0dfc6e9865f24d2187482a907911ca134439f86eaa2bf0dfcb07923e8563061c847879d0f324d6c15887e720a20ad40f4930f036e094c148805922be054ac6ed8dd1ba1637e1f987250ca96376007862d0c4a1ab4453866d1b9d4bbe27b92ee917b22f40e852ef914e002c15087ab3132145c42992eeb13f162c18791b380c2061c8d9908eb133209c403800b25c9606ec0d86feb127122c64056c385365b0a453c8a71ac9622ea468c4eaec75234612533da91a2f9a47ac37f115240d482a907500165e24640848b2a06429421d858531ba0e52453c8a7027a4cf4263976331be229c47a86310cce0dfc6bc82c3311619846d48d37071e0dfcc4f8c8130030184c00588b800e624ac1fc4cd20f25ec2575d221241e028c00148a7914e3592573c43b307d229e99e88f50c6218b4c6f98990826199c314988b000e0dfc6bc88a705860b7cc49865f24e65ecc29287d520f21334268810309e613c42c285eb214a163c1e183bb112e2bac57384ab0f7d637ec6f88f4b1c3354c0768d3ab1bf18b46e8589986fe001c6bc98991b51637626883d52541473638591ccb18f1f4c08148f591ea3592920d48d177923d692088f5318d636e27b910c95eb523457a58c79af2002c00394e500165294003932531b6002ca528007264a2ca463e943b294e52341298479318e2f7ac6dcc81165a52345f1844500b661c2ba9c6150c2212e42d98432a3a3474436d524191ea4cf46b29753248249cac6ccb1901da2c6a433c8670e2962d6ac494e30c1e125ac41c29b2c315d4e6d48d79000e002c992843f2ea65394c4184f72852001c5968dbf1b9e61c48ee806300be32045f18261048262e4c5d587b856a61eac07c05f17f15ebe29296b925a521ae21f8661001621acc07490b8d5a628a47ad33d1aca23d4c5a97ae8f6b1e1c0c887b512155ebebd79272b1af635c076948d180d635ea468bf0af5f002ca52800f00160dfc6408061291a2f8c84297af000613dc1ea88891b9e0f4487285172a5a374ac5ad33d1aca23d4263800b294a03d40e498b50cbe03cc6e985ad063e1ecc8be84370472099c1b297f0b15701740308bc6b1471c6436c554f8916585ca81535b8016553a47ad33d0016628c9208d470cc210fc9ad80ed11ea635c6aa48f581da10fc330800f06fe187447a84f721ca354247ac00b11e94d6ec519241267a35946a3843f0cc207241bf98d909ee34e4c17800b000e4d6c2c398aab1b3628c920933d1a8e620e21f866100160dfcc415241a67a002c9208da8b1af161c9ad58a3b1463592c6ac00f225d615e005985b000e60d4c2b58d384661a02c68c241038d633e84c9628b19b5b6c1e952418cc24902c65c7190dfd23d620d88f4a48310fc920580f887e5a0299ed33d1b695b5e10a83f7301e5b5ac64c58d0859044608881e4b18f016c0669605318b429c05758c38db26306af886d6b17f1b6436b876d0a1962f61f786a6b1770decab98319045162e61898245045160be00790e4b01f4f5c32d533db05e4cf4b6fc6291b7d4cf60778d3701e2353c00796df26ba002c003837f301e4cf4a728d791ba6197c405533d80164cf40309824b01f5b7cc17800b267a0184c07533d86fe000c429933ca64b51e499281ff26ae07940e2827b06be62dea98837aadbf03c4c17800b000e5b7c69f978729ca5fbc07897c91a7e628ec5198b5800e0dfc40556dfb14603bcc5a8d2f00165b7ac5ad8a300165b7cc5a98a30016001c1bf8d5d29ca202c6b858b5b14660bc00596df1b4962ce35a917ea7474e8c0e754e5a19208040e294e5038562b6a9892ceb153523460d58818582443ac0cc7050dfe60641e9582f9b6a60bc32f800f01e2353cc518dd331024d72c51c6611b5160bec178db49017202cc51582fb05e3594c5680f11a9e18c41bf800f26ba03bc69b8dd3061e49a48bf86b51ba160bec5498ad0c620dfc45490350016001c6d492a9305e07fc59658ad81de001c1bf98acb1631d5cc57c35d0f2d62b645990991a6e628c6bc58ab916642646bf98a31a7962a61bf97e31aba10fcb178d570c6203c469f8065001e1f2c23c989528e1629e2ee8476b14b0984a1d58a385824e0495a81ceb1430b0cbd8589f8016122ca8190a5291a174423b84b9097a0f340879544b13b1b6c36a82fd27dd626e03293a0b1331984c49c8b321324ecac40c6310c3e03bc333838f3102197cc498df131323902c49c6310c3e199c1c798931e763ae4c4cd3cd0b4e52348529581078611dcb3484e4b1270dfcbd987a910a201740309893178e523465c588181de0dfc45488b3206a624cc4088b321325644b158cc8b12f197c756589589c218928d3c661087e01948d3582f838a60bc0f258938016122ca8190a50876137c1ca83d5079962461879066a6570c3c995588f8ec2623a9d9d06705860c1c9c082310536094c9d981c4a67b002c8bf84e109c60f4421b83d52679623e14d86dab11b0b04818588b8d4a) (q (ReplayFast.packedGroup 6 0x1dacc58957eb10b0fd41e658838ed61b6ac36c4f7201561a6c7c8dc6b0b71d3c349584588823082c1dc30f2a1e41ae8359056b06f63e46de51a78c3a41e48d358158a5e223c3df56d7b1f235dab15d07926595086c7c82b11b8d469e469858900ca508255ec6ad234d04de55e80f5026e5fe447a560580ca018467855a78ba61a2a9f8c4f7310948ce7e6866320093c8e2c492332d01093675a8f231836620c1264c0d86fe5814847888517ff1f94823983695c32ffc3318c0c8f3747146e9415780b6301a09bc62d157a03d4158800b01e604dcc0a815715c2002c31698150f354cde150989895c361146e3479b8c5a003c31286ad0d660ac41bf800b15c213dcc1680031b8e1e6c8e2c6631b511e6e3cd8dae95c3375c3318daa82af002c3168137302a003c31286ad071e144455e80f501e6055c570984505625eb4b084ae1a66e18b400786250d5a03d415895a7238a63f4c2b985b164a4fc46d596472dae0b0427b86f7055e35741508ae0a38b18b400786250d5a4cdcad380f52c5647145928dab3076591a8e2c62d001e189435691c4ac570ac46d397ad0fdd569e316962a82af002c3168137302a2af407a80f3001e1894356803502ae4e84ad398458c5a002cc7483cf07a6429421a85492291569ec2282b12f5a31fcad3805b091261a45f04157957a03d40798137266e18b400786250d5a0ac4005962b02ae63f4c2b985b1b5613dcc16882723125234183904d1ab9616e2c3806319065314124986d2311615eb6a8c793033016c5ed56d580be018c5db4157957a0ac41bf81571b4e63e4c528d5d303235c20abc62d001e18943568abd01ea03cc09b93372c56002cc2d981500be0ac46e38be30492055c8c4562b86fe002c46c80031b5613dcc165337801618b4c0a800f0c4a1ab435982b106fe37346eb84f72b4e63a46d7982d00061e6e316800b00be018c5f48c8704924624c2d815788c6055a09bcabd01ea03cc31682b1001604dc3cd93370cc636a45968dc7294e60d4c7453378c5a003c31286b31ba51e6e55e81370c5a003c31286b30d5a1e6c07a80f30562002c9d09337308a584427b97ad2cba638c597805b306a529cbd584892dc14cde31682b106fe002c6e3962b0c3a214499b858700c663bc641562b8c5a0dfc005861d10a2471499bcdab09ee4cdc8f551c586fe18742c3805f083663bcbd59857165d23662c3800b000647123cdc37f1b8a375cc7d905d054222ccc4c8d7e826f18b400786250d5a1acc158837f006a04dc46c86631b526114c788dbf1b9e13dc3cd48d985620dfc6e68dc51bae0f7427b83970f36213c83a84cf0b0a10946d798452b82321c02d8be8826f00d4316800f0c4a1ab455e86b305625b5446c9845274204dc6de8c7d00b658ac5ef4137806a0dfc1ee861d2c22214427b965d072a016c21d813717c963c66e38c8100b62f8cb15c45d026d236646c962b1b4a63c46e0562b86fe22cc30e909910a258acafe84f71b5635ec03198a5190563f6c7e8da691b30dfc00188d911123694bb0949891b30dfc3cd84f71b56161c46c56d586fe37146eb84f72da94fc6316800b164a35c41fb96470416196c0f2871927e1471644288732389615e005862d30b660d42319856b1fb018c63f58fb86fe002c0038b331ad64c944058d7eaefb0a6cbbe86d8b0330b040f7915691b30dfc00588852c0a145c43788d8a52313dc948507f8c5a606255ed87d20fe18b400786250d661ab493998f72c8a2af4c75d61b1b9d2af61ea98ff308a2af2b0dc4f72c355f8eba38888a843145cae283d2a0ff0ac483f8db331f25f8a83fc62d31ee59141ea93d308f20ac400786250d661ab4c75984524e641fc55e942132012af61bf8dd7190e13dcac88abca0ff5eb46e6907f2a1d63ae15898fb31fa63acc7c8d5cb1d763acc80d8f91acd63fe6d798eb1bad63f615898fb31f25d0ac7dd7ad2e9663f4a87888310de63eac7ecfd331d6401ac7dcdcd27f6369ac7cc007292b090ca4a58f7aff249cac7acd472eb263ce33198f18b0e63be27b8834b1db176c28654218b165082c75c4f720fe4e2ac74c4830912638c30c58e78c3250ec22c825904be10dc1bd85d3048e1a4ac72c243038d638e22c8599086d63766bf86631ae1631e42895fcb12339043318e26b0df18b4c10c00f217560762bc850cb0171e5c3ab56c1ad8206d2bb4d099100e5dd2b99c6010f29514e1618ff0a6c70c7c2d6945312094a868c781b89e4f0b041628f26a34f1c64c5186d70bb21432572cae50551229e00580072ed121ae95084d08cd713dcb0842b1914e21ac15886310c526072158c00f06fe189433593630d6e1ad41588d791ba6374432f98908563002c453866b001e18949b184e1234e21ac1bf98a519020ac46d453638cd6602c43542b180c20ac2335c66b11e946468c89180a5df36ec0788d5491eb61bc6da486b8cd661f23d5d821244119b60308187318e423a335c8a731ba19b4314837f0f56412c4358da90586002c47a8dbf300207c46409503091610ec852866b0b0a0f541e6851720de134418388810462404c9b1486b8cda18c46bc466d8f5604f4c6e84c7114e003c1bf886b25de0b0c336910f0c4a5cccc7186af319a122cc008c86b1c7002ca52980119055cce6d586af1b5d4bbe3d598dd001e0dfc31297330d5e373c9778d78ae67) (ReplayFast.packedGroup 6 0x1342b9cd73911015d0e36d86d505361c2c14a9111a2221ba27d1cf130c563e8ab5ccf111f62149416297af0cda0c1c8998cea9daf3b5ca468c40a7474ecc26688811112404c41393a3258d20be4178310829f053c6e9560f8e16196a91dc2c124754e8e14d82912745582e8978e3ea7671484b5c905695d715bc382466b85a609940f3449b89763bca0a7d90f029e002c003837f15d6126cb0597432e96197cb0798e10a421874455866b10ba404c8e593b331b25e9c0ff947928524774b17d42d06f5583e575814f2c165d2c32f849b2e86643c007837f0c3a2144335912f2e925e8cc6b466b829e5d6433598f4ac172bacc87837f2c16444e32f8dc695d7126cc7c8d648e7b1f5c84c8aea8937053c9399113321e148c1bf849b2c163744162873cac17148cbfe861d10ba41e4b8484d108f216148528da88937643c00794630936373a9a1c3d52de91cf639d88811112237c41386eb0e7a0a62889cd79001e0dfc8899343225e583a9a1c2c12c5e3744aa888890e75444ec8798550cc6582c6d450bd8cb63bce14586a69acf35140768d2c8e77149426887410e76444c14c48fb8a421332415cef3323232fa3fcc521058660fa151c2a32b81053e0a78dd28fdb214c444968289375ef415097e2866304f4413959119de6454899862f060e4b4c7da42a38bf26424b36414f829e197c1989924829f359c0a7990f06fe0a8a198c00f029e586c6e79463321e162c0058dd10a421344b10887f11120ad48289767190209840ef934304590a8e2c5830f093620d482a861d209213bcc479339056a187c35691811909053e6bc90bd324e42f4c8798eb2fd61aec0a74191b06e35820a7c30f0b160dfc817883520aa4124bc4805d09e61f9c823907511f60adc15d82972a5a1d243f6851d0662053c15181910ff220aa85ed90f0b160c3c83e98eb217a198cb88c00f1b523744b82912f10ba21446df83d72f015c160078dd1225e640a85ed90f0b160c3c83e98eb027a0dfc817883520aa187445588b32f12626c02e84ef208e23ec3dd88512026201cc4782970e921ab414d87611b5a321436e97751b861c9485e8be72e225c145985763aec63af2c95c6ad22fd5eee1bf97bab25359b48c495c10ba65762c75d8eb1ace649e32f9925b0d235926b3d8eb0b1663bc1bf8d670c3a5084c91d48d17c95b5eb6b8eb8ae23002c06b971108a212340d080c2acdb0924b36570587b2519421d9704a9cb18aca72592189de623ac8fc6ad0e321b52c8ed48d1885623e82388fb311e0a5ac8dc1e903bd623ec478748b23318acc8a54638d5a518ac8ac26128b26452c8bd181044252ec18e554b858a552ac8ad13323020d5c19059138c56082c11059118b163e3ac87c1371b356436a468be0b2173a14ad28f8c826f131c09b59098ba616cac83d7a9319a01845e55643ac8645f2c82c76b0d15640e402880f2eea36fac80d01320a25dd2c7ec38f17a64724c6658fb839e203c3d5c7ab0f5163de3318eacb1cf198c6e9441988320e62c66c05d2f530dfcbd4587f848e0c4c117583d851203a29c4c6ad0e3241fa94fc589111221cc94f9388b03f08b412d940eb00308cc8b9d173045d5fe619d868caf431dac93452ff83d24bfab36c45d0d2558a612491892b8211743a88692a8430dfcbd052cba59603d4bfc813711e94d6e0f8909aa59704dcc3e418fac52415a09bc1372842063c31498fd2136478e0f88dbea137478c82b8307045e08c41198253036a426c96551e39042207c809905130a24b2a44fd6852cd91eae29287aa91330da43cb418fa84204dc1bf98fd23c614940c7879b2f661eae3ea90790f55063ec7e81372842478c29282c306fe063cbd9907909a2226439d87410dd6444482b4899b1fa508409b91e306fe063cbd987a90a4a41e426884250562133427987d5244217ac2c7889f1131478e161837f001649cc8f19801307a36a28f1c37f001e002c8d391e326b560760309755861e61ca8d3c663234d587ea118692aa73149427b96b924514cde46f9051206a607a937d559046104de09b8d78a4d31b6c36b96693039478e00584f705422366ba3982c826f04dc937479b8a4a0b1484788850fa6411c081814925a504de1bf82b1026e18c407a98a523c663f416285251902371c399800f0c4a1ae4079943b0f36609cc74933729fa2364934805b17c64d9e124845d0d1d49a6001888511d21cec37548d9a4d240bc183805b23122f8a3cdc7331b521e6c46c5337b04e122424186312a71478e15881370c62508499b987f32023734c528c8701ea0dfc079943b04a64d9cc13847923c6016cb0f8be8a3c71494162837f0016001c3ce91e322be63343e4812307aa2cccbaa80aea6cf36bc3cd9366b19b1494162837f0f3a478c8af87c9007202bac3fcdd5305e3762c19c2c50a4a5882a9cd8fb0e4a0fcc32d526fb20204dc318800f06fe0ac4939813d31fa63dc6e386250d7262940058c811ba6162cc3f8da9319a120c2449539056a07940f498fb1b7e49bc596820731ce14e4c19526f80c20dfcac883dd110a22ec9375539861e01841bf9538b20318c4a10933731ff003c47258fd826e3742c7dd43b04be0964318800b0412639c1bd87252a1a5b1cc78c7730db95086a108d64b1630b1429291b691b3018c46c587f8b12198cc3f5337801613dc99b982cb133))) (q (ReplayFast.packedGroup 6 0x27dc3a3879b00ba3b5a3a3c2c50a4a04dc1bf879b0f5619b402e880f19d631040e7956103de2e1235cc747066218a41c484c70d7218923a3c3310c6a1d1c27b8c0d27e23e8c78a830f2f5d4fc67d6983b1b4130361988c0d2323131c35c917e981b0cc43a393f11b251d1e7d898331f650cc660683310d66464438c80650c4e0dfc3a3562587121892606c3312e8e3032a87c06506fe543a606d19111fb0dfcb8095a48663464419888fd0c4e00cc1c4837f234e4fc4a318dd691fb46442c4806506fe4fc460686ad2b4a13bcc5188fd053661e46bf4c0d981a375a3a3d5a509de628c14d952f0e8e598aa87c1ef10d930362c4806518190cc6313919100ca1624a8793f12eaa1c64356837f066213bcc51829b2cc61ea43a3c517104a5892198c747099e0cc444457559f6630361878c0caa1f01941bf93f12a1e1ab42c480652b4a13bcc51829b30f23c5447ec30f0cc623f2a87cfb32eaa3c428c8d1912e8e543abd0c03309ee0a84b46982caed701846405747871244b2b47c009001a5392b0fc22104c219aca18550fa322543c7c446c9a35a1b249c95619852a46ac412823310a2587aa87c38b22591d1e38c86ad061e162c313950f2c32220c444829b2146209caa182990ec20ad4b478746a1830c3ca8790c11112209c14c82c11966586c665571186fe0174c3956f389ee36aa8c8c62723223f647d7917f294a1ab468e98432019464631397112de63e241c4919109ee518c7ea5191861e543c8608889232233dab79d7472de600cc18786272a1e4304444882705320ad40f2820122fe5294c1286ad2c363462ba3c6272ed613dcba3576b861e543c860888919d246464139190ae2336a4187858b0c4e5c4427b974722fe52943568d191e6e0184ba8c18705821fa2ba3c62732563eaab88c30f2a1e2224413829905823c3c86094a519914306187858b00c2430247ec6ad3146647c14d8761052e23f43a457058716445ab79c30f0b16189c09e837f22fe645435691b32c195b5e02e8bc891f3122c47c563786fe5d1cac882a11a41529601694a4a8e75884b0c82b5053651caaa1c6ad2a8558063b58692a76b003c89642eb90ba4ed209bc2eb026e49caaa8c4052789229e09688a6a7871dac1248692a7471daca07533d8486479e3b5868c83231abcbd0414f9dba32d4c898b52826f04dc8f3990f0322148409b8da911a6626c440887f203a40d40a78dbf07ae49c420a93c2829f643c0c88521026e4e8c6d488d311024074462904b029e18d4aa88dcf105e4cf46b15551801e63d487253a383220b0cc878521026e554444488d31b5106460c8813723cf36a4825986883230644bf1814e832306446b2813706fe36a4b1b97048323636409b814f001e479c0c8976b105e36b4a7c8d70a3cf643c8f38d6524df20bc6e751e79b5635746d284f72c61474642d885f208e2b9e84c92b291cf14849d14191801e35a4a7c8d56826f643c0c88521026e36fc1eb96f2826f003c0a7813721ca643cc818190826f643c0c88521026e35944738dbf07ae2b9c27b91e695cf0f5c1da885f2f76648a473c1371aca002c0038ae729ca239cc87819109ee5a0ca46908517a92b9ec8781912d0614840a7837f31d635ea473d90f03225a0c4738d77026e358c290814f001e002c00391d121ca47743158dbd0e2e2cac8e5885510b640d483a8ae724e147468e888e7829e58a4c8781912d061b7c09b800f2c0243943b5926f2dae18ac18388e7048650a4a0748e7829e1dac4738bd2ac03053cb1481372e214cf6a22800b1aae31c46b08261226618ac18d93bc832304dcc87814f03225f346b29601267a5eec222885324e2635c6e15601801e44b46df83d72c025d42be6c00f1ac6372c8968dbd07ae6434b00c05d2c015d46a468be2a3a304dc6b18dc909ee6334c864191829e04dcc8796292e22199c00791d1225a06441eb98f92f9a58061bf9600ae2363e4c7e50fd8296134209bd90f029e04dc007837f2e221b7cc1f90e532125d443198c81029e0984899822d063636fc0a786af0a42002c1eb950709de5fac3a88437214a10ec23c927121fa0ec2bf5c6db2e86224cbf55919a0a20ad4c8d81b4aea31484ba85909801e053cc1f90e5321e5c44c81d68331eb18ac6bc58eb8c565d3c0308c83285f09848998221045a0c6c104942eb1b3635c0a75711b21e053cc1f97e308265c42c6bc00f30ab44b46e8583fb112373abf1cdd1001e5f8ac1bc2cb28bd5fae15a81deafc753e46bc576b801e35eca7c8dd4ad0714841619609aaa25d328e8c14f0ed658a4937830717ce239e0a786af2842633441284ef23a1225e444885309ee5a0a417c2a12fc64e2a38bd47903fe4d5c11c962e85d70dfcc878897211236a4c1f9837321e148cbf5814f0e665824b7c976b09ee13c441288e730aa0b1496986eb0dd20a541a882eb0e2e0c944175855801e370c6ea945d1af960fe1bf990f112e4224c1f8da8a113148cc2a8423084a4222c2ad025083e2212c1fd7b5321d60de007814f29f235e4007814f225a643c1608dbf2fc2554442f4897b21e148cbf5814f0e660dfcbfe91eb20aa187427984f120ea217426897092dea179c250858f8b1e225c3df57a784861ecabc0c21906095dd61bf920cae971f4cba4c1490205483629182c50f365cec0a58147241a4b4ab9dc5232e76) (q (ReplayFast.packedGroup 6 0x2ec20fcc14f029618ac8c8414f86120dfc0a291630296053c0fc86ad10560f64b7b84ef323e628c1a0866b057231e4b47989f29f22c5a15cc14b03f205141bf8309029e20ac1ec96f709de647c35698a3068219ac8b182b915ea32d215cc1f9029605141bf8309029e20ac1ec96f709de1ab4c51829b0a460eb41c7956d057223f25a7c06119ed2c5e8b18af519f919ae3158221005619ac10496ca90571c6435691630c56148c4158b93217600347a08b0b00c219b495382b509de1c040f2878b040a156a415d89f2c424d8458541f9829e0c241bf814522c6052c31581f90402088441584f72e3e4a9c0308b0a905718ac100822119f25a3cc4f94f91fb907e60a7830906fe05148b18635057a148c41584f72f7a5c7c953888916a60a840fc482b829e0c241bf814522c6052c5c783d910563f747a08af519f1053e184837f028a458c0a5862b0a4618d401a94e7041600949908c0d04420ad43369621029e33f4b538b170e32565c32d84bf288a4adca214b1786fe458c15e8523098e5b7467c94f1254e0a840fc888895eb0184811482b8b16421a184c38b029618ac0a28523225e0c24a738201225a088441584f72e3e4a64a398b1686130e2c0a5912f29f2052c31581450a4618d409e991506120ad4606882b09ee5c7cc449299160920ae4158061162634841d8c3d9076254b2415c37f110a457c2c583d917650c2609e837f0cda588441598891a41052e0a5837f028a0af49068d7c857b0dfc0a342b98e321ab431387d7100e209c0db8cbb03d20ad4acb865b0e0a12fc2b8840883f31f5c4038827036e06e465d829704de0ae415e830903f123f642f96f491b30c1c114414b91b21ab4313917f06fe05140a391631ae1051e29182c111fa5cec0a581472fe523f61608523211e2214ba5987291b3051446c8af506fe458c29188fd09ee5ef4b8f92a7110222249bc8b5c91fb0dfc47e4af591b205141bf939516ca13dcb8f98cd2f1e2bd45a74b6586fe05149ca88d90a462d941ec96ae8763220443f901d206a0ec49f8d3b707294e5629182c12e9a1f5c4138cbb00054de68628827058232eeb78829891b30dfc0a291630d72236465d801317b532ee0a286b911b20dfc8b1852311fa13dcbde92a7110221fc4448061218a404c81a88272fda0e5c1ea8cbb26f248ecc54537980423ad460782c12eb64e6265dccc3247632d247ed1631fa923661bf91630a46017484792a7110a1f4c27b8f1f05825d24b8846b9828a04dc1c586b9204e0514291977319011ae629180132f720cc6bdd974c828b0cc429282c52c420dfc33686b911fa0e2431598a5028a439468e41458d7223f4c5283310c560dfc29282c50cda00cc1c4813700221e6c02e88d909ee5ebcc1681450fae040a46cc4c71792006465d965d2bce2362842c62b2a4a591c1fb820b0bfe196c2b9855486630cc435c862b11fa00cc1c4837f314a42148729379272a627c6ec539599f6469c691537980660dfcbca8c84a10b0cc435c88fd314a00cc315837f210a4de4ac8986d30594de61bf8cfb2e32347a842c8fd0d7200cc315833106fe5e5431594a51a3e13dcbd0943b320e32f4a68935e9e7b0e2ca2e4c0d8c56082c9ca48fd8d720cc409e837f11fa1494162866d2c423cf460696631f1e338c7a0c62b285d3036315838b21ca303279ec37f0a4a0b143cd8cc709ee5ebcb9c84cc998f07241bf97012d713036c8a8cee8d731ae41988c0d0c520e241bf90e5198e149416296210f563cea663c3890c5243941bf8cc71e82162c18791b3199a00b4a5291a71e41331e1c4862921ca04dc6638f3d210a48861c4837f30e65c440328061189e3b9467d8019207d3cf61bf8f3d03de48847ef806510d948861bf830f30e601946d64f3d8c523cf45da8fdf2c8e145cb314f3d858218a4187962130e6145c03296471721331e16083890c5243941bf94a51882145cb238cc71e7a3e8c842c30f1bb13e8e1bf98732e22018465e948d17953cf676b8299060e0c3c1178d23046601848154ed783de208440f901320a2072c9bc9218998f2ed4c0e8b14988358843368d22981b0dfc47e87ab1e1d2b1660681d091fb0cc47d6474789ee5a1c9c946b98d721d1c27b833106fe2b1429282c52a725ebc26689090cda0c1c4408889218a23f46208eb92f765694c544c418c5252941178cb3048649042228cc6958b13dc5628c410c520dfcad28ee531160dfcad290852f763f44b01982c988318a494c94a5197a5234c834ac58c5213dc1bf978f158a56947904ac5854213dc1bf939330f256944138061305a00b467d46b98e8e13dc198813d06fe1ae4c8585252f5e133444090c51e1e23f676b92208d731ae4198874711fa131c07a855709ee0b7c09e837f1882149416297af12120c1c21d84370b464c545628ed7828a1e6a620c3311db26334c8e48fd89ee23f4a9c978f1f191d1e198874718820dfc76b8dd50a4a1e6cb31805d1dc652346264ed78c520dfca528dd50a4a0b143368cbb291a5b5c3cd4c418c520e2409b837f18823b5c29282c52cc63cf478f81ef31f53cf629282c50cda1e6cb31805d189a33e4ab08b8e9daf18a41bf8f3d1fb6598ca8785172c8e2ec2620c37f294a375429282c50cda332c3d5c7ab101e20949078c0daa9a4b4a3a3c33101ea0b7c263837f0aae3ec47888525058a) (ReplayFast.packedGroup 6 0x8b4117835904ce09fc14085b91509019e09487dd0fb20a7c0d888f3105a01e40c58066a4cf4d8c478524b8d6e619a910c3852d891c5e0128716a41b12ccba9503980c640e28d3c3810f514646315933ea2c70e0cb304885870a22128afc381076501ee003807aa28700c494250c187164d7281fc38b21753ffe01293249fbb18a4c6f4fa3804a59f279fc6b72c293cb61bc91429e3f55d48a24ae380462b8a788c38d26b93b5e31698349ad300849cc4901802e240267ec6b12495332e314966e998f18a4b234cbb8c5a5912659c01301ae00840294c718cc2499a621c77d0db9310622e967697ff0e2c81f4bc182da0d94133490992121694b6c4bb583de3b5c14c8307046208bc1298233283a072a57ac3f322912426b6c85992dc119ae3f6950712121f5c41384a502020a5417487e086630e2c008414f80560044310824c828b0af40a7837f028a0f5cbf0885f2eea0cc484385892b2231e41518dac8663053c291814507ae421cbf0885b0fa6411cbf382c10b120af46b84145857a053c0a2837f22c6369215ec14f2df20af4198802b004a0dfc0a7920d0716051433580611a1e2c3c317971f22423432335c37f029e148cba7433195ea0e2c09b8011002a00641bf814f241a0af42918145066219ac030978b22bd0cc6151833118bd2bd615e837f029e4834291814515ea5dcc1c58d0f196e6224a318d0c95eb0a8c6e142bd829e5be40a78145057a35d23cdc389207d0c7612995c8849b4604110913305460d5c18e414f829e366c1268bb515ea36a415c806506fe1e6cc3695a4976b2bd41bf824d0c6200cc6d491a700ca1e6c8074af5849a2bd41c4863121752bd61268da9006618c447ec37f234e0e2489095a509ee375a15cc6af2bdd09361bf824d00ca0ae457a837f11fa0c3c1838065028a1eacb3095a50f3a21cc27b90132082370c6ec8dd51b965d74aac95c91ad10ae612682b90c5a0dfc47e830f071242ec79d42b986fe23f418380650462094cc46424d849a0dfc15c80610f362ed479042b99ae209341c48145026e0dfc3d58fc919f600b40088bc1060e08c41178253046662349aa805d057200646274bc185825fd4910424d849a3c745dac37f00c2600a126c62d071242ec1268b93861e3f62126cdaf0c5a09345b2c389099718b4890424d898e093466196dd2e224304a468bc0849b162c1bf802d049a2d94265882505320b046b84b659e3e62047e7424d8b162d9427b961b099660b4412829905825eec1264b659e3e0b04b88915d18992d768998cee962f1dac3ab48fd8b120194b31903d17fe423a1d8d26522c257f20a7c14f07622c5c318837f11f92c5e31894a5190119ae0a28d0a87630ec41bf866b00c21e6c6cf466b99d2053c3358b170c3e04dc1c7970504c244cc116830716ba149416297af2a9613bc2c29743086e560434485dd27592d761d88d9e962f0ec40a78145162e2d7409b970522660c1c5b297012f5d2d967d88ed909ee0064c668c4296bb053c1d89889198d2c5e6768ce731b633aa335c3b1029e03d4c8b8c768763053c335837f076218bc47ec0332f290ec61c5803307626034a31838b026e004447e805d18e200645db48fd898e5974bd443b1b01a5dacc06862f06fe1e648479051208e0ec41298c8100b211e4c1346b99ab60054591466b829e0a8c335837f029e1ae4c4f862f07164a64b8090e51b411ae6151838b098e5ea4a3196ac8cd7018467443b1846208b4183823305325a540da42a38c5e00ac13097572c3d053e0a782a30cd60ec435c8b1700c201749208cb28d730ec424590a50b0a2c5c02e88fd2ec50ec635c83b1162f0dfc57ac79b1af91ae624590a50b0a1ae46be88fd8a4a0b14aa5973909a11ae624590a50b0a540c21d814506fe1ae46be8525058a552c2688307110221fc99b822e8d731e6c796466b9e1e0a8e0a78145026e0dfc3d582a306fe1eac09b866b0d723e8c183822f3006018402e8cbd105709045e546b985820e2c01695030022600c8b9805d0116319a335c37f0f560b040a281370cd6600c8b9806104660c24687466b858219ac02e98028cd70e2c0169503002245cc045823318be0c260f8932685470dfc160980322e6018402e8ced18860c241208ed8829f0a8c335862d07160dfca52917f21761ab40a784f725323322151c66b05460b04316837f294a600c8b9806100ba32e41208bc68cd73c3c16082a306fe600c8b9805d1daa090461f43b180c23322151c2a30d660ec47878145026e0dfcc01806100ba33a4184c2c1071619ac14c8307045e08c41198253264e4d540f783088cd70b044108ed720265d74184cc3b2ac22dfa151c2a30d5a0c241d8c62d22fd0c26787837f0582600c02e8faf061e4124b85915d187d0a8e184862d028a04f4263837f311252940a783b10cd6600c0308bc91a420a8c32f8d1485470a8c991466b86fe19acb1b88b28cd70dfc99543b1ae22508418797771ffd0c260a298891e223ecc7d082c1061e5fd215ccee50f563ad20fcc3f70cb5053e79f989f1995052e25f92b6828b053c1bf814522c648346d6814f06fe0514906814b0c56148c09e81f91e7a645462082b5181a0ae40308d2307622c5215cc37f110a457c2c583d9176907e60a7837f028a48340a586b903f20ae40308f41162a5c7c68f42b98a464a9c8af84f707b2))))) (q (q (q (ReplayFast.packedGroup 6 0x4c4c86a86870cb2197431385790da20bf439658358c5a173c28685432b1243841e953f381ce45449f958338b121e8ac12c19322b6607608c97f585ea04eabf0c0ef002e0fb42a283cd07a2187cbf090d527224f2425884ff21c15fce330842cafd7089c0b45763aec60f3abecd7d923a95f9e1c39462afc711f487a50a18c524282bf0c3bb074d5f4631483eb079610c41d357cd8f52209496957c58a864b62bdec01720755ee635b84e4af5318941e48010af2b18a48fc578f919e5c22bc5c58708595ae600396b8aeeb150ca385773800e136c1d557638c5a1552881c01522055d6e28b9024aeaf197c30e57558a464092ba9c2332c015d3e2c691b2ae971494442559d830e567481e544b8cc6512aba4c52311092136277884ca46b133c8b584ef24695d1e1298a92a3bf477c956573b87aa0ea2b9cc6b30e095c6612181c2ae230b048b9570b80be1ea247bc05f0cc223dab7bc66124655bc63db8798adbf07bc0db56dd800a4352b6cc51711092b2e0e8882307692a4e1c09021039929e65658a7900722a4ab6bc51707aa5a5253dc1f714f55b2e24c90a4a16742cc410569587025a52b62c455074d5ae61d084eaad6f18ac8fc56b183de5c92b57c4f72d6d1e9e3d3904cad5b4ec414b56a787d64352b50c01d00215a5600196b0ad0f1c349a84a75807a00ec53a568588fa45aab3ec3d9247d59de00f833094ef00f453b503b8716409a38ac66320750b261648714a8ef00c4a3b566f8506088a964c8a32591598617f9136ac8f15ec09a56458bae143ab21c5ff0aa958dea5e872ea8270f6c320941307692a762ed96aa841b00741068a9d00ad587e2bd811aa7df1cbc9f7857909d1586e0f2827d03cd58563bc94df10361df2b04c5750af613a2aebc57b2d4140462b89010ab6f0a2407555a58ade176430c557586e20dbc154556d86c204740d34e7b86821dea2b4c1a9035600a408e43e38046045a06ac569007618f41f180d488e312c423784710bba1a3273cce7b1cf264447c14e7baada3e6c2c68e7aaadb16242c38e86aacb12ec237554d897a11baaa5c6b10db517862f0877eaa730b6416e862f03c54aae26192aaaa1f09041145415847208340e1531fa75e612254ec285038521e63188ffe867f0cfc0c1481b8a0a4a62196c2f5153901ae1c081f107ae4c7ca0a950f22d6594442a901d0b8a41440db832d22be01ac40d841d1155206e2538273089621e440d8236aa1f4c7c33b9414a1cf0bc48735507870a1ea2a73c76b2afe1d642fd85cf0b6147c646f9013203a148416191f1255951ce16b802f03c944563148624953b15d488a4a9195222a72a2ec3f90cb14d4e2e785fb0c313bbe0f79353036d39367268e6b9cd616242c58f5e9cd73d9c2c68f529c9b39dc73585871cd1392e7778e571c9a161c7254eef9dde16342c58edaa85f1254a1a8607261a4c3aa0ed5ad09314f5e31786310aad4f1e00e81c495db59a457653ad896a4c429ccc5d1086216d29cac5d10b694cfe99f85b6a6f31a1c95b53639ada35ce95e8d72a6c343742d9533f8b66174421a4081850a020412853378c261562995c0c12f8a0312992c02b03bd4c8626186a8a5570a3407352a78d62002c27480050fbd4a6635884eaa50b0a54410901d2bbd49a61af828106f5480e2be872a8167024425b80b3278d4506347868b068a4502854c6b10a0e13a25e0c61f086e13ac27685d715db15bc9ff4aa387b60eca542c5cf0ade241e2fb86188fbf1f7c86a48f380be110421648eb8e52160408e811906c20b6a471c5870cc61d0a435d58121c64292424c2f105ee1b5a41dc335055120c646990a92d0120b6a268453227a42923efc3ab289a13aa3eec5ff092d1f6690190d48f8b0f5cab247879092238a3a3c8eb07291cf61f792ab0ca91cee0b285fd02d51c4622b83a68cd709ec5e045b99b7e062e6e8912f1b9d019e03396f906fe062cc01451fac8623c20c5c51f1b36019c31a82c1026e45ccbd88243048241e42dc8bff031516e61c78005002a062c2459503214a42fc2c2886a8a3f0b04033917304660c246b24067af6a019a28dc4c12b250af627b968484ab56042ef847680cf019c6cd41cb987e016c67440799a26016c631406785825ec40339173048608fc15e8137098e0e3c1bf968509ee01e45ff94a5091606fc30f8629214a373c9348d4b0b5a537a03cc2c12c5a45cc120824330060e2c160807903961cf402d888918b6319439d862921ca31a20e5cd0b1a32344c31490e50cbe34720c5cc810253016c5f1407980f2016c094862918b504a6632912118cd019e16080670a465822033cd6505822ed43a382c106fe45ccc01823323564c9c14f829d03d6019c28f851b0a4a0b048b9838b1b3604a4a5286290c5a3fe2094c2c101ea072403c818b060e08c413d826706920d9c1af836d105a20ec3ef87b1120e04a4388878715464f5c576418b85820a6484988210146095486295b680f3346468d912f1a15019e0338d9b2dbe5292033c2c10cd613c4279917304664c9c0f591ab053e0dfcb1682bd0392104cbe8888910a613442c2843708760e5403383070e8208c4129827b03a2099c40783490faa0c4408088312bad019e160829930e62084412881f218a404c3e290510202040c03398510395019e16080f5039207b40f587e1095612b403391ab0466) (q (ReplayFast.packedGroup 6 0x4449b453498cc611f4c36529587aa4a5428940b9896e02e2979c6270e0945be290916f076e4d2436092f28faf1f5c47459e38c3e07660f281c503c607640e150398b0a40e2cf0c26529e52c0e5868b01028a2c0a942c2c52509677e31781fd059a0782ceec43f26d5103620680e933b712f4347528d881a1a3a8aad155251a456acecc2dd06de0ab2bb0d7611e8d675e03191a6b3ab17f4986579d80b60334bce879cb3a7061428b8120b3a3001c00299cf8c5a150cce6c4ed2b5b13a41e995890bf2173cad659cb8d6a150cb4d59c9a64a077c01781aca7d36364a7050e7866a439a3edc32f0fb64fa2ce3c5f909621862ce2c239297e0deac5ec6290cb662f432b59c384fa0de41b99430b38317fc3ec59bf802e331c90b912b2a4a15bc2eb85ff31461862cdec3eb0c52150c35a83d10796001400596a7242a13b2cddc7190d5a242c2ec86d6ad1f5a3c85a59b987124452575c57915d5632e31398ca8f4b1e9426659b78b12133c03283850f4966d62a58489079966ceac7839b0b4610da082c3870802005c90b810526e166c612e81deb35f11a441f59ad87061e929b3d33326ce505c991573b89de5ceacd5c0072892434a8bbd17522ee4b4acd4c6b509d613a42c885330c31669e3038438b34b05b40b3833929155a762d48bc12d3a0cc4cd2839b0782139acd2c44d08a6435427f86190a7a12241e5569d88a600141ce83d10a624ffaa32c44528c902e605c969cb2f3570499185f908ba006cb6295e5075615dc86e8618b1fb0bc411898fd045d6506331858d0f45076ecbc81cc83b307640ed9940b34718c49c159a18512038aa47c22f291e08b2ccfc2c324c9667683b993cad7b0f6cb5e91c6ada35b4401f584b8f66612c8be599ba8224da42589500b3334c340905997a27256dc0645995a75a1972cc9c055009e1304203599187ba5a1acc7c16732a205aacc6d23d32fd5a1e1619686909b13a42c2884c8227044c0b6598ba60616ac3d9831f0d3605aacbfc22f045a0c64189997e8e8f0f640f78746b31300c41e7570fae1e3fcacc3c53907ea144acc2c3dd03ee1d1a9f8c85d10a24fc48b554938b5a524a5bec3d716f9660e7f782a11dd5660676882a11f2d2df61ee8b7c82eb0ca40ba536b88fa4daacbfc25906f565f632f937cb2f7110c3d15979814200facbbc5a709d553be13f94ee959b0da456653bb85164eeacbac02301da0cc20bac13f02e91f362e487cc8f6b17d405487b4b2e70bfc10d41778b9a0ccc0bb59718c2e15cc9b48498b2df09fc073596d80620fac90d9209199617fc241958f0c32114c1d1596b8bf2125acb4c32106b208b2868d91321a234a2cb3d46d0ef165963589256b09f0194c27596380ca16343319042a48f140c92383a3077210dcb8a5247a48e139acb0d6a720e6555c002830123fa48228c5c3ab23160e8acafc5710c31657619d837ab2b70e341c585fb0b5d6566006800f0c0e17fc08c508380be420acabc30106f551ee19b8a4d86360dea4f2c9e513b61afc52649e58d861af44f2476986661da2328c28b0ca251ea326c64d218544961fe90d4881310242479124a8db0d14a3659558bfa06aaca9c3030b0204e2ca8c35b0359653e0838acd8c1206a255bd0f322692ad62eb8a998972186254ac4bd2b252a3e2c083030e5903ee07d8a8f153203f454a4a8f81ee03e456640fb956e2a3c07d8ab48bd317042f4873510811e1637791fc86a30d4439b85f30f09436625890d8b29b1ad429f84ecb2973aac6f182c71cbd65263038474b28f0cd41ac837ab28b161c3d15943803a00cc31881e327064f1c0e1994186be62b2869d3e12b1a434cb62593f89fe1862c9ec8f10b5a0c7c482593ba8520dec18c94d8b2734204542956eb26f10d4c9ad0d3086d64ce22b94a8919f0e0446792aca54f141c95355b7896e56dac98c19f032664be05f933b846251641904563978256042a2803109161224273966928390d5699d9054824f158c1aa80f9024d64b62be913aa1a30b14868592785423cdac92c54907a5648e79581f71d7164760c98116b23738a41508dec9c8737cc1508e429ac3355c0f98d60b22b07c458f591385820b0c69d59118c061542c87cd811b2a34b40a28d44ac730e0c455901d2c72105c8b5590d88d20eaac85c383205d64260f78a92aadb55b40d551c9a392357ac83c2a11b815eb66c497ad1b65640e1508dc8a24f0a846eb488d87ee32ea3f8d1270ec90db61b687f102e921d64468874b1fb0d7c96758fb8bf24492870c63128e2562487052158bf2173c27f985d0c32434c90a58f58c3e13a2c75c119024215ecbfa58df8052064c08c582580526092b72c0312dc94c5e314803121be4e442a29143199617e498b95890b2a1862c6dc2c1213b074484e8102b1b318241b482a30f2d477ec7c8330a0c30b0c83042078a42001c4108825203a41e48ef42038406081c1bd58cd963a62a61508b2eb14712c41fc83a6a62f13a498b84ecb1031ac428387deb0db161c82147df8fbe13a2c34c00b0189619e0e6882390460edac28c0090c4961262268434b08700b41e68a85214960fe22a800500164f8438383a6b07711541d183eb07d20f9caae958d0c32174caebc68b0d260a1ca3d544989164f827d1c6630b0e5122082cc0d1f460414aeb522da45a1d7aac9c0852b251a1e00e81c3278e) (ReplayFast.packedGroup 6 0x1aa20aac33d047a0dec18d875904620d9c96740838d5e1dac36a96010d1a12ec6f7838b071a020c0bb860906d205543ae91b10c321c6c8a74155810658046f7838b071a05dc1b486090ed61a340aa86af0daa12ec1c486ef001a003c1c3800931060bf419a837b0d3e0a2c146949b1132014c3789a1082ef1dac3578759162e17442fe81610b610556041876b0d5e05543ac93fd162d05560418def001a1dac34686af0daa620c17e951f159a54540aa831705024a720aac083159a04f4357876b0daa580434684bb1bde0e241c686ef070e0e2c35d87330eba46c40aa846f00d20a9c52c817712bd0a9ec41808306d21abc3b586d505fa5454b00868d097637bc1c58387236211bc0048acd0eba0554921837b054e1884006864d011e02d40f386090c321c6c1c48e390e8d193617e876b0d5e1e343ae87590bf61bc444c40838d5e1dac36a96010d1a12ec6f78389071a1bbc006800f0c42620c17e864d01061e343ae87590bf60d8cadc478d866a0d5c93493bb2a71193625d876b0d5e0484326875934ca439a326c2fd06c61bc43268b6f0f2d1bbe2b98753162e1bbc8a647538ba2241a041d8830d5e1dac36a82fd2c021a346f780830f6a1e32041c389071612ec3b586af15ca020c3ac87530bf212423a9c00d0192030c13f9946810712ec1c583870ba211bc1c6800d001e547c2fd8753018616c4041816495cb003458b957f2a3e0cd41ae80c9018609fc1bd47b5871a0e242ab85732b3e1bbc58b478dac021dac34684bb0d5e1b543c687b5323e1c948a398988f6b58043b5868d09761ed414586a88f6b1abc3b586d52c021a3425d8def07120e1ca4d800d0012070c57287b4a93715f42034ae580a60154955858108c51ed66f7838700120e2cb00876b0d1a12ec35786d531060bf43da85d115ca11ba3dac76b0d5e1b54c4182fd107655fa3c6cdef0c4258043b5868d09761abc36a988305fa1e3430787b50e121cba3c6cdef00121dac34686af0daa620c17e864f0d3e070c3c685fb10761d623c6cb172afe1e34a4d5377994232340a28cc09ddb0e149bb4eb387520aa271cce390a4614946cf4e39898e68b259dcb3b1be638e4cc28e129bdf1abcd3486248f6b183c3da47478a2e1abcc1784e930a258043b5868d097610ec36a988305fa0a6c2fd86190e4a16042be871b1d66015486a83d111d61d1c6ca8527173a3bb47f399851ec91d1e6f78dfb1c3238243a38b36a18f17442fc90c6b4d35804357876b0daa1a343219a6789764f025b7c76b0d5e18445b785fb0eb2439c11e868d34cb1a7c9e04b6f85fa183c58b957f06c61e24873931905b61a7c102865896b32d445b781f116b1698e2fc85970906186288cd11902494666c8f91992b79698631685430795697e1508235235346a4826522fa45e6832d2ec3ff075215ec02854ada952113422994ad29564292d2dc0312b110ece1bf83b2b4b30b4c166837ab4af004c3cd585f805a18b4c2f5a558b4e10cab62c4552d8a15dc1d55a5397ca0a845e95a518016001cce083d0b49f18b4c595a4d8a861224241862d0c3264b42bc83d1001666a29bcc4bb26f14a4642890792521692e35a84ecb2a3181c05f9950b4935294c1f98492b1a55749f0983b0b9e5072175c37f07ae43e4175861cb0670194c195a4788825312892c5792249691601080d72655690eb8c8651299969061c4803325960042d1fc375048a65fad1ec0330c62078ad1dc2872b2d658600e880a8d0f085420086869fbb18a41f586551fba1c7c2bc9960b4731dac3b6847295470e0455158a3845e1d6c2ee91b8a86f0facc5140bb871a662c18f917d002205b405d9436b46f08d422191d4a86f0d94a1b5a3583de07dc6ba5a2d9a5a68b469d5a319a7268c46985a3383ee641ad18c4f71a5568be08d811d01da06aa2f4c4ad0bd168b62908d30b4574da428982deb22b02d4a4f473b801e1cea3dac7890e5e0de4354435386a61ed2759c28b04392d465a88ec703e63aca58ecb29322a2c72552cb6f026e2e52544c58106061cba53bcaa514ee2a22552c03b006e2a92c91da2932462d8ad14c1ef03e22e7ad13d2d70381689615088a911461b123f8c75129bd05de3f88176b447130c14686a6b44345242d1913eb43f0074a725a1d8c22185c2a95a1b80be1e8ad0cc05f3215685e02f879cb42b121c01683e70799684e2268618b3674db43889081096666cac41c6af310568469ee811cb3e70e1445448d78ec2235a58bc6af162d48569e9854f0c5a1ad4ce893eb27224854cf9578f870a5e3ad07c507253168361c0861cb093120cc245a0baaba563c24293e0b16f1c14380835d2e652afe19a80330c622afcb0d98b6b41314f4d03c5030c316816229844d091250fc31698130c314fde04893f70125680e25c8472b4031ac4283914507521b542be9148aba7574c87348d791ae1b6acffc01d2d4d67f630f86d8b24b18b4c9259fb8966130406159f9a1aa56f425d958eb3ef1acc89686250c5a103acfac4850869628e1e883cf31466702b21c3d12c860f3acf9c0312a1a538cac490df01de4c5c9c888f915861644a0e59f18c0e02fcb4f59ef89761f62b5cc5070d620e8cb5c90d4b3db03bc29a812d0239456655b91590672060acf5c5a909cd61b6331986cb3d307a49e359e780524192cf2c11d27ba1c12088c0310c62))) (q (ReplayFast.packedGroup 6 0x2dbad5ccd812e023652d42d6690aee1862967c25b04c64b3cd424bbb80ca018c5dd5ab786f655cc0109ab581b64caad59c3d7119d6ac62ff80c2a1c300cc8705aafa8b20dea94ac85120f24a541cb5aad8cc622cad55c5250f49504eccb91efa32647ba9d4c1f728252f165e293a915dd45ee0e8847922f56aa6032866327416a9e031847d22bd4dc600a9370b16f0b34c5b51a38cc2448c21f91a2b54b0e348975aa38a2e456aa58d3e529620f4ad50c02d21d96a7e290974ca07342a4d07851720711b1e291810285cb0f649c242c98d8e0d2c17282c8b53b11f4d4dc3d907656a663318ffa899313242145a97900a203cb265a9580260cc21c9c661087e18744288392b51f214c6385a6d803611841d2595d83aa0f2c0168629004e447411141758b9205d2bb1c5750ea5182e1ac995c82eb159430587f302e9592625e8752a84700a406450e9871243a228dc6170c225d8cd0e404b8096146aa02c2f9328d4a5e04292969fa70d1434495aa9f530bec09d4d179a2e3ea423e8fd2a13b12f40725031a6da1214d47414d8ae2154a056c6db0d2613bca1140a7ac9269b2052c14d00da02b2051c3810146427408194050fa6029c84740a38702028c42f83b70152029481840a3a13256fc05181d0b52711e41e55a91ab0210dc22c8618b51f4204388936d324b59a42bb96f1891a186256fd08108ae136c21b418f8586063a56ec5010a66139256dca7f226611e456bc30722ed2b560059813000e0f3cc92943f0c3243742194ad387d214c41e846c1ade2010235fcad30d7e2b6c3618ade8d7f1b0435f8adc95a72b5c56a86bd15a53286650806519856a36331902eb517197c7fd581387d2604ad3bc5751ad154d617f9534969f01945a751118e1a149416291112451119e23383a4af830174d3b45e1af8236da1a3c3470bc15026a0494eb079d223e4478528b51339bc0768e0ca0b70b0c82d5a879c2603b473a5a85b28e08bad41c661088660cad40d7ed19b969fe1c28f62ad570194c8540e9ad5618540745a7d8cc23622c67c2c320ce633c4595a7b858607c482dd05b23ed69e6161938cae470e0cb915a77846a40a2d3ac00b01ae69141ad80c0a53f458c94f50bd85424e32791c43b1e4538b6d2c95fa915f161c457449b8cb6126c32a4a9b826e38b253fd0a5231a4ff48994a79a17a195253aca7914ea29fc01b8a9ab4e70de41ba825134e365a411755cd8b2218628ccc43f22460e5427783d523310d8e38c98cb0e0a0d8cae65a6f8c6200cc9415a6d8542665ad35c6d70db615e498c420f8426083c1bd532f8aee4d4a41bc361265d1d9e2e8913f0b691ce639c88370ecd1efe2e487be84e319dc1385a698462588cab94351956a0e6c865802d06a143862e7950d21c14e0e1009382b4cb00cc318801734bb4cd41f695e533820f3aaf2d5e52439690e02f844130e1665e0fb81b68f9b159c3e644098052665a1a8c61108110cae19583508ac703bc2b1559d80c25672a73d4e701051e1e1c18786b0630e14c1840bb8b5602eac91c1af324565060329940a6d7018c9b559dd80c66772cb8c57d32e1676617899d8b38b08fcce259458cc66512c12c0ed3049610e2459842ae9f0e0cba740d5895a03523d5c3850f55051e1c08146acc70e0cb31589f870a627a369c6d3221517361c0905486670ccc2e65a35802e6972c64c06531915a76078969ca62f03bc98b56678cc2599a870c03321c155563159554b3db008ccf6598b800e662ac65c6ad319565962839964b36300accd84fff802e3ffacdac031336965de35b9976b29f0d84ca74879802a21e2c6fc0ed31bd43662e890d8b423003c31251dfac06477abf0c0272fc15bde20996f6a5e30d5c978501189664042388c01b0e214e662fc9398a82b0054a0a59fb802a3ffa8a1c0ef22851fc619d87f0b3a31ad4ce859c78ba2671a55ac57715695aa62e996a8a8a318aca2848998c12226276bc0271dad62fe35798be8ce30e0c33858998d5e6262cfcc7050c021c02cedc259277d60f6260804b307953f6a7e9a3cb107580cc7c80108da700741d586d30d25425e84b81ccab73009c00a8330aa730074d2193128f4b0e143d2551f8016001ca1bc629286d4bf61d3862733f256f438c861121792c7600580070192030c97e8b1d25f5545ed0e8a84a93b1c2438096ed343a180ca4dc5730c314eee26080e4a5fb002ccfd92fca6ef018c6d45321826e3c1a468c1371b150f7e11a921884ff09fca4e4277895618ec13b88d107bd4a762e885f9086216bc0789398a4d312f4239846d00fe435271cc2af1c71490e15486d8a36311f47e6514fa89a12fc347514d896a125a8a3d1d90d2544a626199daa23338f47548f77028a3fba871c2c3058a37fa29bc5370c311fd63fa8b109bdf15b46f74e39843e0c126f7c2ef2232545a6b0c2c117e9357e146932096df0abc1824765a32606d22e6c7650b9a44a258ec4bd074d14ae448852a95cb0b0c7194a599ab60a846ce495f870a541c30e4907a4aa49123fac1ef19911ed61b383590eb11e369bb8cc48e8f17f41ad816103551bc630098ae8ddf08f41bd464d8962671c8718b1688df49f41ab82da86d3168c852433da97e1e5a18bc5ed01f21fd2153cd5f1b6207dc5934155963a68d46b04083b106020c357876b0daa0bf40aa42878c26185c2374177850e) (q (ReplayFast.packedGroup 6 0x135435b84d70a7a150c8ff85ab0a6218642a2877f06de0ddc1ba81a905ba66e426a84d70a8614c4396806d0fe20d1c269849d0a8a28941c186a500e20f9c89b8b6f1b4a0bbc31b8a4714da25ec505817512c10bbe50f893b142a25bc4aa89ed0bea0bbc07b87cc96df25f45068a711496258c50d81758bea05d2512c4d709aa01b45128b6f0d6e14f42a185a723ff49ec3789250a28f0e147f8913b9fde1c347f15129b09200b480b848b2a06553cc2185f70b5a4db4d6f921f0d41447e1c282af3306278a5b7c3851b6914de2a48536967f18a41f58a78945761242b986190bee4ffa512c38506fe289435b8a2a944b135c2cb8a250eae0e143ae9af706fe28aeb3884531ec528962cb85dd086d135e26b85c30d6e28942c99aed0eae17749e64a258b861adc26b84d500da49ec2e185a735d925461d5944d21a920b61fd861889af170c4a88601144a001c07784d70ab215c486a9511105a4302512d40135d9284e27d850334aa44ec1d34953870a0e04cc049518df240fcd76494f89326952497d46d0efd24665028a0f0d7a283243ac0ef0ab120ee1f596b889ab0df4357862509aa20b637c8601067913561bf838109aa20b441d85a7214a43041e18d80907701c4416c82d09aa141c00d873923ae498486a84610ae2186429e9aec905b1354357882d10ea24643ab84d510ea141c357882d12321b5436d82fd0bee680441d911e9233141c036876d0ede240c78f87f1045e243ead5823092076594d0196b890eb01c4416c4d50b4e10dc26a85a70ed21abc3ab876d00da5e7a3b4d965105a5ae239cc01b3365135626a85c387020e147ca44d58d5e0dfc26a86170ae215cc2b785c335764c2436a9a390745170e26a837f070a170c9848f628b870dfc1c285c30786467c7b145c38ade15cc2b886af00da170c1d486d5074642943f882311fa608ba350d6fb01d64bec1b992d08b87185c309806d08ee10d226ac4d50bfe17dc1c18385214a3eea26ac37f070a13542e5856b89f63d8a2b3c62921c913ee2299a1289ab172c06ac43534c610da036dae912a60354036853d098b6b2c261c435086e120cae644658a863d8a224c37f1eed01b6036839f86fe69fa194c62906fa189213bc6291e21050e314869d23fd0356036807187060dfc7ac406d92a66ba4036845f08ca186429e807080db254c5019ae90cce44ac26a806d07460fac1f380d50a8a14f42a1861902861ac43b8989c828716ecb8e83a307060dfc1c292031b5636b46d2870d147628ac5258945093e159c224887509f503564a9807187060e145018da280db254c03683a707ce280cd748383070a6bc44a9853d0b9501b626a89532256280cd74866707060014003801b073e007494583cf2822187c316821f0b96151429e850309a6141cac286190e56253c0368bdb01aa01c412981431b4a09dc489891b0c7a24a213bd129050a038c06498070461050e269998f018a130c05d914081ab0dfc1c0890f129624bc4aa84c30ad609dc4b04071870636946ae8d7103e24d54038898c80db6ba44a9928b079e18b4395853d0c32187c2a295852822087c3338383019613143508769331e501c06a825304ce240c1a48359045e08cc342806d181e311c9aa8c1a80db032c0368919144a28b419481430b861ce206ac38301aa312c0368a25142625c449e814100722cfa4a7c69b228d03561c0894b12aa258c4a4894d04ea027406a490387065a7c133836f06be55d40c18951129e24bc4a480f732351da606280c32df60d94c3f837b05be2dba2e5c383070a368a26ac95307720e9c92983a335ea12d4d7584b7093a18541e1866707060dfcd7c891d121e172c224887712066ba43b4850f09aa6142d7cc9530772494c1d19af5090e0f0c8958a0306fa6be426a8624b5f30e0c1c28c45171203346785af78a861bc23b4c6bb0cce0df43b486cd12556bd64a983b9074617fc5019ae907060e14d78c6190a06368a501d83b30922a14ac6495387020e146ca9aed35e26b9a48cca03123201b44a95af1b5d21154d7895cd086617fcd79d2470c316bc622a95cf09a62bb2ae7d5cf07456bbe22f83fb002e0e9ad76c38107063e223ebc1010fae1ba2d75c69b23b21a42d74c383070215c42b79ae9074611546c9838535d215c42b783a308aa0e0c2988fbab5d30dfc1c29ae70a623d8ad73c38106fe3d2ad72d5030ba2405ad71c0312436332cc2e5adf8062122ccda844d35be0f32d70d1eb23ea233ad6fc5390c316b761c3916cb5b7090c8855ad98a0e020ad6bc6b70c3249542a084ecb1070074c415ad5a722151430f90eeb2171984c855a8f90e66a3a426c543109a1a5ad69d51529396b1e31884e921c213b2d05c6292b12682c1e84f058c5e1a5c2a190e109d12d662d48bc096a32d645a89ac703ee3c12d68c5d70a196b3e85295cd8b3a5732d66c75321496b2e22c844f0c314ac60f992b0b593016c0308bd0b4674b0435583772dd562a6d1998a890d32a9c09f8868b58f07bc5a85a0b87e618620fdc1fb03fa0deab62c4552d8a56341d590dd3416143ab61c90b2d86647ad62c43f0d01587e2b7961eb5874354b2283a6b2af0a0ccab5ac18c221834239877d0b461d7ab7ad6f523ea53c2d5fc52111895b36b6698fcb57b011c2bf8410afaf19846255233adee5f5c9195abb870a0e0c7a94b6f8e56) (ReplayFast.packedGroup 6 0xe1408f895307860f14a04896382ea3f8a4a9c3850702186c61c8f91046a05d434a86ab2d82269c31e89b2823f15cc0dd83850702047c1e18f94923b06ec036838507023e4c1e183c5167e50240ba8fe089bb172c233d5e1075201b41c184dd08a6119c2e893c910361ad4b8a854512a624746d3823517b5254e1c18d5c923b0e0c6d583831a5e49746d644dd80da13749ce90d489bb17fc30c85310ae657840dd806d08622f0408f85e9070208b4a5784dc8bd30e0435584dd82ea365a0ddc07100da27fc0dd85e909ba17fc48e896312a6115c229843109f644f4a5585730a6a57845e087d9002e285c141825106ea278a50bc431045e08b4ca8827d334a69cc4f1ca790449254e0dd85e909ba17fc48e896313fe254c2b8913d2b9a491a4b1c56f340d254e1d181ba923b13740dd84b309620e8c26e84b113fe17a4269843689bb17a44ff81bb123a185c2b8856f214a13742d483a900e201b41be89513272005c3128953043e075cd3992892861254e0dd891d0ade27fc2f486170ae242944a884dd0b5264e400b83a900e201b4b5b9a7304360dcc13e9430923b06ec4ff891d089a6b32414c829313924964928039142d1bf637e8a1e923b10d44ff49158ce626c23e6c5310a7a13ec328853d0a6213ec24183b934120e8a328d8492b9a10ca2f4c1bb13fe01b448a94ad30923bcc2f48435214a609c3a98a851fba487c10f45e980da27fc48a81bb30923bcc32885ff0f9a15547ee85e88f9b0ee41e298490a6e6814b3483a28bd306ec48a89ff2b6661241dc99c1002e52b410f943b04fa089417c830106ea194403885ff2996122cafa806d0aaa184c2ae856f0efa060c1d186dd228e258cc0b8a1b14e229bc53087cd1252278c19785e8922b06ec4ff94ad0ca20e041c28e190aae01b47c981bb13fe07a41be8ed1122a254c61c9a5f123a3e5c8978f9092a75bb422b801b26da10dc89e9517074924761be838507022a5cd2f87ff1f2e404ca31975d1e1524561c083851da219442ab806d1f2601c47cd81bb03d20c1c11782310466094c0da87ff2026073478593d703aa5f9c12f8f9732ce62b43b1895313cd19462e1865113fe06ec29c854b091613ec21a46518b8606ec4ff95b3070a31544ff806d00e206ec29c854b09f600c43288a6922560e147f499a11496247433b8673122a24ac14195f1068a45141284a69870a44accd089271497340c0668b988ca30a2c328923725161a920ddc1bb35ce211e1bf83851ec6151470744df80320cc2232c0f116b106ee1bf83811e960e141bf846503760dfc7bc43c9805a5bea1a3d237247210d20ddc37f070a3d8cd73853d0a6203d44ff837d0986292c0dd8231045e09f41a384dd302e59242188625079218a426f96fb037a447410e434793fe06ec117823101ea01c40368531098652cc1be93ff214a2bb41e18847312a206c8348346837727fc07a8a4b00e201b429884c3296614f4228837d09c20dbc1b9835732d209440de81bb09be4ffc8528aed078662541a344df89ba137cbd444e18a62130c07a853d1496601c534807106420ddc1ba96c709c25162534d0172c925512270c0f505ba01c40368531098652cc133981727fe2bb41a3844989c257ba1a3c81b068e1122525c531098614f407885a9202e4ffc2ef998e948f0e047a542ef85de25d250ac0170ae215bc86a487d87060e0443e44d589aa24824d1c763134527fe1c18da893a71ac4c4e85dd0ba665924d1c0cd125524ee00d850724c21d3454c90d488cf006c2818466915b0ddc14188ac8f0b0e041c18f851f1a01b47c3837f1e8601c47c794f71f161d8c3868a6f0eee17642ee83a28e9b140c8eb46fd807224b226bc6150c2e143c1554071870a0e0c51280711f7505d60ba8a69143618ec4cc417582ea262c31b899682eb18f431c8a1880e3135c2a186b702ea164c35f85dd0bb2495c03846bf8eba1bc43ab4071944a01c226ac9290d7a24aa177c97d0d7a25fa155c3e721aa0e8c00289d282eb135c29e85430a8a1adc51284d500da0e0c1bf91ff09a605d437e87970e9a0dbc1b8878505de0aac78f8f5b1eba381c162893a85df135c35b99b909ae05d437e853d0a861e5c1b3930f09aa0dc43c2837306de01b435b91ff0e9a134c2988619144a0e0c352807107ce3c7cd36821d04a21afc6d28fcf1dc6313411a89fe82eb01b426a86b709ae14f42a191ff09a616ac2c285310a8a289428b81750eb20bbcbca84d309aa135c2a285310a7a186478f851700da28942a194f707ce69b44d195e9070628547ea83830f9a1c346d64a15870636924e9c4b12439268e1c1837906ea1a9412889d30d7e0bec17882f9157e229450a8e231f92258478c82c7134528561c189ff142a3b9475a8ded25622d4a50aca15046a3f4478d96651c4928565f78c4f2cca306a4ffc9b1136618e44c149d387063f5235fc3830d7e1f344b0870d1fa23b9411a8c4e92c33f0c76e8235188d1f3652589e30d8629ba177c6b70eb20c1c1c1837f1eb639a47ae8e0706361f344b082ef0c6200ccbb682c504c21f8c66942ef86fe0e0c7038f5d1e020b1c16f82ee92c30e0c1bf82fd05e225823e6c37f0706381c7ae8f5b0d6e1d6439687cd25e2258655f8f01058e24ee4fe89ff0d7a27ca3e6c37f0706381c7ae82dd068f0b14177c9ff13e61b0c4e9417580da)))) (q (q (ReplayFast.packedGroup 6 0x12bc2e3855f1199211e1c288471a0521ee1c2892b10cb292c62a484790c2211c51885f31241211e43085c70abe211a2f9c09f12ea25ec2e3855f0be521864918a35013e25da423c861108e28e2430c8610be6249a430c09f12f6211e1c28ff10be628d437386e113e24c6451d45f3894617ca41cca7314a2296c51f8a6d125a157c2e384af10f91f86b6e83cc8d8713eca1f83cd000a559a2e1c59d287e0f2caf098f48097113422a8457067a0e042e184392f321f8485294b32b9a012c1f0cda1061e3512025c4ff2f3210e41c0804b135a26944da99692d8e2684aa586c2809713fc852859d2f3210e44238839044e0cdc190837106e60d6c1568251075252f49e383ff0096031c1f04847b4021ac436d9a732b0520e65028a0f07021b0c4eb82af297a24646ce46c38d863672294c8910a511f8e1a0877c8fc308cc22a8457070252d45ec83811b320e0411a8d5a8be717cc43e47d78a0e1ac4272478589da139c35896a48f074b041469a32817b02dc05e8050867b0cf41e344d5830e24421f0c38117b236745918c77019a13521e3c3811b350cf6218811f09120cf41e3943f07c213ea37ec62d0d6a6934c0d456b804e122c244843108ba6b2c1fa83d10c3e2f0427280070af65eda1e3c37f1b150cf6244838506fe047c19e9369287e3d8a19ec489070a0dfc2b5838506fe3d8c309833d0e66122c24484b1023e115c22a943f07920f1c07285e9075214243bb84808dcb249c48d863712511a661c28cff1fc2314c5ca89a31fc912061c28fe917323fbc62a89a31a050f1e1e395e10af62294afa89008793482459f800522490cf62458489086212c408f83c908ae50fc27d936907c2120419e83a9078e17a486a85eb800a48222f4c3851fc6170610f80e507410f1e013801723410e861c28b991e4a315468180cd03e6244a19ec11f08620f24244943f09f60f841c28ff3070a0f2422a84b1091213ec2bc8b3f09020e848d08031078e142408f8431287e0f849b4903f05be0cf47f8913b0a6f29c452b86e713f91386885948730ed120608f843107921224a1f84fb07c2114c22a800b2bc268141e885090c3e120493d8797093b0dbc1ae95ba89030e147f943e189fe578427343c986fe10c4258811f07920e7c1f08f7b0c265ee42bb85790af61404860862d0ac61adcaf782df3372122424592d9034e4914005800706fe4f0424094b9223a1d5c3af8f3f24f6182c9f998f904fa01445a8817501f6382a240c37f137e27144e689bb139618dc3728f6e87c3184c244843104a63dec35b97b9218214043168231045a0c6c3cb87570d1249ea1e4c11f0862122425886190bae0e7c1bf97b91b21047e08f85e90a6e0f241f083c3091210c4245807106fe0df41c288471ef63d8c66d80f50a6218642ee85df312a206ccc78f771ce2069c3b1818712fd0f861e4838506fe14dc08f8f630a626b321e4c37f07c2138408f8071093a12c425c84bb09024f7c1e48f7a890306ec1c18381130626c44d589a70be612021e4c5c10a6e12c425c849d070a0dfc1f0811f03763d8c2a18f790f060f241c18381133628f450e8481890221ec34c43c9823e0e141bf8537108e12c425c94111e0e3d8c2a18f79058e0f8428b87370e6a429407a84bd096218442d48e710fc60f2466d45c1897a12ec25c84b10c220e141bf853707c2138408f81bb14d626c44cb8a191472249c39b87350076282c52e8227139602844238f6316e6336c07a85a9004e5bea27cc4b9080d0f861f080710c02532a1f0c4e1136e0f849bc8a6c87c3047c1bf83811b0213844db81bb133a047c1bf84f90862513451f8a1f0c760f84016928b1ed50f8631d84a306fe0e0494b892d00760f8441c88d50d3113e603884e1136e4f7c53981bb133a17a408f837f070a0e0480b8a65252e170449684af214a0ee450f8aed007618ec52883e10aca2184432888b113a13e42f5876313022de4abe80568bd30dfc036811f1ee513861c2837f023e3d8c29b811f0a860dfc7bc8233045e150c116835909c2211a29bdae7023f1134229811f227a585a233c45701e2669208fc1bb00da0e0c1c2811f0ade2a141d085d70c3267042f4846708ae1bf4d0494110a6e152c7db8f171f7e388416386a302ea4c644fd89ed0c76262237ec383070a0e047c196b90a7e1e1230dc02300a917a608f85d70ade186430083a133822a1421d81bb00e201b428b85e934125044cdf86292aae14dc2a5865b0d2a688c38590a507060e1430d8fc11f723c5c5c48fbf1c420b1c3eb86e9124a1bf447087352e6917a6233845735d9119e08f85d707426704542806d214a11ca08fc3830702047c23385e921aa001490d8d928bd3119c08f95e100da17a49838abb227e172c275861f079e00143ec45e988ce5784983838307020e147c1806d08e62aec9e4881b0d6a1e12233c467023e4294ae685732ec6115c229891d0f9a0ea40dd806d0bd20e043f0822d295e05d47698c3b046a3e723f0c3811356260c4d389b312661284176863d007a1f8248ec91d2b9a4ffa48ec1bb00da15cc32e931109bb4adc1164467823e0e141c0846721aa001490d8d9488cf047cd668573037601b41c286a312c5047e1d481bb00da0e141c085ff08ce137427d8573023e3b441e183c5167e50240ba8ee8823f17fc27d8573123a115c21d81bb00da) (q (ReplayFast.packedGroup 6 0x89c07c868b0cea3832445c04b06fe21f4aec82270d1619d47b9487d86fe281c506893910731b8407c8e128fc71ad4cd4859d09d51cae00d93f68d571614c474677896a4f821e3c3c700e2012c1c08435086e19dc3559ae729521b0c25a95cd0bc60e8c1fe82af14b2505c4dc46778cee1aae025837f070210d421b85911e9619e62838cfd227a0e8a26ec4b5275a137233bc04b086e10d433b84b52b9a4eb411686ab10720ff42f183a28cef0f1ccb383810fc6366433ac04b0e5619dc33a8679145119de0258a2d0cee29aa43dc01b012d1f8e0258381107252a43f18d9890cb0c3c14b47e3809610dc2c88381055e29643f14839878e659c025936f00e20dfc1c08f511cce3d247a68763139e089c1878a0e8d8741c4ac686c30d1d1f8e333804b13b22784339892f13cd1f8624296f08e5f012ca54472b809626d448a89a88da74c4c8a28fff343e15dc20746c3868a576a257ccc5161a07cc67f428d895e0a32328d12b0ca252a421b97d1043d1946002801d2412087a2e0c62927810f2e2f18436870714c4261407187060dfc0388f5900e2094c025837f070a0e047a58f630b9616142c885a70b52540c66d86bd0906573429886fd1ef208c4a2c8747060e0dfc73883851ec60e047a583cb0642383c1ab84db81de4252000c0012ea11206306860f0a1d0e9e00383a6878f012c9e6407180e20f1a219d937074d0f062c89247086505de12186d280e3012c1c1838509b644ac7dd804b07820fa4989861704a6120426d85f302ee01c49b49503043e05d42bc83a5003617a21e0c4db07060e147dd82532876136c1e0848102ee194436188f907ce012c89585f3295256cc2e046c380960e0c1c283bb086a3eea328c04b225617cc1c1838526264da410f817507460e9c00283d1079a18b47dd872b0912120cac743c1809644ac12984db02ee0e0c1c283c11f76172e025843680e306ecd1e807100da12042f981750ca24f742e5465180960e0c1c28fb91e2e2e240f98997131a19cc33b899b130657c41d143c1837612042f98383070a19442a783c102ea654c7dd85cb80964c4c0dd9a3d00da12042f983852b663c945cc81f3131624c401c93e312250f06328854f0bee06ecd1e84810be6012c1f383c107722a1430c914523ae172c2cc86a10b81194624085f307060e1432883b91f761af602584348ca317dc0dd8071009605d4a7b83a32b1e173cc2485ae867b0cf47eb44db809612bc14689fe895f13fc1f483a2851b612432895cd09126bca0bbc48100960a344ff87cd19fa612435181770d5266acc1d869306ee516c281877a87436074090428d87060e147dd804b2a06094c025843509020e147f194eb2af665e4af6828b051a68f41d0448180960e1441f83eb0c520e8c1d380050036486c904950d0bfe01b403881bb2aae4f6c25a9a092b4a563c2e5848b09023fca1e5c001030e0b143f4434989b6578219ecfc5171a3f54b438f1c862f175cc9f404b809627fa0c0c01d2929047e92a97b8818f187c05a872f06ea0bf4a6d40b58c3e67f43f186d4814300a48a9409f802e4dca04ec02d0799012e05a833d023e1f84bcc843900960dfc1c080c7030208c4a2c822d06424a5ca5f8357013a270c4e289d112ce26ec48b86e701fa027c66f8c8f27a6334204ec11f067a012c05a80c703020dfc3f084392f3208c4a2c832106ae08b494b8381014228d448f897313e2027407e8cd1191e48448b840a1809602d4063818106fe08b494b8cdb015202844884181818e02d419e82310e8e4292063c0b5067a0c5c06280c70052060218bc0b5067a1f84bcc843900960dfc1c084bd062e508c0648005005a00840158e671ea22dac70295931dfe0c3c16082991042404c0e781e903de070c7604317816a0cf43f09799087206040cf933a830308c49fe90a4816b012c1bf8a47067a047c3f0804b06fe02d430b84b909760f2c1e69a610c5200b4361911d0e5e0c5a05ac7e1023e0cf4852859d28e220e421c95cd0302617c47c802d0c3e18a41e690b10afa15fc27480ef0d425bec16f80b5067a4c8c3f0811f09d203bcbcc804b06fe5234a598b51043e1b544cd8991133203ec35e8e1083031f8408f833d06fe012c0c083cb079a698430f8629223a002c36193c127de0c5e0ba8f6a83030cf408f947106fe1f84852859d08724c34ae6855d0ba220e4129804b156a2bd42bf94ef27822184183822f298609ec0c08b51043e099c4898997129626444c9898f12ca24c41a484af0b92027c18b486186fe3c1c84982c1056a046c70748398fc20cf443084b910720dfc1c0804b1e9502d605a930c90c30dfc1c0804b023e0cf47a58847804e0f3241cc3f5359d1f86025839e8dcb00b406246c384fa65722fdc5770a19128e2fe969e80970cf408f845708aa113402584a307360f34013802d0062429407285e30bf613ec2fe85a509ab0e1462a8d031d1e38bc52584d48bf70f3485285e3004e00b4072838521421a8c2bc85f310ca1b922f9c3851b61178e27f95cc8b87405c2fe8b1d17fd0d069ef877d0682442a251c04b023e0cf43f083ed0d86183c2f1844d08aa0e1485086a308ae42942e185fb0bfa168ca5993f52a8a20e443d88470dbe18b48fc86ad0946340468487631a09128e43085f31242247c49385c70abe128c43e45f3870a0e042f98a391462) (ReplayFast.packedGroup 6 0x5c5c6598d690c26183cb30857b27f25a64b7e41398d6a2132093d0750b9903f658b860531310396000902e81674e6c2e790af024101c624b996b0f0901be37f98090e1101b60aa80fa8097151407780310741000600089fe806f0d14a6f8436800300041c083851f2a012ca8180fd309202cc01b95b301c900de02584350166012c07e9849070a00042448037000a00ccc1f83bd24c61a8c98983a5043e17a4b3496e10af2258a01bc06d091202cc01b804b01fa6124000920900e256cc0378631261e586c9b483e90c3205d411283712a6a68bc21b969f0b321352038c037334601be0ba80fd00da48240599849000256cc2f4406d816600dc02580fd30920e14000807100da06ecad983b92a02668c2f49557167e4eb495b93dd1382245c53a899f00de2be2059c0fd009644aa01bc04b01fa02cc1c2800122563fcc09380fd0166000409c80330c620504ad980e5006e074cca182cd00da4c44aab8275070a056c4898fe303ee3baa166c1d30c6200cca58838526d251c491183e9282e4c6413a815b124624a4493892d122618e43708fe684eb0e145cc415b870a056c0668d0282b70e1462a403781fa04e43188033028256cc0728127016652c41c2800100e25db401b89d1122e4da491189c51a062e6406690c318b21b844e6413981fa012ca54812702720d7c133837905b504e607e800100e20e1401b82cd0c5256ccc24821f01ca261448b84af04ea033460e81f318a500de07e8385000201c40dd95b3065a261449a8b99006e00f448b93bb137d049e07e862d024e04e40ad889b02ea0b34ad986f701fa0004bca98490bd10b3609c815b02ea03f444d800100960b4c93182cd06be099cc2485e90476024a169c0fd0002001400d8141241217a2166c13900e2245c0ad898502ea03f444d83850002012c9318275007600dc4df893507d25fd213acb5f172a07c45aa41758e5e03f20adc0fd009606ec328413981fa012c09c82f3307a0a248959313043504e607e8139004e056cc2480e482b756cc07e413981fa56cc07e8141009604e4cb7915100da45949f141418906487209cc3d122564eea093c62d01fa00ccc0995b3059a0b5c16980b30002012c21a94a9349250ec12c98492fce1224a2b96cd275a659c0e9969f32de6964aab889b06461cc434c813902ea0ee488f8141024e18e45364141870a660c4c3412785da18e44bd892714aa250c13a8037024d02ce02584350166012c0008141000a0ef41d2839e8283120c0598a250002012c07e914522564824ad985e926d20fa406a40fd80020e7a059c04b144a0e141bf8001086a10dcb3484830912698cd4285790166682c9e08f6326d20004025865102ea17ca059ca25009610d42448483350a4da4059843730a60004002802701720e7ca5497d10e5617a2059c04b086e10d4d31857b0af212242419a852cd2614c512800100e226fc4e68935028203f400280270166056c11840fd800228940259853086a59a4241848900e26a144df843734c615e44e6857b126a0504ad99a0b283a03f4ad1414180e227141c281410062009c0d380e512ce245c07c8039166d05061c29a0b283a36c407ec0710c6e18f44e595d51309000602583c72a064f34025843701fa050400083c70096167421a84c305de1404b54822e8283000402583c7086e130c11885012d5103f6000804b078e4dbc146807101fa273c35e8483091205049d889bd086e130ca1d87470af614da0a0c07106fe150c2a284d307860f14a038791138e50744b389d10bb61cd44a681411ced03f60258435078e122407e8001009610dc17784d90d220ca4a0b40fd878e1af49d680fd0cea1224177c04b078e4dbc986837f049e09ec2418001051a130c1c19a4f044e6a142bc857b26d2099ca5d961f1ef60bbc4b6887d0dc50bbe1bf830f1ce103f61e3804b051a0dfc7b94001809610d402585cb0b220f1c9b7859d2a064f34146838506fa0e0424195cd0aba14c437e879100020c1c9d8931501fa0eec1de83f507e664b42bf94ef27821894271811905de25c44c0897712ea25f448885ef09510bbe025837f0a5617d470785291446290452a84a705dd14a62fa804b070a0e0407c893d127e251448684a98dc214a4254452b80960e141c08a5b14a228bc4a3892d0be203e429584a881fb0dfc02593cd078e4dbc2e584832b9a14c414693b1060e08bc13d859d262a164437e87912a064da4133836f2976136c3df8a5b1302280407e8e0e8f7f136c29893690aba012c1bf95a90f7e222c447883913de21844ab488f86fe27cc4308958911727d44ae813f329520e62fa95a906fe20e44f6895510c31b9c09f8e749073129417747bf80960e141c0897112ee25bc4ba896b129217bc25286e7111e1efa177c37f070a1714866400180964f342e5859d078e164424195cd0a621bf43c8936f2a06161414682ef26d21b8c000874726291b8e0388a1113a20d64190858186ee099a000c53126d200042c0853780e22182000d3690a6e187c27480ef05be000229bd3693456144c000c0010a6e1b8c37089f480030dfc66f8e751c26000478442ef8f2214c4038837f06fa0eec1de83f3325a15fc9e086250d62138cab6811905de222c4e289cd126a20e44e842ef86fe26044bb896d12fa576437082ef1ef9222e025837f1116296c50889472bb2))) (q (q (ReplayFast.packedGroup 6 0x25ec29088ea92ff0004b3c497db37e0fac929897b0ca22d1a4bdc001169230240f7805f20424b8a4b7ce891e2225bc5a0897b1d1a467c4908e9092f70004200838721ca494c7488c0100be0b0c150987920b237744bbc1e9119925d6330891892df0e1c8728e910ca30a84d3c463d8c7a1942351c8df0d4502ce73880b31aa5251e183988e875f0004331861d10e2415483a99f3206a161c21f9667072a0ebc99640b3816635023e7d62b341902ce05989471d121f3c4b78d5492e713bcb19496f9a8a259e000866312cd24d6290932c8f9f000469f80b3128e3a244b78d550cc6161ccf99aad20aa18748289035213241d443888f312e624d44a581f1163606d4013823312d60f541ca843b087e484c3e749738002198c82a9075355a4264cf988a1206a41444a58b1b004e25ac1ea83950876352c0f881b50c7e08cc34a868e92d725ac1e8497180023a24161999f22ba203cb858ae092df35540008e890cc6415483a896d16366ab484c866333e64144b26496d998e25ae28b932c92cf148445749658cc663ba4a3c9471aa5258eb1c90f8928f251c72f495d887e5f8a4acc6630cc23a9a48bc1f1122d24d6000861d1d2e0b0c48a8b43004e1574c3580131269255e74498f705861fac6a5494781663a3c74498f71a7e000416188b31156404c1c686250d62251a4aac01317a1254e1ec8786929b017c8d3494b83de4b8a4a3d26b104e08c4183904d1aa11ea600087a8928b03bc16f48bf8002413a31bc5450c6d08ae935822a8fdf1104d0d92e92abd11be424846e816702cc4978e71056a3a2445f8e550fde3a944a28eaf09ee448c429882723ed2516000843f0cc2398c15a86af27021efc80a829b036213bc4a286da8fdf3a243f789291d5d22fe74488bf128e252649f9014928f0ad472f80010d5e10fc330901509de419c9c08307053608bc36d8233128b1d8492748bf9d1222fc4a1c393127f13dc6a849399d4624a627b8392917f1fbc6a646a3a5f21a8a3f7cf110d5e1daca73835710920b6a13ac02d04ea0f42059c0b31aa50e4e3f7867130721094a1340b38726397c000892f1d12394405988bf1cce39bc29086611156415480e907526ea60141db48bf917e24fc73f97d51d0522fe3578d45125a000429088ab20aa237c83a88be8167000474480b31cce148416189391ce6596c150916f104a4e0420f92f6816702cc494893f8a420b0c6a884f7236924a64948e8288330a84b5d40b3898e1abc872808329ce0c1c49c800109de003409b84c71d120b0cbd790490532376c41280b310a210644fc493d88765d4a45fc2c32f2222fa49cc4c70d5e020ca7384ef060e4eca49ac05f180524ce73e96411d0524c600098ce92430b0c49084d4925f3c4474749258002106e15082c327010e4e1c9841b1aa635041c489251cda39240f8905b21ca39ca496c6611a992496728892503e20e24872892b85864dfc1508d50924b0e248728e9b124a13dc150882531624a546ef4925acb63a6a20dc41b1aa5247e0188545272203bcad6491b858619843f5c1f10f7d106e1c4841b26ba396a20dc38921ca394420d82c32b0d106e1c4935d1d210e4e7558e711d12246c48f892b0726106c72e97d51cc1106e75484f7202a0a84b2d98b1124a20921c9c0011c9e394c33084f720aa18741c9907508360f5426687eb0a2e6a4a495ce511cbe3aa4494c4f705860a84b2d9619103e1d849644927888260e2492d2951bc1248e124985b2311248682391f6923f09dc747491d85425b7a48dc38921c924660f7891785861efa48ac1ef0f7d244e27780829223045ca4f811c919f0f6c467490db3364c4a480c033002123fe2909ae091d7006c23491e891cf000445988a92662201c45084ef2efa06da470c4792dcd23560cf91388a93005c31683ed004e1522466c0170c3604b4d61489d8c5a001c005854987a257942a487d891230a84bc6488f870e44ba445c3eb197521f600e91d1003a239cb9d92ac90c300c4a1b484d80021ff41ef48398a424ea2416c001058647843d4829b101e5d7c0e24823871223fa3fdc70b0d451efe00091568f236004993472f87b247922b4c56902351cae3179a108def1ac41c690b48dd34ea48e694128dc700049c046e185425c9235ec6b52ab51a8e80e9013076a551c0e74699a32606e2348c57314f119d6b0786e88ca34a9c3eb8cfd15a6671c1e9463d8a8614f4298850713a60aac30c46378d6203bc01895ad0ff517d61c690fe8be7600418443cfabfa45849cb427584ea0f3a2f8c24322e517a62e985b48b9b1ad478245cb89de16141d2455d87120ac447f4537871644ba295c6271e2240fc359876b0e3256f4a7395430cb61a7c873833505f21c043c5837a8a530004d4644e38b26206a26cc3dd0f0d04e621f813889ab0004330905489a70ffc41644af80025fdc30e44a9886e5604c5344a7a38622121e3c57b0aee01421dec6b708ee11cc28384ff10d649ea1dcc4b124010e962a280ef09cd0e7ecbb84e70b5265a21c2c3db07ba30a2087c0c32df6043c0084383a0c6073a1c0d5f700a10dfe16182c11c550df62fb949a865b50e4194d5150dfd0c8e2fb995e85df183c09d42ed8ae61c6c47542d38002427a166d52902d909d6298985c83a7208c0e741bbaada04620bac4ef336d056e35a84eb15da692a0a0c0f101de) (ReplayFast.packedGroup 6 0x302249cc66309aa3aa415088bf060e462458d8bd100be248241dc23312f502ce44599bf10760b040598eb1217a2d32473c7a92f35238e75884d5169120ee0598de88ffb00b4a1b46bd875e00e435e8d488f031ad48fc4707870e42ea20cc38722590ebe01c8419137e238c1d78d431d12259438389390f02198ccf988b30ffa40d4adf883b0f411e060f88eb11d0e13dc150894322111c1e38389ca875f350c01c86ad137e10644718e891a7e239c33185870e0e67cc49a905120ea0ebcbbd932d0a2e07c433186ad0f7e0ad4384878105220d521d7c6630b0e187443888f3126a0e4c73e8c0309de0ebc74b894723111c1e33188ab0c3a404c43887071a965d7469247078cc6161c479813727a632ec23c84b32cce1c1cd5e9477056a073c0e881f104a6300c9998e9691cf1ab47448e9f03e225646f489cd1d0e0f5c47397692d65256674482c110da1efc02f895922ba2b824e6c6ad19760f54c7b88e692cb131c7448e571c96259472948e39a8610644df80391d12238c4e58e890b0e198c4e648e39aaa198c30e893320f2428cb19932d09de145cc8f98cb0ec21e0447149cf854213dc99449cdb1de35424e5c9291d61271e0319348938b41d4912988e938740d445449c180066a3a4dfc0391d1e26f61c6954092931ea440743638a860d8c34b4419883239c249fc2a1254222fa457c23512f510667448419115e24fc6a58ea12fa6351249fc039125f0e2485d48c39156640445448af883200e44978e511d12230c457893e92870f5c4a184152ca124fe49c893f1d5258c47404943ad7e1ff249cc9291d3522be04184ef115d230e1c491211285106601c892f1ca23a2446184191d12252449c4419a1ca1c6420c8d4c80030004d5647a180021e824ddc00120551b0600086c093730004b9249b7800247ca4dac0012f8126ce00097269363000455749ad800268924d5c0012e5926a60009960934f000480d49a580025e724d1c0012f992686000908286ab00041aa499f800247824cec0012ead266e000959c8f4f00043d3499980024c7a4cbc001275d264e00091b293230004c01498f800262324c6c0012111262e000987893130004b164987800261ca405c001101519b6000866c930b0004bc44983800260424c0c00124fd25f6000910e92f700048144977800256424bac0012a7d25ce000924e90db00044364971800246723cec0010f391e66000879892df000481e49578002423a459c001116524d600090549153000445449338002406230ec0010c3922ae00088aa800700040014923800246ba02cc00100b1245e00090f691d7000482448cf8002419a461ce89072613bc27b80831d5122be1c98e889077105c93847fd80021ff4499465b8002589a20cc22b046608b412993cf0832404c0e681e92b2e196c20dc4bf0d4d1066330884b11864662115c43f0cc25b0c27791a321f61d8414d9542816700041f5866320aa58cc83a84ef12d60014b5340399cbe354c20c80b31ca208ac00084c70b6e3a2401c841b107622bc331905520ea23ac00b88ff1a8922be0008e871d3e0b0c29091f103e2074c44097f7115520ee74488af0cc6352c4678d4488373a24466883b1686106c5a6483b9d1220ec457ce891d3e0b0c48a897112b100e601c8d55115e148448b48af8002198c4574917922e135459e491783de35142908917265900e6cdf8d551636161c0f78039003625ccb53403980720014904851709a2245e440901325c500e61f599bf2d4e50dc43092632c8e00b416182df213a2a0c550803915d123ae49a8b3c89ab25cc90b422b9ca21064059822b12ad106e33189168457000474484d504563a547488663083508ae744822b080223aa115c0011aaa6ab484c88eb002e20fcab182c3039e07a432d8a8f0e5a015402b837106ea008494b83210455246e0f4960e89ab13546a449198a0e5ae4af183a30bee4e52475cd55163620ee33189188f4b0fac95385071076486c9cc83a28dc3555c8398fdd24b51946290888489ab1ac48fc4419800202cc7448e510832135474e81f1233e3abc3288ea50cc222cc403963e8ca300048cf8eaf03e247e447586e089ab106472880b31d12467c48d8e890166394420c84d5233e47e432887a5124607c482d80011d0630248f89a169247000474d8c0305860a8402f91e08ca302cc8fc8e891ca210648cf88cd0ca207c43d2905b12f519465a186511d35233600b802734b9135620c8e510166135446691f89237246cd3d80011d2e198420d491b9d36246c75148cd8d6e3a2cd3d8e9089ab467c0594419800239440598e8908323c4474989231d4a19848cf8eaf12de3a1426a88ab1166187483a901d100e21c44ba8b4b002e100490b90db09de32c4a7880211bce23340f48a9731c241946054975800222cc403891c92df66fc5a582a12f1a24846f3805f10c2006c605492380020e1c87286251d5e0a844758921169610048f0972512ee652a490c0012d6123ae02f8c0b0f4b11a4491441981663944744896f0f4a25d48cf88eb242e13bc4be89211cfe148420c497d9d063a8c290866123d525d6cdf88eba33e23ac3288921168923ae751897516911e96263838721ca25f44758401242e66bc27782c30f4a416c15081e9236e62c446685211bb51e967418c090a42017c3d248eb968e25f40f7905b1d06)) (q (ReplayFast.packedGroup 6 0x1b9425c84bd079a031412985170f5d1b96a5286290c5a187c5a2901735ca122ca81802d27ea11dcaa280c511321b949a7981e913f366c0848b45008a069c09b8aa08dcb3f4c3a8822e8213227c6cd8a8f01aa13ec02281093596069c1c58a550ace2dac66d4109913e366c54780d509f66b2c02281a70212294485f8b0315de017465d86e48213366c02281a7071618a4872810916260174c448bc89627541c0018897352e2c4a084c38b1b3618a487281a7026e227c54780d509f6011408480312ced227e44f8d9b008a069c5af8b6b16912bbe5b7805d15de2f2c5bcc1ef21352dbe5188a731a1d2dae0308a3b2a0e20945b5862d16de68a47fb89b90f4e0a448fb4b6fa33e2d525b5ca3f1ff12d7e1c5862921ca332c5158b53177e323c5acc05d13212d4e5158ccb098e04f40309507104a2d4a515c6290c2e184cd248a2b167d2d4e88c93931c1d28ae51583c8913f366c02281a7113e29445a4d8ab160728c4a839a97161d29461c580611476541c001889714a240fc8728a731ff929463169a9714e62e8a44fc4c7071604f431490e51996042458186e528426a5a372c14517710556263813d02122c0c0f7815482130e3c263813d0dc901166cd8a8f034e131c0e4813d004e227ca81848b35ca405c2c2804535961864d1084bd079a551406296fb0a2e0424129805703d21eba022d4a50c5a2d14d72848b2a06009c547861707ea11dcc2183cd288a020c29c85750ae65bec16f8a9901e60abc5ff80450609227e6cd8a8f034e2d2406a9acb09f6227c528889f071618a48728a5598663ddc52a8f729693069c6cd81c9113e009c30b83f527e62d245a9801714a32d545df8a5119ad2d5651d8f6a96a701440298131338608725a4ced7337e31d4030950731423de244fc89f16922d3651d8dbe96932edc5288c7c95732a0c642489f871618a48728cc72a4a145c24193f3113e035421d8ab91b9d227e1fb8cc7071e131c09e8ccb0aea015c0f481550dcb018400188972231055626395e72cba227a03fca850916540c0e48155087600b430781370f3601fc37296fb04a614e41e683d527b20e5415a92bf10952a16245860f14ae0fd45424b45a02e168cd72848b2a0600b4894943f07992d0e3b580ac96830a844904b3799d628ec7d04af580362ba622b936d2b6210da570c2c113112b663138fac930308d44c04ad383e2365a557c01721a511ee23d81b494eb29d45574ab5803629d2557cad90036115cc9a936c94eb2b64840936d2ba26492525cbb5170528fe0308a72834f292c0d38a750c5228fc62a8a511fc52a8600f8bfe95336adcab997fe951f12241b44a8380ba29ca51fc6292b6661045419503147e3f8a541c43b151e3f8c7b18a83164d2a3e307813d14ae0fd49658f61147633542458a85a78a5bf2541d48110a25dda53ac1a71f2929ce3d498a0834f292c6cd93cd0b4e187c8529581034e0f0c244831709c9069e21d861f0c5a29bc53885a72722072416f90170c5204f485295810786122427281a709de59a428a857b077a15ac10f8a731a562d4407d4a73b0721db402e95e7178929c62d398411e7e570421b860f14c929be30f85a714de4294ac083c30912492a537c5312efd29b67a38a3b19a129ae30f85010e4a139436a99fd227a1dbc154837905f255223b6c06130711da63b487d68c9b187c56e864d0c1a1db492586f90ead1936326847681fb5604852861f0c4e03f425484770eba1d5c30698ae94d314fcb5284e494cb1e5c1b7835d21592986077940094bb01745ec4a5b8772156408f494fa792253a52bc0273529295615089b494a301745184a4b871643948608f95294a3fbc6818061207e3fc41618a478542267a520c023352928fe51d8d02947b0b1c3364a3b80c228c251cc2c3133128d6755862d1d0128c63d49776945f017c6054a2d854247b2514c2c7241e2034512c61f20ea482a50dc9351436245a4a8ce810c62397a487c2c32152683c2839ad90a2e25448b9974300360d143a8890e944703bcd6b4a1f8a0e487a50ed3df34e1286e823956a9433017c5fd4a17ac8617fc30b849694235db4a1582dc941f1ea44ce4a0da31e25ea505c85d10e2436a503c25f0405281616286e2940300cc3709223243612d43ee47cf8a461f3a4ffc2c511d527f6015906493f74bdcd0649f593c64cb24f9c525265927c616289ef85421b8a4f6d1ef238d279e15089b893c741d449a49e1854227663d4967e93af082ca2883f72a4a4eb432c49d188824a0a470d86d11c24cb24e6c2a1242659fa4e5c7a9104926fe812925f208525961eb96b4849b0934017826129e651649de49599166201c49a90472d15251e330894380c6039249cc0632741238e15083ae909b21748ba41f9841607e2422c2b113811dd635899b88e2b50d40254707a33622aa35ec7750d150ebe162899e86c718641f782748167150c35a836300164e2201cc0b31d1200e472898f71186352a01cc0390e0e0eba27ad58f0da911ee40388b2861b1ad4309860f0b6a2b72185c6150b6902ce35e83af00723a243838d3f111e02cc75686632c6624d4277904720ea4cb42af8939109a0a8445f84f523ee0c2c18682b71a8a147423d843b07460f54b1c447b8cc667cc82885870e2a11ec0db81eb1089213630e8e831d46238cceb8523109a32bc6f2975933ce) (ReplayFast.packedGroup 6 0x2a5cd418d889bbb0e242b34a978712265c4028f57046a2a5c4bd81f11eaa159c1508f5a96ef3d0c7a4858908865fca052c1711ec605c4619817119b605c40228d5d1b0202946c149e783e226e2420cf770542596c4908b76814b358c0528d871b1a07c44f340a5800621cc6b1858907121e743e4895720ea1f9c89699b711a6145c0529a312e96363a052ccc70c5200c466590ef074211e40c280a508511db62c48003247e60cc43983d50cc210a444284790a2e0f3401885e7828a38ea257c589298a04f43b68957000648fc277907510e60f5404184d10852145c23c83cd006244620d3c3890d5e539c87283070c5a415c67d4173810631fa0b8c4af17ba01146ae800310e61e643e087a9118e1ccc6d18441307248fc2b28ddd0cce198447b82352f7e069c21684a10bce6b140b981710d7621026eec0451b461104c1c84ef1b66020c4d0ca0d1b6d12be0228d5d134237746ef8be3000621cc4ab90750f52110491f8429095e0f5423c8517079a00c40a28d369bbf35745ed895720ea1ea44028de10d5e377c6d38a9703e266e46d24de1ade6133a6efd2250105377602285891b51376eb2d98149ac705d404149a1808a3574001887312ae41d46c98d9517b24e2c82084411b3a366448989a09abb0194030984c9a830e2462385671899160e35b85a70b0534fe160866c9a4b17fc1e184989a1303341ed81f319fb53d43cc4c538b5a614c4788cfd185129c686086b7136a29bc5384a55846a5f641ef4583a14a10dc52a84532bc244f4272404598a60114c2988f10b5a160c67ec31f22fa1ecc05f808d02d1331629182c10145218e89a8089156d160e0e4985308b616b4c2c831f22fa41dcb748266872b0e541cc83d509de160a3fbd853292602343d943e587ca218c3fb4c539852011261dc1ef264d01160228d4e987353d442a4c298b5a614c18f917d0f663f4cc9e83670eb53076076916c945728ac06c4a6594ca49ea60dc05b00053026a22837b2ae64efa600c05d0d9d2b7622a93e12b1a1d44abd868a94d718b4a524a3d87ea452206cca8f01b101160228d64936b18b481f489f806237c23c5c0fd1ac51e0ed0686fba0f2217429096528c9b0f649f844dd8c52529224ec0cd212d03f627780832391036627d80d4808b072409e8045075a03f426e84510c2e19342d386b728024f34ae09a11000e002c24e87830c6614cc56e84e51e7e15e42bd8b490df61e2c10f8e392c460decab980d904760a3a24ec5a7214a570435b86170c2629ac4da849d1e7d193607e84dd0c9a011409e90311ec65e5c6d88a3d113d2d2606b83c6936b169c85295c10c1e185c309862714d61e5c79f489f973211441c595612aa203ca367c3d92cfa4edc8af44518d9e10d485285a308a11b3e24687e108a259c226ec0fd008a26d4a00800b000e169cac090a501de4f3456f84dd0d9e31d41d681c92f2e28f458784990c1e13e41c087af810a1a42367d40115be018451d87af1ed51376b1485a7279a116c83b90a508f210eca00958101de2b7c35b9623075a0e2c89695af09320c1c30785ff0c0a047c79f875709de1b3c26e8b49113e323c8bb8cde913f28f41cc965110a60f5440388270cba415c44f8b1496930e2c8968061147e1ebc7bc49b58c9a03f402283ad1692300467f9797136a3352600cb490c9a2d4e51d8db09693193463d8a3f071644b47f84aef9c6244bc719489f83d208640da823329211b9642e9a968c9b011407e86e50c9a40c46c5464d871604dcbcb8a3d31121934ab0889f16511b9607e8045075a1b944dac01b08ae5cac9b646e581fa01141c5864d0dca26d466d933915dd26d68968d8e8dcb19340a381372f2e28f45a49767136a1b945944b4998da290457f49b5947a04dc263838b2ece26d46e887ed148244bcd1846e5826e5e0cd4a80231a6503f607e8be28c9b29ccd4f852105866284413829920f243f207ec04500ba03f45a48b53071628c45398db9225a36c207ec04500ba2d4c1d681c9146203f45068db10b4e1adca0093cd214a56043d79a110c6619347b640fd808a01745a98a7300ba28341c5912d1b72169c35b93cd1e22429421d80fd08f21b947be4b5396a601125f7c4552b1a4f842c2847924692f16d4b8bac96a72d4c02e8003353e0e2c506818a972b56349f0858508f2422a5b7c2c3133d2d268488b4896d7094c0624b5f88aa56349f0955d0b0a126426784ef2b9d2d4e02e8a311b7d2d365398ff09693169c35b93cd14aa0b82506c7a9104a0a84506904c962744b466f4aefaeee3daa55ac1f1152d2a8647d91f5255928e60f78a3894ab11342eb84550b4e0ef2528c60124f528f61ec93f1352d26d61c59767112e6a7c44fcbad225e2eaa3d7c5a70d6e4f34852843b08f21b96c1c92db2049190e2938a3c834f2f74cc189b51b650556d4f8dd08213439403fc61f01061dac277876d0876580434582330c86459c4bd4045827a069c6cd804530820424a528ab51b165294314807e821304245a68c80821304240228d9b3082069c1c5862921ca2bd4665815516a633746478891160d05560848d9b008a61046658629071643940aa81a682130114b148d9b3082069c52b95b3021204dc5aa8cda8d2309fc116410987ea185c3148691198d01166cd81a70392011408494a5005a540c2459017168a18a42c2889f16a2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5d746e88d9b242a34da569c06b00c202943ce9013165a07bc78892e30c4e374252ac5430d2e672c274861732d64c2a4dfd099104e063a03fca5517ad01ae3f98061014a1e74809807f00d636fcbae8d3680d71adc56995f30a2e13b42cf859300c211f44df8661027a008c0dd9609144636fc0358d8b35de371a569c0610f3a404c35b8b3716862e045698f9f2eba34b2569cad30a8618b499a4b978b0a1a5a5c0c0610f3a404c7fc975d1a752d0e0308b370d6e37446cd97e115a52cde3ce901323c64b8a03fc06112ee21cc35b838d161a11f4af989bf0a2e19842768585085210ec41f8b37147e44b40308957208e0e3471f807f2726375259bc6b70a2e13b42cf859309d20e3409e8023147e06ecb048515354a01fe03090e51ef201fc8014ad995b243947d84b0d8d6e66e46cd4b0b9c4e5d747e247658f3a404c6d281f125c636b2035c1f108fa0f5c03587652d092b4e01386970a863b5cc1a84e894db44b46834a5582f23d2a51cc02707ee18a48e049e78c5a279a505c43b244d279e013929e814b02946da49cf8cc246624c0ca0b0c392576330895c895f189ca9d40a5814a12bc0228c79130258ec032937493030194cdb84ef0106283468c494ba9de024a490c23b06f51fce0228da8895f011405280612ece21cc6d495f308fa6a9c2c481510a3a10a433884a50722171450684ae867b0e8c7bc4175941a063c7ed41518b1255e2052c045014a0544b02817519ca0cf43a7ca3119fd0cf61c496050ace05e46828b41161905d60228151014a05d45a99605067a10f40bc83890ace484cd4b85eb941a2e6a21ecf930cc225dc506921310a623247cb880f104a1abc0c78f992332556c7a2433d9f060e242b38a0d1f7905d60228151014a2d4c0e485eb2c0a25dc50688531f2e4f0c041843b08d213bc1cc8f4482a30294022815102ea0cf421e817900ca2c0a295d12b13ce487a21ec0651462339a19eccf3169e28c20d3c3dd2e6252020bac17502a2029402281a700ca33a41c4856702f20cf48258ad3160e2d0466e433d941a34520d3cce3071218a42b3817919f22c2c15081ef34f25e340db8cfb19262014359955b00624a44669417582a2029409e804502ea4624999830704a6069c0328a3100ca2834cdb89131a19069e6718cf302f22c2c053939719f2203482381a682eb0724124852b3372338c2c4817519a2006c23499af251a024a0bad189060e273c67593c3010610ec277942682a3029402280612a0e05440ba8a3b1b4a1d3c7fa417580c2541c022817507120cf42b3843d0e9f198430e44af8b122214cdb855f09f910f65069000867b0e2403080450ace06265068daa82f30e249a5417580c2541c407880502ea006c7c499b709de485c1d5843b30661984b268b8082eb018400188731f123e948208f4a82a30294022817902ea054400d8469075613bccdb925307aa11a48958de100c2541c412813d0392336419e4151808a02940bc817500c2255c83a87e72a0e20943a78589231228ec183815102a6264c0c48d63336e234c2e4855f141a415c7b69815087a12ba3a7c38900c2541c412918914760c1c82690571f8e132c7e4417580c2541c407874f0fe6006c23481748fe70184a83880f0e9e255c83a8799206a2094124918914da0c1c9c58297166e0a6c3578b428e9f58d47c2417982f207242f5d9b90a5709248c4933327961d3c133869f0d1905e60bc801b08d23e240bac175075505e603089570fce541c41280690a5616248c48307132605440a98189110a0a5c82b99b70abe0a7c2e4852f112a1fcc0bc452b80c21e6481a9507104a04f47a185eb07aa462450683071f16415c2958f8c8bd74e141cb89131f1502962f58d030bd6248405280451aba252c51c8fe91302642c6224981b21626047db4a39870e66fc3148a3918aa08d45cb844314aa25ec15090e517352e5e4dd8b8894732e5c0f787a9101e42ec9718fec929701147c9990b1f0517ae49080a5008a35744a585eb1472318cbeb80e49473541c4028a393506371a51ccfcd156a3f122f5c95720ea541c4028a390bd6312a51cd9bf0bd63f341ef8b8c929724840228d5d129630f4c858c3692973e24d418fa4924324846818921014a01146ae813d1f2a37844a58c590586267c3d482a1104a2e8462b494b9bc201146ae894b0f52203c7f18ddf1fe1252e6f099bf1fe228e45cc4921814a01146ae8921027a541c4ab882520ea2f646f08c4b0bd62e84a838825336e13bc90f894b2cb60a8462f89b315f9252ea83880f12952e8635794e7060e415c6334921924232025c2c949333d2b4ecd685ea93cf13bc7914921814a01146ae899712ae203c412907515a637844f385eb1ac666dc277921f1296596c15089b9124207c45d1494b929607c49718dd492973ff44a58ba08bd766dc46984ef0a2e17acb5349e79bc2265c412813d170a33644f34de18d6618b48fc49e7932e20944078de12cb60a844f38fc89bc33f1c7ed8ddf83e24b8a66cc6af233e539c316830720ae3f5a5c2c3870ace44b47eb965b1fa92b4e6ae8f89170a358c7d582a115a626e25c2c997104a203c1c3912d336e13bc90b8083152e596c1508921170d2a5e7d8894b170905c635794e6814b01140b880a51b0a357454b8c2b18622dde330895e952f2a5c6699a8319b12a5e001887316ee) (q (ReplayFast.packedGroup 6 0x415c0f5834d0622095c40e883281630e44022806b1a9e063405885bf2be6145c96c984b1fc502c61c88075071e01ac6a78cc503da018c23e9aa7242657cc2b0880f0a3a1e743e4917d3096094c05841ed808a01ac6a7807507220634662838722fa1eccc2582530466388ca0f8c1d17150636022806b1a9e01d41c88077070e06340f680632be6145c96c912d070e45f41f38253173a263c8b68e3283db0e1c022806b1a9e072489681ed1f7d0636161841b2426179203bc635071e01dc662847f00c611f4d5392132be61e7440785190a3a1f24bb780b1b212074405880af0576063425683e488ff0e1c89683871c5611fc60e8b9088ff1ecc119917d04a6507a03bc7330a4257cc03b885d20f24ab497a88fb09a2128423f85650b7a163a2f2c80f2ee101de4078076872317941c8806300ea0e1c0358d4f2426203c03b984b07ce19c43a78dc28ce345f4129838716fe30744c78e1a8bcb01d41c885c980c60e1c0358d4f2426203c03b85c9337e18a450683e7217643945d845c980c60e1c506912d15b10e4603a804500d6353c1c8805b0ce217946f086810b911d3e31690ba8d030b0c8be87b33096094c1198c4703a205e4404924d171519c6022806b1a9e01d41c8805b070e01142648cdd337e18a485d8387189e2e4487290651fb600c4150978d1c5513261c38077101a411cb2d8d930c5243946d54391894a0e442f282a109921724316919f1b551796c258f848b93612c7e444c98dbe1d92252c7a9101e0e441508387225a01dc7c685671fb501de161977080eb01d403b806b1a9e05cec258c7c80ef129403a8c7500d6353c03b80bb18f501de0358d4f072601dcb0687b3269a08cc63f822b2e4626fc642407780d60e4c2778733176e583402f807702e5129603a8ad280ff12944024075808a01ac6a7807509923d649a6806300d20f9c6c48b210cc24dd403f44c9808a01ac6a78075099216ac9a6984b128e36f22dfd84b01763eda2d5d84b1b4913263f9806b1a9e1ecc11980bb00ea4d340319213141a203c412818f099236dc6d9822b1b711326031897b137616ac19984c88b570e240bc8dd1225e6332264ca591b3208ac6cf4327864e08dca348310894b214483c8399072e133426785e50b7e1584252858e872320ec3d9433388fa018c1c98003354e57cc4398391099101de3cc87c1000623243308443046a1a044bd807705420cca03ac04500ea2f6c031806b1a9e1eccc25823317be1ea44dd897b100a203c4128af10536694c0da818f03d22f9c31384af121666ec78884050a19106e0e481ed1b450f9e3d98233137501d6022806b1a9e106c0358d4f00ea612c6df407580d601d46a741ed8b560f9a03ac05b132e1e7440788250f9207b403a847d063e45f412980b1030a0cbea2a82cc83db0e242b38a0d031e44b46ea407580b61e643e08997101e000c4298d8122fa1ecc2208253046601dc03a8399039a07444bd832f0b92033c0f682bb06d9106ec258da522fa1ecc13d823300b6265c506897b100a203c4128dab053606d40c781e91b5a565c25795430d0a106a335c3871839190e81b839887cf0c7c8be866b0f650546abf86f1162d044e18f955922f902ee1c685ab25b2662c18f80bb02260042035c04500d604241f380ef0c86002c003815100ca1ea44078b8114766a9c1ea80650f3a43140e48e350582061c43680ff03d2048c02a99228c8701ac1f38109008a190c63c806518fa07c443696568c8728ec0308b370c850f9e084806b008a05441f380650ce22d4cd5383d5026e66dc27795e116a919c65188d0a8c873e7cc378ff887cf0114035810902a201941f3874f00ca04dc5188ce719ae0194cdb84ef243e2c0a1f3c04500d604240a88b53147666dc277813724262094407800f000e3e7c7b5921f2bc2559c0c783e733ee3fe20a8c15118f110f682d8daa82a328ec7e2410982a21fcc0358109098e320403287a9104a003cc3e86432726062a0a8cb0d021301ac0228109087a054468180650b1219449da8d1a887b054463c433d840e4b1a0a8c00f087a054403087a9104a203c896818f1fe10546d5383d508fa0184001887310be003c09b858902a26afc214843b0ce244b4277833c887b01843d48825101e003c89681db831e36b2084c06b008a31640ed810900ca003c21e81ef0f52203c3dc951f25c62c4a3dcc0650f52203c97193b519d910f6084800f19d2547c66a8b070b12331c28b84d10ace6a0444441db80d6011462c810900ca336401a87a9104a076ca8f8ddd0c520194c10884083b701943ce87b9000621cc3d4880f03de04240038f4b087a1624cdb84ef2bc20eac1ea843b03b610a266cc06b008a31640848065001e3364a8f862919c6331c50690e516e9338e9098825101e145c69f96631c12153c0c78f6499b3484c7a5843d336e13bc90b8b82887b2094407800f225a063c7cc4109826e04249658ce4821304dc00792cb00ca283421e81091f2d316662c8cd899bb44b47c64cd98016001c7ac94371f11316609b92cb1f0530f61ec80032d2a214c5d1c51725ba59d25d0c4ff14452e06636975d18f92d0e35b8031272215142cf84e9037663acacc837132a901ae0358c8095a7011463c40a5b1d613a2035c7f315a601ac03080a50006217c5a196851b7e0f6c5964b4380c21e748098b371b7e) (ReplayFast.packedGroup 6 0x257a0a3c661174d02c644c875880ff051c3d9823322fa094c05d822b087a01fc1c3912d00d6051c18f87b3017645f4022822b069a076c1198253099202c49a6987f2a561072211c2c31ac11076c8981d1101a411c8fb8dce83b700b431483eb03b61b84b2193792a1a0e8a1a6c387225a1ecc119917d04a602ec20e85671b5210f4058c34d1b3501fe11581470f6608cc8be825300d602ec02280b100fe108c21ed41f1731108e3d9823322fa094c211941f1641108e1c9941f09ee2cba03fc0bb008a368c3d98233027a0114399807e81631ecc119917d04a602ec35799b9083a36a421180b10f6608cc21e441d8d5e66e48be8263063e4d34c3f876b010655fc60481132a562124a8b872725e508ae0a3806b01760114115841d1b6a01ac2128d8b094b5bfc1c9441d817608ac3d982330e66368c212813d00ff360c6d596f3054201fa115d17d084a1ecc1198253017610746d484a5016336146d9822b1b720b0c05881d0894b0c7c3d98233084a45f4197841d084610f61a68d8b0456371a1a6cdc71ba219841a644238d5e11fc6c08d99087e4054b91897309de201c46b414b895e052cacb441d8d5e0c7c3b580832afe10743ac8403265d10768be82631812044c10c84ae865f5494d2b80bf065d0d8e314853d06c509d64c697fc83db41e447d41db805a41941f5838703266b8c2cd99a5156e176c1d141738846107498d407f80fe06e20a3cd4f02e6051c1c3912d00d610940ed80650f52203c412818f1789076e1c3912d03b607bc35b80451b5a243c21e41db80d610940228b24828f01ac0b98425028e01146a78387225a076c0328b4c83b73efc5bc8b8882e7362c13a81ed008a353c035817300ca1ea4412880f071a28340c7818a82e71adc0b981db164905ced4b817310a22e8a0edc38d2ac20e34896984f0f52209440781da84eb051c7b18045028e3eec0228d4f00ca01ac0a387a9101e209413a8a0d031e3fbc00188530f52231c7f489cf1fe109d64d084a501060a6c277897b127a60e20f6c5bd0c523c442de81ed1a9e09d40a383890ace16fc03285aa8b7f01942f545bd83da353c13a8065170616ae3d49a968a3b08cc25041ed828e01ac6cd86292a4a0fdc663848703da36d223fc6611f4909d613a8045028e01ac7c48389005a00441c485671f76450cce8837f08fd09d60358147008a364c314952507ee331c2438da303db1adc13a85432502164c2ec86be828f353c28e814703da162403285ab0ca20e1c8968a0d201516ae035858f80ca0e1ccdb96632a0e13bc28b880f242e1064506912d152d1066016920883db14741c38d4f028e162403281ed2b7e1944cdb972309de020c801862721c907b628e8d4f028e05d61c38065336e000ca8384ef101e20940418567225a063cb918fa6828f14740228d4f00d610640f68147070e05d402e8425225a163c161847fa2e608cc8d6932703de2e3a0bad507101e2094896817483db051c0f6805d0d5e556c23f858f9c56679c627447f884a0b0c8b98c4b0466679c99381ef166907b635784252a0e2094407955b03da063c5c84425870e407a20cc06b008a106402e8f89005a41945ed4419808a10640358425337e11fa212c3870849106635d83870c6a01ac022858f00ba106400d99e70f3633743d58e168b1f011403586af070e5e54212d01f084914766a787f30a3a12b60329507104a203c40299b709de163c04185ab1eee12b482645abadfe66da2c7c0652b7e5c8c6e3451d8fe6353c032851d24de15965068f768a3b1abccdc8f4b0d5e66e403299b7000613bc439808320823e92289c05d18551326a0f8b8c895b0c1c11782310466094c45e44a58d5e1daca7386d706361c9c60444a1854246a223fca0d03da2e3a212c1ed16f5106e001982c8833350461b41278a42049c46943e7842e68ea1f2c401002e4bf20f6d507352d05ce37291ca80ef588c5269a6880d701ac6a7807702e601dc0358d4f00ea03c463d8075026e01dc005800718ea50dc0f68c7680ef01140358d4f00ee0f9403185aa87cb01ac6a7807500ee03b4518917d04a6263c71a43919b0634ac8be934d225a094c6c48d8f0162483a03bc04500d6353c03a807701e20f94188c0631b4501de022806b1a9e01d4007800b000e04dc18880631b0650dc03b84c919b90c46035807507220c421f2c7a9104a203c07680f1001e2834bd9818f15dd0e46022806b1a9e01dc2e484a486231ea4412880f026e003c0f5912d031e3314d4341eb801e44b43d48a0d101e20940c78f4f0ace3df20c6c1f105821efa058d0992e4501d60358d4f016205cc0f580b100ea01140358d4f03da0e1c0c680bb14d906361888733031a017c1c882c311664264bb843918622198405d8bc3269a3402188c0bb19e107b6022806b1a9e0e1c0f68311070e44b468d43118e660634188834d8a420b0c46788ab126a1c1c1838a250ff50c462128423211507b618f917d0f6644b4129823319f60b0c29081d1235a203467c8a2521c907ae0f5806b1a9e612c0588d0a83d7011403a80b1070e01ac6a781eb03da18a418882c10f6642ec8728233235a347a188c62907d60e1c8be90bb21ca327437099890a2617fc9d6869d092d07b620c8cec83d70e1c0f58c7703de159c82d8c8283d72bfccdf8c76831b0b0c3d48b6f101e209414f92e303a2))) (q (ReplayFast.packedGroup 6 0x69ba4a3c38926b9083e6bc88ed041d24f6a1d891384a60162476c6311e211e9e162866c841f32046bc8631041e17d43d38063000623244a388ec919350a401986310712090c31294ff0d1a1a3c2ee95d928de1dea3d3c7a7119123b600090049193484c412880500c600cc31880e50cc64034b458efc8ff30ac463845cb8c3a2144b7290df07aa11e41cb85cb20851d1e1298715848608b2372c54501de5f8496c8b428d2b15149c884db25b253843a387588a53250c664420f8a524a4c3148413041e5a5c01987f929ca67440f1871521bd078e01987f90c5208040f1835f23220b7417882f70382090cc5e420f8c523c442948913041e23b400188c910e61b94330893d1bea66f434a493d8c525b9486f83eb08f223dca468c168d2b380c6fa83eb262624f4953843b0dc2380434a91788dcb104c3728df51bfa580c49e420f8a52244c10788ed8826017c0318bbd191a23b4650420f922614a431480031192083c330843f108a4a0c35880311c063804a4b876331a5083e4ab9047000621cc48985290c52083c4d2800310a621cc314948d2c0626844dd8e03184e5b9422091ba937718a49fd847921be37fa4d2cdfd1e6a397486f847927f5083e209820f0dca3232107c9a5048661fc117830706320a5c14d820f0381269694986291bfa2d8486f8ccb11da11e40258c21030a269249ec01d286d244e294893d321614a46bb893d12250c76183831c934339945fc866313a124f602f80632481244e2948629071255044ab9047048608bc18392d31af914a613b8528921f13fc50946718f9a19c2456c05b1a1102ce31380b2806f4f7c01b43ef851222b20a1c3ef028521a60b788688793185c1e448d78a0e274a361c4550d85234e3168ad48ac7158cd6a46e18c521b82463c44d2b9d0d062ee834088cf16a423348bd95366a221a8c57706a12266307997090ef17dcc7d48418d6a673a41dc01b14e920ce31389bc905f18ac4eb43c188a60f0240ec05f1775206e31890e08ff718b4c0947f98c564e0a3f9c66331911d96004948e8e5b5a749b7408186860202282c27d28090d8e317947280ff06bc03f434d9afe1cb43b28d4f0fe61ac4187858d00ca198c314802d069a11e41e983630a0a623c4ab47f39d720c3c33188bf1e6d1d96314802d01e21d943e0c6b10d0267341b1c53106c51d966ab86630eca196c7004765b54267443318d7b13e235f228ec3070a3a08b2396c5290e5a00cc31887650f4f1ac4af747659de2342c90999072cfd1d3e150967e8e5b14a4795469d80c62832338d9bd0c5219c4370853d0d3919c631492a70ce11a7634e8005229a486a34ec3eb33de498a2e6c6290dc22cfc91b83790e5914a62e685288cd3198c79d452998e618a403186690a523afa334c69d0d62018c5068f368b9b104c2e699bd0cd11736b4b80330c52104c2e68d4f0e9e151407790ef198e50bc1d0474f8e9e32e43a78efd061e5d3c6f8474f80ca1d943a786b50d621e9c6918c9f11c634823d3c065061e1e9c68c47b9858a25f23b2c0330c521d3c35887652426201441285da8ecb0194019830f2e9e278471e41f98c5207e239ec9e11efd1a761c686248d37562431480b332d629a424b45cd88261a6c34e454f81e21734b4b80330c52153a34dc033071a03c400886290a8a43bcd2d923d092e65accbf819702ce1a6c1d2469d81e21734b4b80330c521d3c2a7c6b10d3a1cf40fc838d01e200442a7853d0b421e123a7c38d2229153e30c854f003d01c62a29a5b00e11b962a2862934b6437c018920900e303bc0384669806618c4334469d8e5a49dc10499a28d0303c434045dba24e4b922cac61901e2165427385db331d1a062ca881a8ce3482490d85070a7a0aac24b4669a446486c29e950b08ea125c25a86790dc1153e078860d02fa1654cc74047871244d42a78cbb31be011c2bf98248ccb01fc77046498d5e01fc02280fd29ce133c183906a887b002c003843c8bd701fc6b245e580fe3baa2e4c71d0db102ee07880ba8b7f036c89c45bd9732695c62a459b8d6e4e442c98545342a2e822c7c3f1079901fe03f87f28acf13bcaa9444b800e112a279c589089720d490287a280d701ac03fc56700fd0e462c4882f284e244c6e7407f80fe36fa035c0451b061ccc035839103e2473c1eb97772ed2163c279885d10a222ec459916b24e218fc24f8669089621dc332406b80d601141c8859b0b7a695c0f88b2512fe6a5cbb4885111765204afe81a708765bcc9e18da68b7b01146c9459b808a2f6c1c8858faeee612c20e45679462612c264c0651a9d12bec199205336d12b629089fa883b50846a7439180fe01146d241758cc24df203fc07f02ea61f40ba807f0fe607ac47a422b9a9e07ae032899082eb01fc3f9817503d60e446a780ed22fa1ecc1298233001e44b4c89841d235a60bc115818a872301942c4865131ad07ae0ba807f026e003c3f98045095a353c076917d04a60e420bac07f03d6547c007912d02ea353c6b38d9f063e45f43d982c10a4a094c1198a29235a60bc6ce417583d61fcc03581750b1d07ae03f8137001e44b43f981eb1a9e1ecc1198f4b1ef2159c16191ad1eed0e461c88d2b17ae017c4c741eb826e01940f54257a32e095a21ecb492e2d0d360329042867b469c412422b867a1fe414d84ef33fa1924af041db80be) (q (ReplayFast.packedGroup 6 0x1b401c838900ea32d47738061061e1ea4412862525a61ad47724075806618c401c844926d251c4ac484792a1633dc03080590f52094c4029333347a11b40f4983d2682024a036c4c70d6e032c03a80450b4e09dc9c888ed01f603c4852958b279a43044da90ab091234944a297b92cd20ee41de857b0ad65fec10f806c81f7500403ac6b700ea57bc07d407580722294770803900ea3c72065ca71019623b407dc03901e2353c07d806101de1ea440786b7337219b207dccc300fe32d2065c607114a29c435b80cb0a8a00c498b93911196167c2c981bb2c12288c5a188cb0062151409583f101c2211c029847507de0872065c03914e2229407d80bb019503ee66180751969032e5388d4f00722294480874705be1adc030818712ee19944b788530a2e429c92284e90b0a164c277899313360c1c0b79623231208c4b74817904a6099c05583710f6a032c10d877f012214043ba843b026a03ec1cc8b50920337b403a8df88cdb3c745858ee08ccb19b433282c51e4122961c489008513039c1bc82892572229248fd9271aad241e330880a8e8f501c560924488df0c1c475442f8d6a18b4b1242e78f7e4ad4371420f8cc60c3c4674071830e0c3c2c687e8807310bc032805f05ce01c401c820f0e8e241c64497c508dd241e21780390a8a4b64a46881c8e8f1d1c35a842f00e20b9c316891f0072017ca468bb88e8f10bc02f82e700e200e4107838908de03bc018801100322f341078071085e017c01c838901de00c4008801917961b964df800088df32745dc8241058645ca217c07105ce10bc35a862d123e3262217c20f00e2072437286b70e8e1514077803108de4e4496c963b0b0a167c0dd9609120e2d0c1f8884708f210bc43880712c761872415c01529291d1e03882e719311b9603889ad01c90b9e372869505cd1b96107803900e21d1c57042e7841e00e437282e7041e0b04038963b0072039405d917304822072173c071041e00e43a3882b00be0b9c459482b81ca1d1e2098cf50dcb0b042f842e7858226fc415917280e301c417386958c5a24ba173c07100c600e410781c905ce11bc31b87471c7d11be35b854501de00c49c892d90b3e06ecb04846f0dca5a6a237c6b70ed611bc34a47478e8e263a436c86d124a262a34ac6b70d290b9e10789430cc20b9c80149bb838a59bc0e3469b84ce1c5226dc01d048654e4b8c868d0516502a038c4db00e218b435a891f0d35172e01880ef0a8a172c30f89ba80e301c41078039128618dc05949bb89da26ec27449d7a99e11c24e8c6610cc63dd2238c243291a11c4a66494796de4b8c492c29b33d118de16185f089b7083c01c8063130e0c1cae180708073083c01c807f197200e426d86078c5a251a26dc20f007201fc77d820f05cf484cc504257864a0b9c12b40b38cc6403a038c4132466250a01cc70d135a083c26d8071016618b431b860709b61c3403889ad0c5a00e2303c607191500e631b803889b71c3449286291972083c63e81f109b642649718c84924b01c4358962480733264459820f0392104c1c482c101ca458c48a805f007203c457f802722622eda386c0630dc3639c072407180e218b4314820f0dc21c3426d8cb92132201c10781f1036e0a849718d1e8e1b343c65b8d0d35322492370c62d0dc21c344a188458cc63bf2386c06301ca198c8079a7b20191b863149a99128519c6c63861c80e304e40384607858228a226dc9ad116504e635a962480e301c409c820f0392104c26d867113e21a6a26dc3890a8a03bc0189a5b2dca437ccb584972a160e9430384db02320bd416d836f06e61deca7f868b0d1a460c85c469b882662444a146718e1a19c43318d111a42417465f407180e266f435a841314aa66f435a854300161a6c1e940718dc21514018920921be104c03846e188262114c4886e0908b04e410789f1108a26b63318d1c908b19c4107470d993a326c6458c9f05860a8433186e28ce30b0407288b300be4264413915d031e2f2a09cc845027219c435a891f041e104c91988a920a2250c64a8c9b2c82322a338c139108a104c338854501de696c86f996b092e183c303804b2fc21e12338c4132466250c64a8c9d1936325c6458c9f0e1a1d8c4d64139908a19c420986b5262e083ccde92331286284c64b8c8f056204e2338c413041e07243389233108a1b864a18c6c8ce3151407780311996696c86f8cc7092e181c26d811924ee0bd416d837332e662f21e4c6710dc20f244eb90a0908b104c9198a2513a2083c16088451453083c0e4841301ca22cc3df8065213200e40788841004e5b8c5829265196d211616086b50a86018c4229213266a203c4cf98cd24ca36fa512c9d1082648cc10780e51427072420980650072284c0788840942766f435a800b14a921160319213104a284c422900123ee3bd2509cf7723ee3b224e8c20f058227441c4820f0392104c91988b322c600e40788027226227ee37180e500be694a4f8c0631321274610782c113a1275e25a85cc93a3083c4e8889100c6402c5238efa93a3274410749d3a2c600024e8c41313a627440318cf51a4227bc65f49d3800242644138ac49123347c58a8891197927464e9990b13a1274ec858ef693a3401c5a08ba8937b117c1d149bb89de161482188a908f240d49c383cc934b15fc0dd49a18882) (ReplayFast.packedGroup 6 0x175cbdc44e787a600e431888ed073250ecc1381e30bea094c23c88c900b2390471d865f130910462d4856287a3130cd2d90df2dca21e4a728411091226921dcd4e1034a0d843844399b3a21ad42a1862d007200cca72977526d241fcac4887911321042044c03307a603c404440fb861e03ea1cac05b1321087e2f8923280db00cc31898b528e100e6036839500721cb43e6828d05ba0e6c217845708aa114c09c82df026a0e6410f81570eee332465c83b90586224464e43b9adc61efc9938acf0cde344a01cc395007233da1cac06d072a0f441dc872d05ba37c40228e510c0e3bf21dcc3b907a30e54036807f07a61cb414682dd073611541cc83d11c7e0b044c885f300c23a621e8c42f051a114c22a839b0f9a1cb403f815707a228fc6f1442f851a1f34c24801707da211c86a8489062d0f461e88607345224aa1e8c07f0ad63ab21e4c63d0a0e42a446b85310a7a0efc30c89bd018d0ee601c8ee0872b01b41ca83b90f9a0a3409c8f3907371f341468457026a114cc2486fd11a669841cd87e287730e5401c842f1fad0e5603683d30e5a1f341468457026a04e416e839487331e941e443959cbe3cec1e28dfe85bb1f34c2480ef05ba187c9c885e309d10b7601880ef0729055e31e85072bc60fa40634139a6d251c4244943e826b160ca2d40fb9396415a065c3072459022623280ca80eb18c40028135294d01b603680070072022467b80750272326203ac08900da001c01c8cf728023474ce88d1b19720014162807519920ee44c48cad0cbe344c23294a722e663a41198531235a0f4203ac06d33a2022407a8007007233dca008d1d1972336c002863100ea16a49b795ef08761ac42a798271a32342c24482a112b26614cc7865f1a262c442ef987f27a901d63188d1b058a03d401c8cf7294e50ec241848904be01d43588d19054246b49bf823303d208bc0f2832106ea0b72044c06d33a2001c002803901123b8477d80fb1be204e6261861f08ca0e645e040fb80723b84a008efd01ea0f140ab8e50811301b4003808907a604e407d861f0c5211945e084e7073316742c88007000a0e62273ce351476378a07dc00733a200142618e3f147e529c6f18483091203ea09cc06d000a001c04483d30272187c3188465178237fc2c8859d073315140dd96092b9a5b8400f84830b1d04e6036808907a6130c69b40cb8b524dbcc1395810912032a044c06d07a6022400382c101ea001409c86071a9e055e2d4936f08725604244998f0bbe186429884e708ca507209cc1c928020e241cc936f2f6245cc4cb918318d102261e9806d02ae001ca0080f533a200148078f390c6204e475585a926de57bc3589827201612243a7998f0f52022402d8c6682af01b41e980f5075a0b142bc83c502ae11944a84157800e00140ab8e5f0b524dbca53985109121ac4cc78f370112283402d8c2282af001c00285950cbe609c241848901f6609c24484831d4201d43588ea93252055c5064595800e001407288eb12b2016c1838d4f0b524dbcaf7816b0d620224632457980da001c1e99401000a3cec318940101ea609c23c8483091224f407d8eac87a700e46d443d1800e00141e883d3339a562424486b1350a67ac65744c3800e00142a28395b4b65b9486f84890ac616a44d295cc81f716a49b780cbb31e177ca0e86190a62139a03adac70a62130c9e4861880db032c03a806d072a3bf475c85791be2227c07d4579997215e407886071ca115e665c82c101ea693c77d83c5314245cc4cb8e51182616a49b78439011a1224cc743c580c20c3c4d14395819601d40368395190203bc07884c7073235e4c3e84c70c0e23d21cccf3b1d5a15ac7204395872a0f141cc8c98878b33241608331004e1fd43c843b999920b041878987053262ac4109a4f02f2404c68d87f525c50e561c485db077235e433285a908ca0cc434b8031004e0e5471f8b3934f20a8431286b11c790e56018936f087616a416090a52b020f14244859509ce663c2bc857b2b2a0e541178853060e209c14c46658cca19b41cc8de28cdb01841878957208e415c1989a4f006238fa332c2c10c0e0cc40138bb5168d181e030830f130d0ee678383b91ce216a423283310d2e009c7bc8b7303de416c8bf86b11eed0ee61dc83991c1d176e79d85db1d5a16a41988697004e403c5bc8bae8bb715ac1cc8e408ad701843ce901312ae411cbae93931ff61dd48064449852e0fbe82389348773018418789871346264c5cb8f08873300c4198416f88ca45fa07dc0ef0661032e07d8075098e61f406540fb990201b403a80fb0c62032cc5984c711ea04e6030830f1346374207dc0cb01e203ec72b9827026b50ec23c891281f7131c97780330c6201843cc895720a2411c8bf86b10bb5032e019833080eb01b401c8075019603c40778d4f01f6324cc4898231c0d03ee67b80611fb20c3c4c38d70819703ec01c80cb00ea33dc01c8c4b00b604d2065c0391dc2032c07dc039071200440188e26819700e467b803900da01d41c480cb0c5a1ad48908a548197032c6a790ed004e3f5c1628f1d01f62e3209ac9911e3903ee8ae92331229032e0308fd9061e268c4c38f2080eb01d403688a501e2353c6ae80cb0c6204e2065c039098e5f946d687a9104a2e4c96940758072131c45297e5114a00cc8768d4f0c62)))) (q (q (ReplayFast.packedGroup 6 0x87c570415784ae0b1413b8629071243fc4df917311d222cc11982b1264e07a40ab8cc707ee145c33a4157a2e608cc99381ef235a2eaa045c03700fa095c04598a502ae0b14371829b037e0b7478e41bf80326342045c07d04ae022c0abc037314a09dcc6e408b858a1b8c03e808b037e095c31a8156837f18a401b802d04c228448c04157869a35c2045c0371e821dd448f407d837e01f40ab808b126200dc0169891294a122ca81901735ca061c174c59d08ca5beca4681e3097a11da045c15700fa06fc045818704db6244498415780fa0b0c0df826d137e061c8b98233048622cc1588309264e6a640ab42b1908a3b82136c07d058606fc0458ae1006e00b49199173294a122ca81901735ca11942ce81e32df60ba406e94c2811701f41618037037e022c919973f22e6122c21c8233011217ccc8391aa82af07c46d2408b926201f601b828d1bfe00dc0df82c500fa62940c398dd02ae022c23795c2830f00dc016848b0872061a045c037314a0b14475830723120ac4136808b1ae10ac616288eb098e09b435882b11afe0c3cbf742b18fde2f520f5c2c50dc647344b8415780fa00dcc5281571e0e512478e408b891610e4044407d858a00dc0df838903d60e3c03e808b314a034c6bb82b1220a23ac183822f1ae20ba601b802d091610e4a818ac3152a5bea045c07d03d600dc0df828d0116034e798865f1e75022e1c782c50dc60a6c4758307006e00b41c4822f046235dc158801104da034c00f808b2a063c72069c6b1006e695cad58375068a4fbc36b407d83d60b1401b81bf2dee01f4c5296f7058a23ac183861d26be0ba45b180150aba35da03ec03711d61b8c1838325051a0b7c13686b1071e22a4460861d10e221444598807006e00b404c8389045e08cc1958399056210fc3fc9123358a004433f806500be171c00f8087011601f455980d315010e667948eb7238e2d82195c61d10e2214401b8d7705621fe4d2b805f18450ba6428952f00be307c9548c20851b18c4c8b41eb858a00dc0df815705d20a340f5801d3542078c7448b9311d50ba601b9233314a122c21c8f3103c65de20abc2c5037e00dc1c482e9314a19a46b68157310609b2174c413037e00dc919828d082648ccc52948d05bb6864611428d837e0b1401b98a503d609b40abc15701e20f22136c91f0dc507aec528f06837f09b40df81391a5e0b0c0f585f100fe349a0f5ce3b0cc224c20dfc07f058602ec09c89bf22e606fc0f58e8905ba22ec42988b305d20a347e28b8d034f07cc0d342e9806e0e2414682b1220a3b82146cedf04822d6462441eba2e60a3412181eb1ca10a3645981eb125906fe16181bf05190b768ae824316b2303a146c1391eb204e405d8e8922e601fc77082411896017443641bf858624c48b9807f037e45741218c1300be26420dfc66100fe02ec7508f73037e3bd2136c037314a35e212bc4dd006d040e16088cf0f7e187437188ab0faa404c08181d1069e09b412b41e3806e00b42459849085e405cad9859d0d41055e01b8a1f0c7a02241e48919000e0eec1df92610fae43742da81570bfa11a458e41bf80ca21b20c3c435202e4c8c227859d2b9a1a842989884827300dc2459798811300dc04494a4819f4fb40a84089806e00b4245901735ca10d4537859d2df612f4ae685310a020f341fa857d0d424c8c05a404d81e200dc01687c0807311048d288f2806f022401b83d308220b7401880ef0a8a00e431492931996130cd2d96e5158657340dd83a52b3601340e240378112033c077803110820f4c01c854528b6104416e80ff2b720cc42b18243006e2b0c26181bf0b2206ec30f8a8909d2582436b8514819f0f4c20882dd006203bc2a280390c620f42044c3d3349e033c1e9808902721cb465641398112033c1958cac8113022406783d3007204e4146845719923264c55886c8273033c04480391a36332464c90e3078634743dc85f11a2502260678089195a033c1e988ed02720e6401c81e30c620e2468d8c991a3a0b144be81871a2504e63e681390519061e87f88c8819f0f4c01c80cf0e5a1f3414682dd08ae115409c8135030e397c7568de31d42197c4d4418787a6033c16e87cd051a04e422b8135073601843d48825030e0c3c8688298830f403c51f8f3a819f0f4c01c83890786033c2a280ef006210440c340cf819e0f4cd2783c300720ba419580ff04863a8472f8ead3296197c4c4432b87a600e42d4936f08ca03c421c9581291a1224cc785df08ee530c30c960330fe08bc298950d073d0ba606783d3349e0f0c01c86310066078c04485f5119239c47568ea10562197c07284df3591033e1e99a4f078600e41c4813d019e15140778031030f158cadc80111586164426181bb0c3e18c49ee960909d203fc7d484c531821452067c03907a60f0c09e84e701fe090c12082330a86033c0c38e3f147e37fa0c3c061061e0f144c38c251e660ac422295b912462d9a067c4e705be0f0c72080cf201d03fe116822f06b21604cb440cf947e0b140c38061027a0f0c1e980390a9e094c02c89a3075e25bc3ce8479060e429c86290a5045e4d7c05580ff0b3a2b041218037184e0ba4a658ac7019e0cac564454f84620c1c4d1454389ce3c1c51f8f788a7b0f342ce8a3c87870f4c01c8a710b4e50049e690a52b1663e486084770786) (q (ReplayFast.packedGroup 6 0x3ec7b280711c1257149e9407180ca0b0403841098096042431881428457198c94f4143804e061c94f4109806e274c7b3404b8d2a012c1158cc72a4a145c2a58479064a46fca928cc7092e050c4178ef502123cc2192c325069b00dc77543258456042411595250096331c2a58037092e050c4178f24828718a41c490e5028509b6220876c845701ec6c581370b12009c1c4822b04da1624192904b027a00dc75c8efb0c923bd2192c1370b12009c1c482b904db3be4d239131182508ae03f8589004e0e24115904b04da3cdc27b938b054221fcb448f2a84db01fc09b826d05d2020c89884ef184609de220942684db20d427780831e6108ae31897a107122392067c0371e4901ee01b8db4809700dc0258cc72a4a009c31483f7142d012e025807b006e04f40678589028a446471f8df11c6a13dc15093aa819f019409e80371dd6446471788e31fe101ee764804d1eee383c7bc91111ed5013601b8f62809700dc025807f1d9201fc6f881451dd5012e0258661009a04f401b807b02e20ae404183071e4a37fc79c84ef2f5d0226067808280f7179c7f4404d85723c1a025c61d027a00dc15c92130f1900de02680ef0a8a00dc016807b0096122c47c9503079a187c1a884e88097012c6d4407b809636a40268545006e00b424590170a7a540a025c0890096072403d413980be2f42044c037005a013407788410a8a012c1c481c90272022203dc089006e00b402680ef108215141c48193226a637c8ad82f505b60dcc1af8357019244e403d848701d502260448d4f00ca1b820c3c6631ef504e60c9913531be456c095804305b60d7c89c404b806e01342a2802d01de2104025813908260224c6e85cb00ca0cac6a7404b806e00b402680ef0712061cb5081870456104c783804d0a8a00dc016947104da332c86480bf0095061e1158413006e00b402680ef1082151409c81870656353c01b804d0a8a106404498dd04ee22a449a9051208e2194192432bb1be456c17a94bb05b50c9675f8f2f332e2da2184c2b522b509de026854501de42a448f426d809a03bc2a28037005a18c4a38936929c6123c309950d0afe637c45b422b809a5f840c3cf070273629401b4089806e00b402680ef108215141c486b7228604e496c9ac709d213bc2cd80891d12061c115826d04ee5a6cb04811d056a36941d88b2484ef09dc136c22b071200dc016804d01de21048a181390a8a1adcd6384e90b36022496c8e89030e13bc92285930a02288cc2e83cd07aa0fc426080c504a60e5c4259013171a0f3c0e882c31f9108ae02680ef0112151435b9ac7027235c20c3cf5d1e023d5403f8ec3220e44146158b6d00ba2e12044c04d01de00dc2a286b709d2166c09c9143005a21041c4818704560c241929107220a5a6cb518287278253340448661028e3fd480099912005022601b804d01de0e2419291050a8a1adc274802d31d6166c184969b0aee0f3405f8231060e441c11592d9108209b4467808884db09b40c34325861208ac03f8187009a03bc01b802d2286210413b8b571de23be4cc88efa861308ac0c3804d01de00dc01685450d6e13a427792450b26450c2808a2330ba0f341ea83f1097e130425c80c5320a094c9988661028e0f3c7fa422b830e0e2402680ef006e00b42a286b709d2166c27792450b0a6b1c09c914306120c94883969b2d4615dc14393c1079a533423c82e90456190c2134325861200dc026854501de1adcd639143030e13a4277802d108209dc75c8f3916c63cdca828f2a861300dc026854501de1adcd638187005a13a427792450b261404511985d079a0f5425f84b9320a4cc4174c6611e61061e02680ef006e151435b84e90b3649142c292d90272450c0168389030e0ba488381e32d365a8c2bb93c1079a11c423c9a7d20850ba601b804d0a8a03bc35b9ac709d2166c16ecf07058f01fc7644187871201340778037005a151435b84e90b3649142c98585358e4b648a188410a02288cc2e83cd07e212fc25c99051e0e01fc76491071ef2078cd3e8187185e65ec7b441878f4622cc84c999f030e2dc213bc037009a03bc2a286b709d2166cd63802d10825a6ccf6812d07ea04641e6819f016e0b6c179805684db172c02642578886686a115d2bb308901361c4804d0c5a550210fc47916d5078e0328a18830f110c57b415780be642a03ec8b321320b1c970891b0e0d013603e8157009a38fc0f18187043d078e16085f11fae078c16080bb30ea2644044c065145d01360ab807d0112061c11582770eea01346f998911c86286a026c07d02ae022411581870eea0b040268ee50d923f6a026c07d02ae0224115827701660134160915d04d9013603e8157011208ac13b80b3009908ae71f81871fae0b048ae82c11322017c62f85f3182902260ab807d0112095c1158d3a83c748cc570404d87ee0b04314803711661efc8b181e91a9e32cc02689fa8113055c03e8037005a0b742459503202e6b942ce84392df610ec25e81e30112573423b8a85010a5c447218b3a85bb01f469d807d02ae08ae7eb82c1045648cc4c4426d8582039402f8c15122a2bf2115c0bb0455087e01b802d09165294a81901735ca0ba20abc07d006e0a3479c408bb4322f3a03ec157011601f413b825704d9055e0458037314a37fa045c07d04ae022c0ab82c504ee) (ReplayFast.packedGroup 6 0x4b2c00881c903e25d740da8233008e017c220817511e665142c28dcd1a7a321cc0f91d921e5011e5db8be9179e4cb4023851706550ac60138389006e0134965913102060c9401b92cb006a187415887a900be16f2158c2b10f510b1e081804d00960b1c01b92cb004e0e2475698f71266161c898886f11e6301a163c03700963a3a081c037009a4b2c0138389206600e4026807f006e4b2c01383892262040c02f8bd2820700dc2f2807f01ca19843c58392809b0b1c1738039009a00541978027291a0b74081432fa92a274216ec38905ba018c02f8ae107310b761c48d91220252541c88ae105ba3832081c1af006e0cbc7b380ed0cc62b84704404d858e0b9c01c8103073e0ec41d2804c8763356401383892262500c0268ed70762018c6c383f72e2e31d21d8c027071244c4a018d87198e549428b84792896635470a912713150e7e163818702060b1c1cf83b1074b0e946c38cc72a4a145c23c944b1b210ec601b9a1918590e7e1738103006e0b1c01c8389280636146c3893520ea18a466383f712da145c7c0807d1c29040e16382e70072040c0c3861d009a0ec41cf921327a6011c23c8ce1177e017cc3643b1809a0e24a01839f806e22ac809839f1d9a58cc5b291c8820700e417382c7009a0e240c388ab0c3a404c08180e5074b017c5eb4103a8060e7c6f58ecb0a4a484c081439faeba34aa1cccbbf226a2fb2163c2e70072012c0138389058e00548be948d292a004412980ed0722017c1cc8661002a202c7074399931e22f21c8cc31120e2fb2197c027006e0e248198ec485cf012c73842dd8886651210cd573046100e601b839125960b9c0138389043218b489880cf21762f5402f8038843300dc1c892cb05ce009c1c482dd22620e6406782191aea331ca92851708f22f5402f944b1afd086601b92cb22fa0c7c6ba8629198e0fdca928ddd065e17fc8a686550cb208648fe4399804e0e2401b92cb2262033c1cc8bd500be1104ca28d7e807300e46bf4399819e009c1c48037259644c43d98011046600541cc861f016235cc48f8c23088243ec75c40b1863e45f43d981132b5651543b780b0873300dc1c490e51ae6247cc16982b100e236c0dc8ebd2aee3aea1c8cf0705cf01ec6c582e710f2359201cc66300710b9e17386632bde0e443578dd2872318c4bd08dce85cf009c1c48037259644c4173805f17c50b9e4d08be28073161c2208039251e3e8a0fcccc7181a1bd40fc42dd8096353a158c06300be2f0a13bd2a323d5095e4cc92b5133d08ae31897a0821313dc20d404b809636a207ec8cf061e3f02065c37b04be53ca025c07b0096162400b83ed00ca04f401380fd0a92233486a852b2256187c27786610876133c44088831112237c4378827085211e41e685172736032cd7787d90a961804084810fb1f2208a084c10901661eacc48410980fe1d7c9368efa819748cc80182c30196415a07eda650b12005ccdf83ed00ca04f4013854921aa14ac89584ef0cd20ba421d84cf1e563ce4d77888310de10a423c83cd0fb24e6c2a581511bfe443479b40fb87da0ea498985d7002e009c1c482e7291a11cc89f8487342a0374087404b81fa012c01b8389021203f407d858900960e241739a7d291a3dcc12b8c3281fb03ec2c4804b006e08ac9659a57314a0b743318661072201ac1588ef5182603f413b406b80d6374a1c8c2e90cd2308c75c844107210b7601b92cb34ae162403287a308822f8a115c0fb0096629416e822b14710b76c52802704564a7c3168d6d0b1201941d688350c3a410c3d185c520f2127c268855f0bda0b7449a90471d8e3dbcb2d84fc85bb3b242af88ab202624d4823975d1bb613f2115c2dd030d03ee025838901f608ac173d8f9220908ae07d804b045600dcb5583250bca3c92115c63104990426965910481f700dc038c20f2d55012e0259293071203ec2c4807104560514084862d2176279c3319121291a0e647229a4717ed0426025801500e208acc7280fb02120e7c1d28037002a63942c48065027a0b9ca4686372016691c63342e78cc60a6c1738b6f201d0e9614d80370b1204f4c6e82e7291a3cdcd238c22873f63941cf898505361b8c1618c84873f162403287a308820e6ea468c2285cf020c2b381708457012c0848071045618b41c490bb030e012c08480fb00e2279c115c22b1e0d09b64138ae6845718dc7bc407181f6012c11580710c5a009c94f82e7246501c60139a7d00e108ae07d8109009608ac8258065291a09b463142e7a09616241c490e5291a4004d238c62845769f4783801505ce0b0c7bc40fb809a03ec115439993ae4f4a07dc62d071242ec01b80fb064b198c7f940fb806e4b2c30e942101f508ae084804b064a00dc792822b0be10c9601b8d03006e083c4c2422ba8a63c92107c6611fd1042643c804a81f7009c01b838922623152038c62d253d012e038804b004e03ec084862d11f904260389aa900e2012c0848d6b1a3a03ec2c48065041e5b64663420f9afe484c4078dd925c607c46e241439e4e2b946fd4109809601c407d8631004e08ac6e940fbb55200dc7f94071806e012c73581091d9201c407d818713cd03ee07d8cc119be083c67040fb80e201940c38a391ef60c3c07d815330da22cc7b580a921324d6478340fb8fca24ca038c065006e3d9c66a8f030cc6))) (q (q (ReplayFast.packedGroup 6 0x327212bc171014e01b41c480e500ca017c6e187eb05826384008801b17cd05c605382c3122a029c161841300721fac5cf4113899a10ac28b8112814f029c79c80a702e200cc318806d314a02cc12b89cd1a35095e8cf900a82e3029c4a198a51909044e23c90a0814f029c018802d006601ac13b80a7005a00cc29480a7005a00cc6648661014e00c4019841300c637fc1d789a3123e0c1c08940a79af218c4053817104ae198c3309005049a347212bc0a700da01ac318929f1a9e039402f98a5190e2edc2c3801b11963bb46364171814e1c32089c0371e62044c0b840a79af201b420980bd0c62029c12b89cd314a342a12bc0a70c620e248728dc0814f18c412b806b082600e40fb82710542029cb46937f060e222445d88dd056a4b3496299a32c360f543b0822526d250441b8851723f62412138c63100da467c6e7426b899a10ac277843b074508163318bae80db01b403f806b075a081413882791bb20e4c27881ef0cc6161ccf989150c3a0b4c82882bb05820adc83c96df24324cb414f829104d60d542f7852f232a225213cc41300722cc2138c2c3176a01fc20980390dca2cca102cd8f00da0b0c209803900fe061c48a8b7280db02dc036862900d600dc1c4820504e200b401883931ae6439413bc2770cd2187213bd0792426333c66689f3191909c605b806d04e219a4314806b082600e430e929f20f2353c90986291afa35fc639932d12d6145c29283f3304a34a2138c205016e01b40358ddd257a0e4a102c0b71e0d066e031810f894e410a05bc06d1b16066cc73819b00d608ac0198629082600e494f861d1a9e484c10280b7021e017c5e3410f8c3a41e4470810e840b22cc403862904e2088413081e904120814c5c81b5046662ea138c0330c3a41e43148c87190a161c4b58eed07aa1e1c63f8c6d049266320cdc06b045637746e740b78442098405b828c80db01b46bc40dd80ca541a036c06b033608ac2098039314a095c03686610cc618c41c4827101ba03ea138c62535321abc7fb40dd80c60372036c4130c3a41e4909806d0a2e4cb407d410f8c3a00cc318911b0882043a12bc41300722cb20cdc41300726294035819b04ae336c019863100c627840c382b91eed095e019863108264a7c30e88b31a9e41e4909880719ae471c03682330a2e1ecc9968ce08337104c01c8b72821f2f2415c8bcc81bb1ea44d980030f32201445c829f10a61edc06e40fb99060ae464340dd83ee0f748e39481007e18fc138881504f1033e189934480d701ac1a640bd8c520e247a094f91bba2802035c03700d602f403f832512fd01ae01b80cf1e4a018c01b806a819f033c0198631006e2784072832505723fba05ec4130072013205bc1930811022619280e480d76294681404d806e2e62025c7a9104a55ac4bd40479b5200e601c804d0112005c1c480b7007201341f683a92626175c02380170096009c1c4806b119a005c1d68a35195a5234161806304ae301a05bd13501f5022601c804d07da0ea498985d7002e009c1c4806b01f60fb41d493130bae005c013948d021e00dc89f847308ea146c1e6406ba92a5234035404d8072012c026866b1a9d013604480470072005c1f6804b004e0e2405e8d4f00220e9caf0889d087a10ec2eb804d09de040c23985eb2c6602dcc488845016662c40cd9126816f072416f84ef116603748f5882700be145c1e6848f30ba02dcac7857b055e694c9638a9117e902f66a780bd002e0fb4331854921aa13bc2f598911a3a403c0319aaa817b072400b83ed004e00dc1c4861d20f2435489584ef099a145c1e684750c1e1204afc87af051102260258089007219ac01c801707da009c02381c90096022486a912b0bae233401b8549028617941928389017a5684026843d04ee11ca0cdc02707da1424ac7985d03360f3406493ed30fe5c44a4497ea84ef005c1f690d5119a568421e8037337e179419288b311d64264183827700be073c2358c1084ef009c00b838907da435446695a1087a44ac026843b0f961e8c23c8585079a1f640cd816930fe522205ec0370a92050c05e4175a7e6040e1e395f8817b66fc466912b11d60c1c118822f04f6447494b821d1135022601b8e8e808f00e4023808907da4c4c21d83a909de243400b8027017a017c06e949505d1037613b87ca817b0fb4486839a811300e42a4804b1a9e00e433580470096353c081817500be01a401c801707da009c01b838905be0ac400883a72bc2175c04482af123e143c50a857b079a02f45488dfe81130fb41c48017004e0ac400895e1074e175c21d85092bf2617406e83cd08e6145c0448fa31afd0ac600b99bf07da435489584ef05123cac79b8f39221a37fa144c01707da009c2848381097a0a220bada650071040e0258d4f008e00e400b8027071269940088bd507da578427783a70bae03b40139253087a0ba421d96330c3a47ac41a88710a2e16141e68479329211d487a8605288e333a023c047007101ae239804d8c2e12f4afc4047806e69947924039806e01349658027071240cc1588037009a4b2c16381030072011c331806b1089011e0138389006e4b2c8988047004e05d402f84410c3a651488d86291b8905d65ef8be9198e145c4fa4047808e2f4c02f8441328a35aa023c8b32132201c30e921320f221c431a8389006e) (ReplayFast.packedGroup 6 0x3de429081b5237a54b20aed9db287a187c130822d046608c41839459054603b40ae816306320dcc21b837b09421a24a2f88491eed02161309459045a08c4015823b010a0c841b894bb285a0d6c28a90d6810b0984116823102ba058ca128085086d18062f28043026e3dea2f2c043000e5b14818842e867b0cf414c457f90a65192289c0650a2512de310943c873722a4c8c88ea86e709848c69425096e179217bd7150afd093618082f7264901c66c181451a5d010ec5283730c86010c0a7839b1d1e180412680711b451806130802b0c5644cca2c863c8737010c1b986431b3634dc6a797211b51010e6da83730086460415a8d4f2e8a366c6e986011ba10dce6da8373029e09846cd8dd31a6e148c1cd8da90b0e4cb4ba4887f00be40d45f189fd2666004c6c58dc724ea2cb21cdcd3715b60a8c6e84373873618d2021d74504c200ac310913328b2445c190837106e60d5ca16819f0086435a321c26100565c14118943d28b218ac31ec32106e20dcca16835b230d18d6130802b230a064cb8a80c1096e124430785f90bfe033c06b98248c031484b1045f387b648ba2dfc25d0b7d17b606b8013009d179e1eb83d91715179601580c12b6e03ac91893248bc71834309855107410ace17c822511260acc14591e68bb7122c2b195b3163917560129a948b9b10ecaaf45cb802e1adc28392612bc20fec1ff9255023e14fc37c893b34721d5a2e3c261045a44cc18d802b017650049e680ef152a4caa1c8c0ef07211716a0090310b0502f651580bc8b7b00cc31894fd051653fa2d9c0bf3349166e00b98808b2b146c232824c8b1f00dc23343518c620e241f69a5121190276016848b202e540cb6d933f013a0d4443b9081073a170a2c0d87f2876609cced825f298e63a41bd83f52a65063e809818e8aff17e42d740cf819e05b22bcc25308f20da22b5c01b2e5e4db22b3c5d50b5d158e1f6921f3092610a2a7d8492412153c90d455f9406563440d983a8a9f65b44458ccb140617322a5c479109a62822a4c3ad08cd151e35882210a5115161c680ef205914be86a84b9157514aea008adf0b05088628382570ed245fc1e088c7044214bc1a4452984ae14a42954543a31a509429ec4b727e914c603195f32bfe410a0adc0f10b52056a13bc2572b1a557422a82770b22063427f83fd074514ae1d685070d621da429583c12bc2231cd08852f8b3a18642be80b488cf03c42d4843926de560424c99a70bfe119c3c2452b8a0e1ac4d0790a9078245fc2ce85590ae602d2294c0ef0a0e683c85483c1118e167429a86188a3700ac8998261287a08b4a2c84650c560c841b88373285a0d6c11282510a2b035ca12450fa972123a285d9db094d09feae0824908ba4ccc13f94408a1310dc85295812982126227ec23b045913d615a82cf05aa1bbc8b944f1ae661c02273c1a1020e1244259805687370984a2c822d22660e6ca5d82cb06420dec0c9828528490e6ea1e862b04c25164116913305465c141cd932506420a0c1b8835b00860892262c065000e13ca261c5852115129e91e862b0195127e8998261063660dc604448fab6a628a243c735138911c6162979288df40c4235cc5300160984899822d27c6516406080c50636094424699c3106e672221ec0ff2b5609441188373064110be005826122664f8c060986902ba0d6cc974427803611a4929824912964cca20dd3f501411066096853b31bd10469f0955d08131b0c33b849888030dbc1bb826728b10da602d836887e317e4b6485b287cb269c8c7897487a71ab438d84f487a3532c38143cf8fee30a21cdd185091a0e6a1e6c48527e90f2e21a90a50b4a13ea1ddc3d707750f261ec83bb915640741da92df26610e961d283ba878b18ac78841518d6e491427581510d7e1764b6943c38b5213ac276856f0ab217fc21c43bf95da13b21ddc5a9032666949b743b18a8e456a1d7c4ef0b0a4a621d2c38d0b52218c9b7404380460f8ca89812d00866ac42a8439f91e2614c23c843b26350e6e0148193255e456a1ccc2b535450e4631786b5005e0b5c2a399e487030ad4ce94369819a4e3c3ce434d88aa4f32197c5090a16563c174c7e106d10b9e07885a9341d0b763138017080220fc1f2849b0e3e6b0a163c0072d8a434a12bc4550782095a138c27123110ac64448aa0851b162c02e865084f3115400b9aef07960eaa13bc6c30cee4f02138c45d2b820924b54869284d7187483c8523268e5e3a12bc67927c1088628388c70fc506363f09acb086905c61ec93f10c3901f61ed9694807303940368413007218b4019806300fa3202089c2a318e901f6130822123025d0415a828311b223aa036c0a700fe01f4059807d02e2029c03f806d00d6044c031818d000a00b4b538d2309de278ca4c418d80be547c8328be68227000c4448873031a001493196a7087613bc089418d87d6482490d851708f209aa03ec0a700fe104c01c82c300fa198c5da8bae80fb029c0b8807f00da01ac4a1807d03de4b8c072880f00be41e40c68005005a00c4b5384ef25d6526464f418daa3e48248328517265a2fa203ec06b014e250c036817107d618a4209803901ca017c0c6802d00622c04292807c831b4964a1b4171814e01fc0b880b30cc60b0c5da807f082600e45d74171814e05c412b802d006203940318d0f031a)) (q (ReplayFast.packedGroup 6 0x12840328dc72666081c12e98cd18ca06e47bb4115808627f405d8d4f04c208c4183822d04661284032811535b2373a08ac26104620c6c183822d28b2010c1c69117017600ac8b48251284a4cacce199b1030a0ad408a92870fd110be33080b6856735940a08dd30cc602da12ed05304b905060a08da900860acc35b85a7279a42942468261046208b418d868930150ace02182b301e23594263802b04c208c41169459060e08cc190942d03d206d440190471ba24b4cc3e42b38086165432141418282359489982610a390976130939e828305047ea8043006e0acc077825d0d6e169c9e690a52b02123452d861314c90ace02194010a3505061598da900861ac401b85a70b8a50049e68f3d214a5604077848d14b6184c28084772f7240440a085c68567359412e9233016d097628d8043b14a010a107c06b1ea5049e015820303be049cd3a825d04a1049e165810d0b7e0dea03bc20f1f75010e6da812704c201dc0218207045a08cc8998307054635942508dd4824f01dc021812704c208b41199133060e0acc103c42f040d0ace76a824d89423eaa093c261008601dc8be8521024e0acc1308d65045a08cc89983071e820932159c49f01e5049e29080770086049c159442f84c250f430f9133063651641518f410ed618d2159c2b304c245f46a784b7222e44cc18d8c09060e11aca2f82b5053241bc412858920f210bc266446b84c211aa159c2611aca08b41199133060e3d04212824d840e12847fb89ed1755081e130913306363024126943d0c3e51647a0876b10921b5c1599324824f010c03b8127226609842908d65045a08cc183917d09423544103814508de127c69c446f80863d0489999db15ba098425b911708d74ccc00f42079e8244ccced8add04c208b41198f6d13da2dd424f8adb1c21049e7a0913333b62b7413084b7222e4ccca1e861f06365164151876b0c6a007a03bc077024e0a8c6b28207016e112e7eb86612005081e02182a3026e11bc7bc412780ee04dc021826122fa049c1038d4f08a2112c6c0445188fe3e22225c61d10e241e42258d92840f11bc7a54127826e010c130913306360c1c8be9459005635942288d4f024e080c0ef82b5040e23ac0f6da7d1eb1049e7a08521026e0984116823303da12444f68b6d028e049a0f6c521000e0984116823303da27b40a388fe83db0984a1e861f045a08cc899831b060e3d042508207056a4c940f68ff6840f081c14c41ed845a08cca2c81e928620be4cab81b50db2201427781ec88a335940219133063609848be94591e8211ac2378451098669d410188a68987148409b8261045a08cc24889ed16e5124609b8f6a80ef010c13084b7045a08cc899831b22fa51641518f410056445c8b49425018a4cac0d084790986124430b84b30c9201dc2678f8d1db211fc05b44cf8bca359203bc26100865164899831b096e08b488b9169284a45f4015932b0342031426184910c2e12cc324971531b250f430f85b10eae46e4258860100ee00ac130917d22660c1c11684b7222e516418d9169284a4cac0d080c5092212cc2588d4f13fa0e8c12884ef338666c415a84cf0b123e220a3c14716491806021826128b244cc18d84b7045a445c8b494250c92180431e46498056080c02b93e703bd18f6021826122fa00ac116945922d244cc18d932b00ef0984021822d003e08ec03b82cb049a4c9417c98be8c030984899830728b208b44fe83a304a213bcce199b111f60ad483644c38546130c7d6802b04c2010c1169459096e445c8b480c5090a11e4a1298d9287a187c119913306360c1c1518f411aca18f430087511ff25af45d686350942373a31ec2a31e8235940158261045a516425b911722d2031423c82332f7a17966e196bd1661130e0158261008608b4a2c84b7222e45a40628485284a6364a1e861f0986179431e86010b0a44cc1838648899f41b4267464994b26ae4994463d8bca130c130822d28b250f4119883b04a2296476a99c333620ad48d545e580560984021822d28b212dc88b9169018a1214a1298d922fa44cc18d932b287a187c1518f410bca18042cb87510fc218d431e837b0476007a31ec2cb0e524c9417c86d68bcb130c1308043045a51648998233060e3d0439c97bd04a2670ccd882b51daa365c59191c71006411c14c44c380560984021822d28b212dc88b9169018a121423c942531b250f430f84c31e8235942f28521005609841169459096e445c8b480c508f208ccbde879f02c517960158261045a516425b911722d203142428479284a6364a1e861f0bca130e26186008c6b00ac10181df2ba669aa300c4370eae460cc5345e58a4200ac130822d28b212dc88b9169018a121423c917d22660c6c9959425034250f439c958f04a20de4ce199b12b060ad4a7499fc84bb00ac12e9ab48a2b1bac46f88aa8897001cb40858914150576291861d23d621740ae442f89de020cb798d82873725646d541b9888259f20b1c1b5315206e205bc261005644cc116830704660e6a021cdb5314a010a042c1c9016e3d7a021c08511a2010a042cd9b02c6010c6e9858b010a198c032844a810b02146d44163810a010c6d48dd30cc61f3c939415d89de4d0caf04085808604dc6b285e50c023d2c042842f04c208b4119823128b20a8c09b802b02ba0c84a1681e91ce2) (ReplayFast.packedGroup 6 0x66ec7f815383ce2444a9a813b0c1e15d4ccc4071807207d46a7819b0c5e1acc0a9919f22fe01c20fac2751a6d066e26383ad2ece02f46979a2d2e9902f605e8dd083136b24001415380c208aa01cc0391ac9032e2d480ca809b1f9c823804c827f03c4846411191ee4bb4d1b40ad8ee602b201cc0391b35032e35883bf2531029e283908080eb115c9b684370bf215aa039c38b0c561894aae93e10932231c1fc86770d961952035cae3019500e601c8c80809b41d40424039806618c403a81c9009a00e40398da900d6029c03189290f52000c4028825305a4b94277829b121604448064085861e162ca968153053101ce01c804d00e600cc318803700ea083c0428f590223161c331819a810b00cc31883891ebe0214031912f0e7900e602680751ba600e46d4405783ee04fa026c037009a015c0c48db480af00dc0fc8cc7041630341fb90850222042c02b94fb14824aaa0c4c04d00e601d46c580330c6250eca53825308f2374c59683690c6200cca538489287602e401b92cb17c606246a7930d00c205142c581f51a6d054e1c0815283eb332c442851707410626a1d825904be18c401994a7347e24241bd861307e622641048c41332904fe02d8188809b01cc01b8075009a36d401b8075027e0aac0fa8234855701d409f86310066529c24484832876096412f85bd00d20acc6e385811a9e05141558d36856718c401994a70912120ca1d825904be3dec7b985811ce2627c70782abb30e2b8c30c9acb0d7a0dea09fc037027e362c0fad2cb02f22f8a09fcd8b1b7e65f46e9404d806e04fc02681f5055631549b38fe883eb00dc333970f1ec607d47f142ab8c6200cc159413f965a04fc15593671b8d0aaea1d82530c6200cca53847906d22f8a11acc3326ce3dca09fd43b04a618c401994a708f20da4333813f00c2362cc448d4f046a373c4849a3f30c2184ca868899188508d60558c5b03eb07dc1ee861d116622a44288807114258f209fca0f1ba503ee5d3936715f501ce039813f006650dc00d9223243617fc28b8631006e03ec24b888f055601b42778fbb099a2224c0c8002827f01cc09f40398cc600e209fc075006618c40e48da9014e018c01c866313c25f9c6eb4073806618c401b984900e60fac911921b0a9e157c53c84890ae61554376917e80e701d43188073119a18c42de813f2b6608d40fa42b3a87615e4a534235806618c463180792876529c066896f04a611e4c6241f58c6216f45d3813f87121154c1d90710d9a4502039c631119a56cc0398be28157197c634407380b608d459680cd13061ea44b7897b088e201441287c3214e0a7414f81b500e607a40fa99a3347a0ad4129829901560d3c09f836c850b197c5d7425d805e440212ac01b3219094600d98808313033467e41638b5a614c12a816a81f700cc31880372446486c26b87dc80eb01d46b240879e9604dc7ca407580ea021c6cd40bd8a4a1e9a043c00f29f2001c01b9a4100da021c7ac8087006e001cd208cdb001e53e4a1d825f151e1e5c318808721ca00dc0039a41017a03b407d8564817b03cc0d69266810f003ca7c806d0c62021c63c800f29f201b4a8f863121ca021cd32800b073602f46a787b30466058c40288030f52411c02d8bdb084e112c7ea92291a8d02f60308188810f002cc2494a701b20fa4d2840759aca366c3188033010e50eca5383cf090601d405e919f2b66692406c835107d21fec9b48539156256ac1178307049a579c14b881f1a164144ccb8afe849b6b24115ca0d1b9d01d66408d9b0066021c1988631079e097452b903f0c6200cca53943b298e093412f8a8f0f2e08ac12880751a6e05146a7425da876096412f83cf151e4c3401983310c62007cb11837b28c200cc12e833080eb34ac03a8e7084bb353c03a8d3684a300dc6a480751a610936a1d825904be2a3c318944506f654dc1fa9acb01a908aea1d825904be18c401994a7330e2b8cd31837b09520c543ad41b980b65f2a07dc0611ce1021e6cd808701f606e463c40fb8c62467c0198389037236ac506805b0022006c5ed40879b3600dc399808718ea31ec11580fa810f366c04382a10572373a043c047006618c412689d900660e24030943b0022353c12c801f0f660c7cb118087094e0594251816a849b0ae40238037049a09440318d831b4608ac6d54251941a26cc6e0424d806e2c84593822b165d02c68cf97e70d5e45f405881dd20c9081e02d8a0c837307246f080a6828301742229870824f02ec6a74115aeb642a2062c2a3016f010c01b8d9b02820acc06280b7008603c46a7806501de04541308231288a0c1c54c945f056a0cf208ac04301e209841189459045a0c6c09340b78086031407780f1056600ac1308231045a0c6c9958285016e4ccc07583730c22601a05bc2b31e82010c062826101de03c4015823106364cac1168a95022a35940a08d4f00ca02dc3309a7d12ca3fd208ac007006e0eac1d384ff0982103a062c14108260acc06281150826010c130822d046608c418380371daa02dc126820708a103161308231063608b4a2c8043071a445c05d80370056080c99281b922d2509499584e7018906e61c684252ac20984118831b1e8202ec015849f02a24cac2c987511abe5534345411582820acc6b28115085e010c05d8d4f04c208c4183822d0466))))) (q (q (q (ReplayFast.packedGroup 6 0x5bc04480f10d763d645c683c90cbe1bdc01f8fc48113457c37b8b8d0bce0f6c7aa407981763f64034c6b102dd010607882e72152094428b8c4b00b61e7480e83b50dee2e341ed8fc48077010401c806300e2015c01d808900c61e7480e847d357e039433180b32fce066a01dd213100a1ecc11981b51b6a018c072806308fa1e743e4917d04a602bc09e898d354e0ccc939803b01622dca020c069008236a203ac4f10e0901ce8e28dae8083015c01c804101ca016c03980790c3a19341d68c5500ea3d8a03cc05b071601e489783ad0c3a1bec3268be700ea363a03cc05b07160eb430e885d0f761bec326815328c601e2039cb99071601cc897861d0df62cc2039c61d0df62cc4bf38b2105d62ca2020c0710072015c039805b00820eb409283ad01f60e2c89780d1024e59ac0fccdc703ef197c6e941278156318c6338c3318d261fc28586fb07b22fc441290870e824b4a07dc28515f659ac5d34041807201c4020805680f3317c03a8f6e808301cc02d83ad00f203ec0208125ae1e59ac62a40fbb5163fd4b358c5a8083016c093823332fe08bc171804101f618bc356871d316d03ee633900f26ce197c8014041846608bc18383db03ee1becd4f85211072209445c87bd28261c3c14c92d30c7e010414f82bf024a09cca9e40d1875a01d40558c63172a319a01fc05b03ee0f6c093916b0466215442d997f045e1edc82888a1208e0b8c183803f0082665c320829901a215b414f8237102e433c3d8883d057e1c4a03cc28501f501ce35d83ad00f207e4b87807317321b3c7b141f980060e2c0f0da9f031501e66da800307161aecd4f81e100f2518c7fc41e1973e0a140019783046a2dca034c05700d201c20a9c1f707b600fc04d916a82770f3c395851e824f5af48e381f707b6026cb68406980d236a203cc79d203a469c45c81f880d30e2c35794630a3d015e034805700f201c468c8cf70cb6198c05d8d1c80d3078434e803903c201c402b813d024e484c80686633419015e6408057007201e4034869d00c6054a034cfd51f7607247ac82a71719015e09d806900ae0a84038813d03c2018c909897b1372267c4a1882504de198c330904d06960c9a0f0c0791b5104ee02b80790d3a6064506405780e20e1c02b801b04ba00e403c8fd51fde474c71e405780e200e403c82b3057208ac138987f33b6015c031847d0f3a2a8c80e8fef357e474c8059a590276094c12f836906f62fcc91e8c5c827718bc11895dd03c20c6471b82092861015e7de8c4d00b6015c7e3850b052604ea138c2711f9e271c80342b9971e2e6c4e38bb285672eac8be825305260da4632429388fa3f52138cfbd18ae3fac23e8110845731944c184431fa901e603880390a9201e2103c3d908724dbc23c843b263901e603c820719065fb466d88971a05081e6e7822b00f200e4103829331125fb4138970f11650a4e03c8d8a840f0a4c10381c9054e2834155c05b18a90a9e1ec82a12d5e0b9427b971f0e5e54240fb8853109e146441388b5209a0b248fb4207b112081a149ca0d04b3016c619422b80e20896112985918510896614985308b623c42d69623063e41dc3bf890480f3320401c83ad00e208ac2088dcf044a0a841d6807500f2012a112cdcf00720eb403880750542089411597ed015622ca103c20715f108d642f888917de2e9a115d85308ae30a2112c05b115d083e295854680af0f6c02b420baece225a0fcc3db03ee4ab41ed86410d82408c6f740bd992605146694071990202f403880391a9e00bc0308a0d0416373c358800b03f22cb2105cdb51a6e05146c540bd9902353c03880050016018450680bd3102373a05ec07100c228340178dcf2fce36d405e8d3683eb10541d9419b975e6a6c7bd415588fa5d9c43999b70b1213bc2149703354d054e7ea8f77353a2eaa09dd7551c5102965d283d91ee101c6038976b1a9d01c66408d4f014a01c401c830f2ece4ce4412904d027618bc0a981551b6a2cb46e786cf0a52362a09dc039014a0c3c99c882505320ad403881e703ca586c12f813b02a7471430e413b83d200e499c8805036a08cc117832106ea0894072838b061e4ce4412904d2ece0eb432f8dc7165a08ac0c5807321fe1b3cd4f8d84814b374c038c071190101f6653805d178501c66a7807d00e200e403097672672217c0a9861f1b6a03bc53081f50a2e029492285fd32aa06ec1b896090275054e0cd8db5072203bc0a98825056a47dc14c83070415066e5308db480fb01f403881271d1d01f601c806112ae1f4c03e862f1ba211c469b407d807201c499c8825100a4b94150807d00c2066c1838231045e096411981b503d2079410586b334b2091c30e9a111b9e01dc0a3919f03f1082e30e8dcf0d5e467cd08927d0ed601dc0a381f9987a362a0cdd339104a2014bb3885f0532066c15a81e703ca586c12f81e9036a08cca21837b06025ce428b81f5918a36a203ec07d0d666844a008db480fb018499c882500fa20140cd8307045e08c4119825f036a56bc1538f3d3305066e0308dd1134634da03ec97b052626e2038c03900e2353cbb3885f00fa18bc0aa8dd1357e36a203ec07d060e4ce4412880525ca0a840cd82cb05ae0b44117823104b20dec1a28dcf0d5e49f203ed339104a018414c904d056a066c317862b1ba214846df807d1659) (q (ReplayFast.packedGroup 6 0x44fc1d5439ba912522c1d5439799a2339c3388b08870766d4ac74381875643541ff84fa842b162c4e2414b842a052c8814287850e58021bec29b08910dce5ff85db070e44d40d09361202d0db628b965e8113160cc40808886a36b641a8436b867a103a044c6b7069a160c044997686a31abc283988124c243540778583227e12e455d847334721f5c30986d50ab21c64207434f980e2fc489a8bc686970d0486586d4867b183c2b885b50fad0cce22a94a8864f0074c40431d800e5002143c28735a10c4602f800285c70b8c21a42e993865192050c41b097a0282026c04d12ad0b9680e901322f65c6a171c44f08350b5e1428ba680af015c71d42d1aef23dca164c73f09a10afe4a98fe085730b041c1419faae60dec0cf82a68567357440e8e888563506c354940b0c2a39eca5042ab86d605b40b2878f0acd075eab981d6854f508c29e913883af075c11640af8f3a255c8099047015d0a863bd868c815f073418e8296808302bc0208bbe82c70c7c0b14219a8f60862149c1930052045a139c26d353d09c63ce9013128d09be30782e884bb198447f424d83e60f6c24e42478d6618342d1878924f508d63f988ef10c906e627d99f480fb06e403e422b8c1e12341e5422580ba4dd2110d2cf045908260668c392d09080e18c819502d9079e455893520ea4074b7a41e1901e209491d41d7846208e418c837a813b00dc04e419b8d6a08820c4c01d09c105d630783d282df40c457a4155804217b2036c1af00d9054e07683a4827f3cb401c40c5818a00e205bc0b7007104ee01b92ca826b06bc01c4043808600e2094c48d0b85049e2eb83bc824b161c001810f111221cc0028a0b08590456a0383b8820b6124d2485c10d85040e189943281f7197c17540dd88fa0da205dc65f02e102c601183c72c8902b601183308157095c1c686b10a0e1da431288c70782573405a857d06fa578a052c61108ed010602e8ca2807f00fc02d804080d717f40d640578cbe3902025c52721664b4a01cc0391ac901060558c62807726b467b403999020104052803900ae00ec6c5806b00c600949098965104a2014025406b80d6018406e406ba34e2094402838d004a01ac3179121016101ae8d38825100a0094035862b0dee02c2035c00310a6217c6c58a0d1faa1ac47e28fd707ae5a54aef83970a2e389c2779304808302ec052803900760104310862f00d6018c7dd8063004a04dc898981880d7000c42f8102808302ec0528041007600e40359377004a469c001967f10be214c14d81030d5a676c07d82470159040e6d48db5357e3742035c0bb014a010401c803b004a040c83c92132672353cced987f00d63eecb7994f11c4d040e40288252cfe5a2ccc183331b5503eed2c802503ca281c0f3404b9b7e012c315968a814b02ec0208039075a59ac07d858f3592029207dcbe30716016c0018a0d2f0636d40f08dbe8177015c6c540af80c2016c5fd4041808200e402b803b015e362c07d80bb1b8d03ee030806301bb353c54f9818817702ec54f8d4f1b5210fc33097da8177000c4398be31b5211f447b40af808200e402b83ad08ce362c05780a580062834bc1804b9b9e1bdc6df40418082012c188807701c9012e01c8057008236a41998d8a8083015c01d8039009636d4020813d07160094052805b01ba02ec135927322622f8a06ecf7301ba318a05dc0bb01ba5de2020c041044902ee61480aa8097015c01d80390176012c0308e8e809703ec02580e52e1e660c79e8fe281f7000cbc18f6281bb04dc2ea40bb817602960019a9f0716283405285b88177009403080bb066204dc73840bb80b601844aa40a580065e0c6c540898a06169c09a8a51121d01c6001807080af320401c80a5011200ec082801700ae02ec6a78977354e23741ea80dd21aa13bc6e78dbf145a374206ec50721aa0f54d5340d181e20cc2052c03b0112029405dc387027d029601c80891b52083c57a824c8137037430e4089990200e401d80891b6a018c00b81551a9e04140529aef01360294d778017004a6a9c1ea90d5002e0e1c0ba40a580c6000c13a97230cd638ea044c0891901026e234824927821a3a044c03b011236a400b8ae8811300e401d8089002e434c6d1801721a6606405240898136368c04d82ab013600ec0448039004a005c19883870176185c1ff93f30206578204dc0891b5200e40948c29013502ee001885f01ca005c01280772e1e10cc226845309f64fcc2d190a520ee21ac23c848f22d60c541ea82032455022601d808901762abc7dd40bb807200ec05780a5800622248d38825100a005c01283ad014a2d7c31797e701635a2c6d540af80c2353a052c3ad000622240388b5f1b59022601c80893592469c04d970f0c39026e00180e52466012c1509a9f1b9e5f9c6e8408980720e1c6da8da903126a7ca7c8dd080e3217c15840578c5e1e02020c6af027500fe68e865f1a2500ee640805700e200e401d8041007d01e623e85308083010405d80f100c61e7480e8799206a11f435895f3354e145c27685852086198c0c387c50dee0292020c47d00c603c408a403f80ae00ec038803900f2010405d86b101e200fc0b7808900b6026c358838d075a3d645c68c4b07b20f2491986f733b643fc999824908163f1420681d714f502263588b8d187a3d6201fc0410d62) (ReplayFast.packedGroup 6 0x5eb46c488972c26122c60d8c7e825301ec01380af0252022a0b1c55d1b1504a66c58be31b9e13dcc2398932c25009e057808b006e0074a5494b5004e10ec54a82330252049e1dc8be2811752346d480af006e022c093807b02c612940578bd700be03942f886630586364434a8d8e82c75eb41c98d8880f701ec0574127811602bc1c481c9024e369c5f0805f04e203946e586630c5a42ec6e6408b82c6022c6d4866111660c445f297d517ad0786c27805f069d022e6d480af003a058c1c486611016022c0188011095e6864bd24163815e00dc21741278486011c01b801d074e6b6c1de9164815f02bc0df947f055a0cd4a1940af815e366a058d3cd0b4e1adc788958109521d7409397b90eae1be437840af815e373a056c015015902be05780b103c2058c00a91df040e36240338137048d081e0b180152f6a081c27b813720760cc40118bcf308e31b2103c0b11b15058e0b197b5040e13dcb0387ed2c26145c00184792e262bc45958b192f76016c2f88b1b06122bfa103c0b117ae362469598f92c060f742f8805b00ba0ad463a8d43323a638c171987f03ae04bc3f041638162199c1038d8b09ee04dc3f6961302c6000c23c8d4f2e2601745784207840e13dcb09961108f2197cb898b32840f5ed45eb8d911a56267432f92212caa265c4c48d430a2e0c2463a41e1815e02c4103821f002a477c6c48be1056e07844cb942118fe5f7481d42b7afbe091e0568d34843f081c05780b10716087c123912d07d60c748ef840c848f02bc05881c9048e2f746c28db3164e0e7c6a4805d07b9091e1fb83e8843f02bc103821f1b6a02bc0588833048e090cc7c822d045e104412999692d8e07040f481cd101e362c20e8be2848f362459583e51b95087e058821f1b0a36cc5938db10c9a090c0f9880f2c9d087e0e483f71b8d081e05780b1040e0a441198247043e199c2068db4843f02bc33380b1043d091e15b843b086a10dc23c8585048e36442228be8856f25d46e94291a82a0054116822f290a651c0e34207815e02c4103843b086a10dc23c8585048e079c9e68bdd088a3612123c99d0cbe1d8c4d3885d126622a44558ae1060e45ac1db88b12146228c8098231045e15843a18253046617bc0e882d30cfa0b0c15b82910c7614b443386c4840f02bc0588667040e091c1c5912d081a0fae6dc8d85164e0f9632698a0848f199c10fc1c907d236d2103c0b10cce079c4ce865f0ec625d41f2885d126622ac57082330b0a22c48519013045a08bc9bd90a52b0219ec129830708ee11e40e887450b7645ac1db82c30bde1584255884283cf199c6c88dbb17d22ccc0b89465040e0834bdd88528163373c1998dc703ce131c19994a908a652d48dc8233089a10ec4ba821f10fa5ed46e983eb084e4fcc19994a9003a34dc0588dd1048e0e02213d4b5047208fca5484532f7a09bc07984270431087ea54843b296a08cc4ba833308a646e46e983eb17c6087c02e8d4e843f0e2ca54843b296a08cc0f3887d12ea5ed46e98be3152a615410f83b9965a248c64043b19662248c642421f965a36fc69b81f3154600a410f8a9283cf0ccc0f38dc6862f113418b838083cf52a4a5a8233087625d46da801d0112374a057c0af076200546d581e7292a37220f3c15717c9076e5eb97d317bd02be21f80af03b6364c5ec8d8100be0ee20edcda908b61984459892906222f5a057c43f0762076c6c98bd900be00540f38d9935b60a6c05741e78cc2005427989a91a8a19ac69641db887e0ec46d48447070e005433081e7095e26040ed834e887f366c1d8843f1b5211ac00a8661101622cc30e887106222f741c68bd712ba10ca21fc43f1b51109e0958426887f0ec421f84479b8e00541219adb0d0e136ca4392d4887f0e1c00a843e8797111c5f043b187620f2c6cd445b92522f5c6c4805f07b90f2e6d48be308ce017c5bb43b18796366c22d846f1b462f6c6d383dd0be2613c02d82b505820b0c7448c791a5e0ec46d6446f88b611ae5f1846780be0f746e3444795e2254c5eb43cb8796090c2238dc71b36116e6d48b2d12a6362a224caf116425e8c59444478486371c6cd8da9003a0e1c21fc661135218744c0894d08672f3c5db97c7205910be6d1815717b910a6121822d045e057c12d901709ba5aa4a07415f845a08bc1ac826704fa689a094c037202e122c5a28bff0252057c99f4263863e23c42d6917d095214241318904884f007410884d30c35109617f81c08837197c49843f7848608bc11698f9280210441fb9a71299e5fe2208c4110b1d105629d87e0882316a49b785b308711036419831d0d6e169c04493cd2b0212a409386bf2f710fa62d383e887ef4294121822d045e03fcb54825b28f90fa69e69581024e0fa21f5c5ad33390fa635b85a721825ee425487570df218ca1eec24307a60a6c0e081e92e8e08b21e9c2432ad2239a057c0af2e31062600e8188815f07a4057418984866b6c0c4948728de0ab21e7c6b7006e43541d587df227e12e455d80ef08e64cdcbdc43cb831208ba1e0c5cd27990ef61de92a4877f14fc27243bd86f24b5c4dd43b9ae02249a09cc1391d110ece13e8266841b355432f8d4c81cf2bf44cb8b14804f009c00a984907da158c90f9ac3346a15ec10680e6874f18a400e87fd07d667fc9319ac3090211d498543a58902))) (q (ReplayFast.packedGroup 6 0xa04152994680f714dc356806904860a44a5a822d0346096cc71987f31760a9438e86d903821434b7782f30c1e0f42034c243052208bcc7c86b10bea5004034996906ee0dd4b6387732bd61b5c3258222808f371c0238027005a01ec00a81c302c501ee0238027005a0e2c265807b010637746e88931137e214c45d8dbf034e2cb2041c047004e00b41c584cb02ea07dc30e89310f522f9c02d8c8480f7011c013802d00f603646c5407b805a011c0fb80270716132c4988dd0808f00b40138083015a00540238be11b32372cb4182b71b662644358807b00ba3532023c083008e02b400a80b2808f011c04180ad002a0e3c01680270d6202c403d80bb1b42367c1f0865f119d02ee01680ad0106011c1c780270d62005403d80b11ba20b0c0ab8be912fa2f42056c083008e00b401380ad17c236646e596831b6617d423281291a9902b60238083071e00b401380ad0d5e147c0588db501762f646cf8d4502535084c5040bb805a5a0c6e840ad815a368420d8d9e815b00b405681292d0636ec05d8b268253376405d8b30815b00b41c784c703ce197c0ab80ac81f700b4b418be71662370c4568c848107371c023802d004e03ec0a5838f1b362f8c6df97a30106214c10882631a9e25dc64040fb9b8e011c0168027071644bc1c780fb04c62f8c6a78b2d028236fa07dc02d0107366c6e980fb1b7d011e0238083005a009c5eb8d811b1e5a0c6c285f508ca2a0c6a14083805a009c00e80830165049e1d88be6816700b46cd8db504e63742023c0471b8d022e1878214808f049c6c5802d004e0a4411f8015011650541bd94bb338a08cc0a586ad295a52a4059804707361c0c21d871b09f605a46e98db51a9e197c49a89730b160c3c2438354824f00b401381c91b1604a4a5494b5087608cc0934175aa0605d404e8341033905d601b94a509ba540cd7295cb08ee185c06340d9951e0074c2480d882af00b401385f508ca055cc5089312842625a0abc02d004e17d4232817526ea055c02e805b196105d632f900e82af00b401385f508ca0724174937513120174ca58b4b002a1512056c02d02e226244988afd084603bc05640b3a96a08fc11c94a9089a007404599c528f61d64d6080b2825352d411f82392952114c22686ad2ab6007409481570682022c0ba837b030213ea06cc0d92b1e559a0e1d8492256487c1f6856307060a220d1c22d34e2096c123419da96a08fca54844d0456075cac784fb054a52f436e41298d5a52a4226801d065e04a415285c882d316940ce831902d1060601087e1034655cc0644157a95211341a08175296a08fc11c94ad003a088420782a521aa67141bd86d129761c0a059d58f0701020e00e8089015501eecba80f10785011e00a808b0d6249842838089062e0d042ce86d50fae14fcb1b402d9b5252340238027005a06040418b650c6e2f9c0599a18808f00b40238027055a18dc6e84047804e00b4023808300f62f646d08d8100be11043319945043e365203dc02d008e01ec00a83dd00be30cc5ef831115e102be5eb8d8718ea0934590407ba92a00b2023c181005b36a4a46802700f60e2401b8047015e00b45f08d891b662cac02f844130e2000c6de88730c52055c8728dcc82af198cbc5402d80f602bc02381c302ae18a4013838921ca198401b8bd717ba2fa49d087870c3a018c1ea9079176e00b44b541c382ae2f5c5ef84d915e102be03d8027015e2f8402f827116ca372a057c01d02ae198401388b304da2d945f3407b9b8e01ec33081c3015e0a1c0ed81e1002a0864013428783b6009c1e59723002a09b40a58be683b7076c22181db00be1984143895f2f0a36c2143c1db00be19844af8d84838701ec0e1815717b1087e0d78d9730e21ae426380271016621c14341c3804e070c5f181e1002a08660a5805f105a37420f0c05f0006362c2bf8b2c8387070c00a81e10886017c00188532e0e362a0f0c38d098e19845eb99dd101610ca0e1c1c300be000c429844928ca362a0e1c21f17ad01ee6e3866100f602bed0c8bd880f701ec0578443038502be0578bdc8387198400e838726d6202c45981e1000501ee00e8387004e1ac40e1988124c2141c078843b21aa12e42398abb0bba1f5c36d86d511ae0a6c37990e500f6351411a8da080f7009c1c3801d24c2141c86a84b915761f5c23988d70d62177436a86f321ca10ecc4084c70cc2086442c886f00f6017c21688f50b1a374a109c2a5042607021a5c35f2c39088635681c7044226ea188c3d912ca05cc4b14309b1024984283874d01e211841b590d485cb4074172839923950ab6356862730a25252143c7a3075e557a123c375044657aa108c0150421020e1218083050e63e4121933d09c65594b0042218e3a630a10fc661004e1ac410f93752e465f4c4a9861d1266019484c882718062bcc42888b1002a273c9598c0a843f0e3407889c100c6254c5e3910515f5086600e80270d624984283852f05c1070e00e98810d624984283956301de44fc86a921722920d441a587d70e321562094c1290472670c0e14211a82a022c094c129040f08fc10c41298442071a057c661003a0e1c257880b13020d3a045c211253501ee333923324c210ecc4080f100f6019409c407b81e210b4603858d18d1009ea4681c9015e022c2148037004e01ec0948be11b92) (q (ReplayFast.packedGroup 6 0x63e48ef8243002a08b4117841106b20c84b63833b03825284346844f2782080458f4057804e0086010803fa226091a010c021033a015c01f82391aca019c5888b99006e04145c18b732f2e2e7c4198a3f1759019e01f8021018a08e405c98ab033a015c1238d6500ce032c0ad8037147e3eb451888331b7d056ec558f95071628c451f8607141a3f8c7f8888d15dd032e0108d650472031401f819d00ae02e4033815131560e2c0658f632f2e3f8c51f8a0d1fe244bc6db40cb8042359411c80c5007e067402b80b900ce05446c597971b7e20cc51f8dd080cf05446818bc719b600dc67497971a1620cc55c40578042320401f8061033a091c11c8d65018a28c459680610b16221428b865f0716371c6df80b902a2331c5f18d8b1b360a34105818a807f03146bc8239004235941268179007e019c02b8c07195a0e546f1406796222bec1ca8b3880af0e2c0a8805719322fc4707805b0b1e38bcc448a3114e638f4b058e3480af0b044c897b122e6217411991ad041a019c47a8057006e056c21c80cb039611e48ba900a841b30cc02d8cda80af315402d8d02807f002402b803f132105e612682470cbe08e401080c5001202e45d3820d00ae163c10f8fe902f25ed47d2424d848e197c11c80c50012093405c8ba7041a004ccba424d8042359411c8c8117c60e2c02d8a0d146229cc2dc42478012374a11cc0c503e508860eb8dae8043031401081f3801200b6c6e81d71b51008611080c50012008426380371aca35e46e98d9b0cbe371c05c815117c6362cbcb8dbf1066374454188f51a9e054c23280cb1a6e07cc6e74021818a05d41108021001236d46e9865f1b8e02e40a88be31b1600b40338d370472353c02e804c847302e41c5987f31c654ac8ac83070b0a16940c6841906560db46e8421f8012087c05c81372e1d08860048285018a2d8c5d380b904422e0c01b9449091602745cc8b7305c6019c59c4221818a00241428ba701722d8c1108b4704722eb4b418b9902a610e42a58b38847300241428ba731c661fc0ad8b992f6a2ce427a82e3082a456a110c00916ae03141428ba701722bec5b18baf061e01744738a73146263345d68537173d087e00480b902de0b42102c05d1865079e00482051719002610f80c5043e002411581fd07160884b8c871529f2580c1218333063a005411781c101065344a98863103cd0886110821f28fe08aa110c21f047200ac1104239843e002411581fd06e2081c110980d04c2098c0ef82cb05e229fc99594830799088610f8221165908aea148146840f50a41c5801d296a52a42268453002208ac9fa8207034651eca6c41a38716007400894f9295a02c41b881fd23ba678c9e3851f05e20bec079811b345e4fa40d14207a852081c1378261284a07f48be883703bd08ae0ff82210e2e4f1c13082f128bd087e10f800881635234058421f9af208660138044833b039c6b24151955e09e40ce40098422086410894290012051e11194d8801308440fe821f044250a40a3824331f2525438a822f0382459400494d121ce0a94a7c99a3281e1d440a881e684470c5452642218e2e523409f421f8422087ca148261226608b41218207028e517c8739482843f084410cc02703ee20ac5b142118422359210ac2111d71084e01182cf1221084603f80e683ef619479841f38586149c9c986a3104107c694b813283cf2eb45cf8bab17322e0cb258b7283c33d8c8438e0e828b25447a58f95028a38720edc0f104a1075e03498e6832307c40c841c380b616aa0d7d755083e5d220d3c22722ca141488541a38c1a168c93d419d802e5b120c8c1ef16fd0606022817581ce3ae20b4d8530b5a23c418f917d0f6667c4bf840b18a5602c20b1c43729da10d20b0d6cf086d04d61bb82832dd5039e0738d79054604d20abd19f0b96166a0a5c7a1082e43e20a0c6b52601021602e808482531ac428380ef09d2683c29a812908be1d4a094c3a307f2191419187710d1504169f0955d069a095c13b840881734cccb36845d2b824c8c2e9944104fe035c05c40fbb0920414aae958f3075039e0d780d9816e35e2067c0271df902eebd58bdc81670ce4bb240af91561efc80e901303d20744659825307aa4e9a056c7730d063acc17c865c80f706342c89a9080d301fc023cd65004f5234013402d91a236d2013c02d008e090c1178307004e08b403d81c906b201a404180b3015a099c13e81c105360e2c26582971042404c4128253052241841e981cd01ce07cc05d407b805a011c121822f060e08b4129802707161aec0e4807b042602bc200949103820a6c830818a815f00b4013804704860a4403d8537045a08bc10981c906b20b6c03494b531f2096cab992cf0c1657ac18994a10d1a193c22c98f122e61434b77959921a2183c2b4407b8392009c0168047048601a4148807b015e033c8b982c31b3e03ec6dc40cf80d2020c121829131f2068c171819331c6533c0678431299902bec89917280f736fc0168047048652d40138291045a094c0e48069010601ec057822f06b2099c13e81c105360c1c1e982972f9e072a057c0af1b0102ee62f805b1a1d02ce121822d045e0d64b01862909ba084ca5380ff0802099ca4898e90d3e0fcc32c40ad84860a4411790172a06068c0b0844f27ea5512041c243296a08bc116933d0322) (ReplayFast.packedGroup 6 0x6a5c06980091d02193473840d39aca02fc01080e90172297401080e9017200246b29a97017e1934102407b81ba002202cd41f0011007e0718021005a03a405c8029001200d400f805901f6008422a8163020a18540b040598042038c01680e90172002401a801f27c211e4aae845501a6001c002802900f602740c681b9326201646b285e3054e0e8407394c93256094c28b81ef1dde619c52c40e3804200b407480b90052002401a83330486038c04e80fe81d300840ad80c481a700b401480210172184c004803501a60274071845504ee0582071c009006a007c01380dd9cbe3c3c6118c011e0d034e01080b90c2e184c004803501fe090c00f845502c600dc0b040bf8b560022039c07d026e010202cc021086e569c0b0402d8432298401080e700b2090c016405980e62984010822d045e0d640c0808302be3024044805905e60bc40e0408985f6109202cc22d004201cc10c802914c208bc0c096030106057c12d833326c61444c7c8009023a045c05f9915086a4294a2687550ea229dc8bf80d10d1a191c02c407380520084062802f045663e412182cb29ba08b41308910808b099446a402d8086086475c4029805a00a411980dd036a20140108249008a265c5f1404580e63202016c0dd001207bc01a8045005a05d2039c07301ba002401a802904660084c3f8249047a638c0cf82e30fc204bc04482b501ce30ec004407381a6037403f81d700e503760228d6481a7002401a8045005a63740048035008a0854016c043072202da014c7b3045a08bc1838319005a0de41298045018a099c0698045018a3cec014822081a74714014c1930052011406280ed0042002401a98e301720b8c3f0817508f2122c0978d65023202240f785170a760ad40e9905f1f5900b60108045018a61fc11687b304a655cc6b2822f06320dec01680b904d20c1c07380d31902070c00440d38042199c0048c231dde07bc14f829d039a20244069051208e486411b88190f5a0aec14c404580420114066824332fd03360138d78808b008402282f305fe02240fe837906e21a6a044c0ed0525016653e8ad0808b0084076960304861ecc0e082a505e20becc8e80210486056c0af4021804207e402280c5045607f402c816922fa0c7c2d688f130a60d8c28740598112011406281f9004208ac0fe83710162002401a80cd00b200bc16583630346668c0ef85090b46165ccea80d30c2e035623b816281a715440909a2f000e3ea40e240cd8112011406281f904560dd4a148009006a0064120935f23b603a4b7540598042011406280592b02161430b81f9016208ac066843501aa11e406e80d304a63a3ccef8eab21163a0206ec0590042033421a84b5008a0314259955503f2185c06a80cb01620372066c021008a031402c80cb03f202c4ac09817097212ecaaa80cd01bb0374c87805d0042011406280cb00121b3c6c540dd8042011406280cb0112002461f8c5b070a2f1c0108045018a032cac0858503f202c400480610d9e0782066c059008a12ec06284b92aaa0084ac098170876032c0fc80b11d323a3c0668bfb17fa5be45f540cd8012033402d800310a6520473840cb8c2e184427d94a880b307e40108045018a08ac1b88089034a002402c9827086a429421d859708ee52d411980cb17a2248c63740cb80420e2c02281f9018a53e4115801d23ba07f49e399d9296a08cca568089001200d40658bb7024e2f3c9dc8bd88197011406281f900420e2ca7c94b5046602240588009006a0174491800318f60ec4d4f8c7680b301140628059000a00cca4b8045018a07e4010822b23ba02241ba80b1001200d40b184990196114c863860f0c0a52dcd6194d3081d01660108045018a07e41158479011200240d180cb2876094c069805906d2320202cc089178e0114a1d825300b22f3a069c009019a0da460340cd811232b2065d7290a11022602280c503f2008411581fd06e2002401a8261005652348be9325059629fc1e6932a808b35e40138021008a07e2033c0670b8a00e203bc62b2181019e18e9933011100866d4923300ce0084a148661001201dc31586310c5e52343528ff508a2112c63183db019659641309133045a5164183831b28f607ec0259325059638ea065c00907b600d404c847d019a082424a80e315162a1c0f4863908162a349e382fd2c6d01de91980670042198406587b3045a08bca21892d06b2534403281fb1fea45940f6896500ee1142065c06700421984004824118c6017c065913329b208c4b1d81fd04a601dc06e845080ef48cc1c480370066650c872807703da042480040cb80ce0084330824118c6017c00494d3044e50f47fa943b2c7611448d88aa2804300840fb4067804203140fb405787b207d4b3e4021a466009c03f81d71dc10026010800903e500fe35687191216550cade99f90e0a100cad240218012031401f824326ae079a004c02100120096a4680c48013002402b80d301720086010802500ae2d8a010c0cb00ce0082065c02500ae00240694025804a0024021815b019600560ff8717002a071409f82f104c24c920add429048608b411794d101a2182c0fe81c1054a0ac2068c243281a5282033c01523bd009602b8009033a019c06980cb03fe0094a3c80150e2e034409f9133285a0c82065c00905ad019e02b819d0012)))) (q (q (ReplayFast.packedGroup 6 0x155c03081151b3d0186004838d070e0e241c58f991f7e3d9416093a1015e018c683403580120e340848389006a155c16f85eb00c2030469d81331f320b040574133871a0e241c581151f6a3e34160858713f202cc17b9044822b148c16089f681cb148416189f6818300244984061871a00d42f5810905be0e242ab806113ee00241c4838b01820454099852101ca385c0318c9082670e34717411580120e341c4838b0a4e14947c1894319c90306004838d070e0e2c06081151a0e3efc49c8f64822b00241c383890716148c7a78ced12723e32060c38d07120e2c70f8c9d1c8e38cc4e38e2a80c30e341c4838b05860dfc16081431c3e32744e38e46806b35940308035071a042400686230712188403f811501ae4114060819905b2515ca4e4115806a04fc03f8061006a0e3431183890c42004cd698115026613f41bd412f871a188c1c58621025d04ce1c6800f0c460e2c310817b02ca059c19b80970ba204be2d7995b0bee1c2208ac38d0c460e243109ad300fe018401a800f07160c6415540bd93b628845278a490ce6640a030c035017a01a403040bd871a003431183890c42035cd2280c102422b34a4e4061806a353c00480610c46188408a838907160e342db86df027e08c4a2c832106ba1c0438485730aa617fc05e93751cf102f64e4897913f2299c51b82c106a500d61c68109001a004c0598069017a040c097822f0d2200d4099412f871a003c31183890c4209ec113837b06be0d941b381448167004cab98245016608ba05ec38b071a16dc3108d4f04a60e1c311838900c202f413d8249044e09141bd835f06ce12543849a1d2dda1a9c3be846d02be28245318a3714be299c51387370ce6345a05ecd4f00c208bcd388335025d01861c683870716018403280bd2c0904be4a48d651a9e0e2c1c685b702be4b0c097415f80120e341c3838b274239aa0a2c34b0e1205b42b9959e827f08c4a2c822d06ae2482097c9df132a06c44d7412785ea0bcc0aa4121801a0d7c1b080c0822f00244a141098c4267ec02140d189ee4e14b489692807700ec0148108807703441d6803b0213056c01c40d198ee00cc31880392852090c117822d00f6034430580ff83fa54c40e040e9801222aa01dcc77007603a207dc0092ce503a66818d1b01d2336c0048039003a23fa074c0090a4200e4d598c051a163464357968e8077002401c862f207e340c67b803b12bd038e00488a881bb002430e40d380125842066d371007102fe004897e80e70024175405980120892010c021000e009c66491dd0e2d008619386b1006e01646518ca500e600846544073804e1bdc6644059804e332437b80090052009c66483270d6200dc0398cef061e24d48238865053643ac02c84ef0d564a62039c0090d620c9c03980bf0792335a05fc0090d620c9c01080e5291a0102039c3270d6200a40398ce100423442039c009004e3324193830f00e60df4875407380121ac45838b0f2d2201cc1d7933081130b143e8408380122b8203dc2012852090ca3a40778012245a039c00907ae24d4c90933080cf498418b95cd0a7e1f5a02cc009072d00c600496aa8053002401880390052039401dd48d2da900a667b85a7218200a427797b92b0234948524029801200dc014803100ce0f046684029805200eca0040578012481a01dc03100ee169c03380ef279a42946479737192900a60188029006e169c35b803b2b02429423c84990c0a2b5c3af402980ce1adc31785f5342200a201dd79908f20024018806719be01dc3d08d0e806301a466440298d6e00dc2d3997728b66534b51894f2da5008600483ba803f0394004c021003e00c40148009007601cc06294292c06090c03d87b303fa08bc8b281c121ce54c4cd181448077639c01d4009805200ec33180371f5e00dc01480311e1e00dc014803b004200240629429078a52341218f9f187e4e8cd2181891e9500a601d802900b2015c01d801f0042031412187b32e7a01ec0fe871522ca094c7078e712fd2336a03dd4290446020a02cc0570076008402c8325030e0314a1498f92c06090c193817735b6687ca05941a80b300ec209801f3122263401d4057807600c4334803100ae523410a405780ae00ec018801f00b2017c0d78dfe80b300c46114057807600c433480311e0e00c4792802100626b640c482148077015c02c803b006235c201dc05700b201ec01080c504865cf4a4682b30f66606401d4083a8525724a3794d680f700840628243285208b4117825f060e5344068833b03f6070414d88e680b3007c010838b00b203a4062942929f205a4b14822b066663e412181fd280208bc116973d0382020c18394d10536676455f80d10ea2429421b84790876239c00480412636072a02cc0cd00b101ce0188d7880b300c475c40578062039a023c52b015500c600f8d3700620c1c004804703de0ae2018c031008d00d61ac83b2806308c4117825304660162016cf17004e01fc76d4029805205cc004402980ae002200fc01f1b52198c6e98211005a35e401082432c0663e40149429045a08bc130822305960224488402d83ae36a400fc02d0042007c01890d304ee5b12018c021003e477c016802900f6002401a8021005a03a405c801f23be00a401b809d006235941988073017e039a03dc02101d202e4004807b1aca) (q (ReplayFast.packedGroup 6 0x35c82299312271003601f80d7006a0e3408483890716013c095812d00a601bc0c99911001a013403f802d1d9e0394772404d80120e341c58d4f009a03f47df404d871636b41c5838d0b6e0e2416189f713f2148473c400d871a064c1c58d4f001a003c1c3806500ea01a43c985b71c9a294c53389f90dce3d940268f8080eb0024c4d8d4e80df0e34006800f0712030ca8985ff0aa1013e06b838d0212003400781551ad20144a8d811d009e014e09082da80a300340d09959018500fe01f8051001224c4004861d24263212028c009071622ac4598827031e36b2027c00d001e04ac179811c807f013c1b78371055200d402782d506e2188c310803f00a252fca334051870e01441c68109009e01a401a800d001e188c9e598c305da01bc36d98ed00a501be034914b00a701d46a7801f07162d3a028c04f04924f2a01fc04f279600d402782d500d235941c6838b007e014403a8d4f0b6e014c1ac806e80a700246b2823106ca014a03ac00f032a0c640b2405395522614af3405180d200d402782d5007e09246b2808d00a218540be8d4f00a601be11883070145014e1b78779071a0e1c288800f0c42094c1b293112a2602f428b805300c24bfc03b4053871a0e1c1c49ab880a30b541b7800f025e080c0bf403f8c46188438c954331861a1401f404f806a004c03a804f00a201bc0299aae80df01d4116823300dd01de004922e80df0a6c03b8d6480a70b3c09581152f01014603a822d009e00d4009805100a601bc2a6853b03560204095824506f502061c68109001a003c1c3838933260f8c167821c80df003400786230c4202040dd81190c1e1824037408180120e2c034838d0b6e18846a78d650c4604ac09693d106f642dc037870506860cdcca782b501ee2aa2029c0510466013c0348035071a0424006800f070e188c1c4838b0c42004c029837b043a0d0c19b81650e7605ac2d786130e62664c08390f10e09014e1c38035001a188c1c4862100260b3c09581150e0a14eccc981e9001211ec6b24051809e00d400683870c460e243108013048a0dec167812b022a1c1429d80813325013e034838d001a0e1c311801306ee0de406f804f00a2092c1f3828300a6547415485fb29b5014602780df06f20ddc03a800d0026023c0288217012e014a047c00d0c46004c1e3871b2485014600980df0126023c027837906ee01a401a838d001a003c1c38623071213e402981e9026a0aa4c7686db2296118c0cb854d2a260ad400487be809f037c1bb8069006a00341c3862307161884009804f0506085c1458093011e177ca0c868d08da184430b84b92cf601443ca870102161bfa027c01300ea037c0068053006a013c096823b012f0e1c1c4838b051e024c04784bf0bbe13e434f846c80eb01a401a800d070e0e241c5801300ea0ddc06f827b04fa0a0402780530126023c09684f90bbe12e4acb82a108d901d603a8d65006a0dec08194331a9e0c1c04b80a3801222fc4c28d18812f0e34084837b048a004ca198339012e0cd419d800d001e0e1c31180a30db60bb4d6840a386f650cc19d83350dad02061bc838d070e188c17c855b0dae1764b774075806a18843118013022a0b3c382853b00d2003c095821333f2094c03a812f0ba6173c0404075806a04ac129800d0026028c03a804e814700d40958253001e188c00980e10c3205f40b58227012e175c2ee8081aae20abc182807583d2018600482d2806b0e34084800d0c461884009803506e20de41ba8061015e01a408a807501460bc417a82f30266013c02a80e101f21bfc09382670101049ecad86132a3a0e341c3838b0b6e656c9a9813d0b7605f4cdd9a3112b6276c52187db12810206034800f04624ccc11683210102059a07cc00d006a004c03080af00ea028c17a82f300aa0f5402780e1022a0bc415a838900d20dd41c686210a2e5bb4a9185712a32049c09f8656814700241c4811500d235941bc8371071a00341c386230716188438299f9343a5bb42d7849321d204c457595230ab607a44599a31100e000c0db8a4514661084c8d4075802600d4030811500d20dc4311862100ea0024009803500c204540578d65001a188c15a82f105ea0bcc02a8133014610142bb85710db203e407bc7eb320d028e0308035015e004c08a800d05ea0bcc02a83d5009e038415a80f7070e0e2431084070cae028c28b813f9596094ca2740a3870e003401a82f500260bcc02a804f01c20e242038061015e045409982f1056a03dc07c8d65071a0e1c55e95e70146148ccc141338c46188419640f7802600d40308115015e01a46b28375001a188c31080f7056a0bc417a82f3009e0154070813f024e0ca4099413f80120e341c38623071210142bb86d914b236543f5976113b504ce00980af01ee0bd400682f3009e038402a82f1022a0dd41c683870712101c0938abd14b203e64ee896901f224da093c3870712101c1c693e52dda0c8c1c6838707125bbc55e877b14b227a44ef89eb13ca1cd47d940f7822a0e3431183890c426b4c07b4115801a0e1c1c4830106061c8c390999281ef0de41b8838d001a188c1c486210e0a67e4b7685530aea15bca91855b05f229644ea896901ee24da057c38d0c460e2431080af024e1c14cfc8553029a69da057c30106060552030c0c11a760e3408482df0712) (ReplayFast.packedGroup 6 0x1a0430c83f9074612ec24d945d0e4e086c141837700723acc36d4097812a1ac428380ef09d2683c01080030e666274b0a87f1068a08ba04ac021006e17d4094863280c3072401080030a0e00dc014803f242e018428381c9007e485c01480271aca00840018733041e24646a783d5061e02540f782b9003e01946974095861e2eb400f804b00ca2cd2030c0271aca1ccc03081ef167a2e1c187809680c334b41f082b8807f00843588037070e18cc31240398fe208ba014c0210d62141c01b80f10d020b9cc409a0f09d217dc2ac86170ae20e8c9ce80ad0c6617d2010c0030d62141c01b802101e2050434085a10b3613a419385850a2e14cc6b28619106600a42fa845f0de6039c1d195d70db20f548a78761053608cc34c83b5032206cc3ff88012026428c0e6825304620c1c05840298a0e00840788833006e0c9c6b286b109d2145c2cd868103b64fac01c95710db60aa4ac1833f066a00a201cc50700061ccc01080f1106600dc1938d650d6213a428b859b0282076c9f591d92c2a1fc41a2802982ca08a40c2825301ce00e4c6d80288073064403040219066141c9f580030e66066c18689190d6200dc01f80950a2e14fc49d80a72ae21b5436d86f30dea0a6c055843b289a12e4481840f0bbe00848c080391aca353c154958301ce0dbc19a81a90452033c129809f328200dc6c9409f80061ac428382e110b2217c43790990fe64d644b040398006141c01b80271ae2027c11a8e58804300dc00187330336246418680950a7e02ac25c840f073a10ec3588507007e24ec05386db2ae20f549f592a700725b1c15480271ae2008400980df32c63962055c0030e66141c01b99650616462a053c0030e66246405385e932c9029ea2685dd1205025601f80030e66066c48c850727d61ac4953803721521f5c9248007253a43740ba84b906125c3401c80950efa1fc4a194095aae21b6c40987af291a560c04a403f80061ccc0cd86b10a0e17d401f90a9249263e4d3380a72ae21b6cac1868c814f1dcc50e403f80061ccc18686b10a0e14fc37986d50ee216d430c845f24ad00a659c86e91c69000e0018029064e0312014c00300521ac428392a7006e001caf09261007e0314033c4b9343e477420799fb26ae18bc9ef96370da900fe28395e101e200fc0148613067900fe01480aa8007000c79d802980064a9c05380b3002e166c93080ef00ce00e40148f1c807300e49ab81ff23ba07c2014c0030166019c0148017014e6b642839303006e036472c80bd007d019e283801721aa0fec1ff811f0b3603bc953803700ce156409a86030bfe221a06cc5070166005c86a83d524c210ec06f40b381b202cc08b802881b302cc01480a70a0e4c0c0838e88814f141ccbb80a70b0502ce059948d0339033e4348aa71556052455640b38b8a141c98186b1254e00dc1a88007003a683c27484e30b3e02cc89e95212df64fac05b8f1d02d65b5c6b740b3806e0d44003801d0b8a141c1d184e335b249a49539a0f21b24c0c2cf96fb27d60362001c0270bd600dc6d080ab1b5e033c59980170b364984078843b1a9e019435885070f3a000c80e887305c2161405940cf819e141c95381ef02e6223c0558157003643b4128926121aa353c077843b07aa05dc28b87d70b0a36bc03280e082ef2044b4a806506fd02b61fe872507461b5405686d882eb03c43b3977282af055c02841738d62141c0b993eb1b8a34f41ed82c126a247349c641739bb24d6c6e2415782e6055c59980cf2132201c0f792e318d60f7c001900900be095c7ef4157911e141c9f5800302ae05cc0ba8c611d3e017c1738fca82eb2ccc84c9265058234f20abc157000505ce2cd80f12b7e35540abc05d00ca083c62841358b36005c283858335b20f3a05ec01721aa0fec1ff92610876166c07786b1254e420449d8d7100ca04d48b18873017a02cc09384790b0a33242728603110d04d635880371bee3c5408f85170a7e04d47894067802e6204af083ff07f6019c0ab409f82ea3c7404f81731a9d05d635a801707560c5c2ce83be82e71ad4032969500060f5443995e125ce02ca0b8c29b02d90246230809109824c4a0b6c053052d05ae032980e80130024d0c41678012230a0a5c0090295022e004808a82c7002449f4161801217ca092c0090249026e004809a82bf00240b84079801201e20aec0091409055600484c4829b002428a4145801205720a1c009095904fe0048486821f00240874135801207aa099c00913fd04c600484ae825f002481c412d80121fba095c00911fd049e00497e2824300244db411d801226c208cc00933e504560048830821700244c44109801263ba083c0091309041600498308207002437140fd801222fa07cc009106903de004897081cb00248f540e180121e8a06fc00910ad035e00489348187002449940bd801210aa059c009085902c60048748815f00243a540a3801223aa04bc009119d0036006907a81275004c7c80b0811f0024135408d80121e0a040c037020901d6004865a80df00244f7406b8012286a029c00907dd014600488b2809f0024c14404d80ba007a01fc0370a0e0d440ab83ce806b0034ab0402d82d601ac0b2400da91a0032009cf0f08fa3c72006c19d007e00d400685eb01ae188c3108013005a02cc167812b022a01441278700805b))) (q (q (ReplayFast.packedGroup 6 0x3c401880130082354a009c04d0016001c6da80e700ba0314a7280312f0e003c07885270026015c2f080031a8500c66da80e700ba013402580311b51012e062804b0126374a025c00b000e0314a72800f061e36fc0208dd10a4e012c009805707aa373c6c583492d71013607397ef009a355a02ec0f1006e003c6b78d451ab663e40208d991b3e1ee40ae8da1053602da020c00b000e50a402081c728d60126a14862f1c59010631780a0801f61f4020800f1af1010601380411a6e03bc02e8007009208641b98d65335656cc430811920a2018463e8c7f156a2eda030c04100ba012406e80512b6625dc4cb97a480bb34dc076801f0992010469b8007009221846d2802702ce3b82024cd37026e03b46a18d37026e010402e80610092041c63a406181de04dc0138ec900fe03b47388e4d026e009c030806900ca360a034c1370016043c6c140619d9218b40368d82809303bc10c80271d9203b424594a5202e6b9426e8a6b013a5b6c423933f0bfa17ec1fa954501b6012408d82b500d24c6403799fd1b1901760079320808301040738d65008249cc007804da91a01346114041804e3594939809b00fe010493981371a6e01846c1968300e201fc09b805900ba30d2038c137001e02e406180d71b1e36446c490a30b160c3c4d580b1015e02546c6406180fe03b4030807d02de36bc6d3858b061e26ac83e80d700e236aa030c06100b22f6a038c08b1b59018603f968300b22fa402ec30f01fa016406b8be701162f92020cd671a6e03bc0438107008231dc818804d17b101060aa8d92801f010469b80ef0086003c318994300e203bc02180ed008b011c640400f9a6e03bc0218007292a01746cc805d310e017469b8041001e01ec003804500c204c46c94045801e001c09880511f1e25dc0228b5c801f001c0778043292a003c00594f9291a02dc115820706e207f48ee82cb074a1e5ccf181df034e49e203dc05d1ace010469b80ef008603b4318994300e232b407680ef008e010a038c0ef0086025c130918133c204340fd8543037e0cd4a87405d808234dc077804301da0eb403d809f058e029402e8047008a01848998caa80bb029469b804100f60eb404f805d00c303bc021800701da011ca5a94a9046610ec02294d9226647744ba8d18808b03bc02180cb296a08fc04b8091295250a4a5194ad01da001c190835b06e252ec022811b05de018202ec09f008234dc07783ad00f6024407782c7008603b40238db318c6001c02e8c7f00e25d146e540a580f6374a04fc07b013e02940188fd8814b34dc0778043012e34dc07780a51f7634dc07780430016001ca72809f0b160eb402080f909de0eacaf084b9081e184c055408b8d5a022a055c0ef0086001ca4a802508e50296018809f9a6e03b47448d3701da01ec75680412f9202cc4e380b52e8a32b203dc0411a6e03bc021800b01da02b40528d3701de010c04f80ad008202ac03d804d311501ee05e807b008102f669b80ef0086002c056804101da02f4052c0a51d1102f600f805d0086002c0039495004a081c62240b7800e071c0e2828303fa051a056c0ad00625f22056c09f008202b405acd3701da001c0988eaa815b010469b80070a4202cc05681148167104c076800700e2571c12e813908d23a82056d20501f502ae0778043001602961639933040d027e00794f88083029402081371a6e03bc04f80ab02be2e62055cd3701de025c021409f813e0102052c041027604dc69b80ef0086002c00394e5292a025c0528f911f063e4c5be8786814b03bc0218097000e525409b800b29ca029455282bf1f6d02960778137014a368a020c0411a6e03bc02180ed0156011c6c0980d19b502ae69b80ef0086523407680aa808334dc077804301da0eb4020948d0157007c0f185131d1101060778043012e001ca4a800b29ca03b40238025014e07f48ee82cb008209840ef40a7808650a4115803f04c251640cf40a581ba052c3d44097812e0052048c04310760242050c23f1c590246005800708ae1c443698091241a12cc0ac956e813f04dc09d9886812f07fc9b240958d5a04fa03ec25508d246241248a9d10f501ee003812a8083346400f80dd008201f442880d08077090cb9e803a80d3439cc7e4067a85201ec100834728ea18ac100865729a65354a6c4061a6c25b2a023d48d3592007a01fc50907e210d499f85d1014900a601480691af100e6017802b059a00b40d6860d030500a6bd38043071a53e405b40218a460392009c5270239000e00187330d62141c95380370072011c00995e321521f5c924839d01e21744073833d1aca019cc7c8341007e1d9c36a865326c9004e03080390042000c39986b10a0e00a4009860d0c2217dc27596b901ce3594c7c834108e620a49b240298042000c39985070ae214d41d48919016e00a2009c6b10042018404a803900061ccc01b8559127618640779add08be12c4d0783270ece028405b8d6519923c74097801318323c340888b5a812b00dc30988752791018601c8507228a067201cc02703921ac4283806101de13a41288541012a011c01c80a72ae2027a01cc1c900c2025c04a86b10a0e03bc27485350a82009c00187330d0200e430c80b507f21c9c1d194b3013f618c36d40398392018404b80950d62141c07784e90a6a1504d079add004e) (ReplayFast.packedGroup 6 0x41d482380e320a2001405f80dd00fe009c0b180d300d6375c5978023001a02ec00389971aa2346426e8a59002b59541cc810a802768c40698d2a802300140138d65017e020c005838b0006003c008912f00262c640a882dc8027001405f8027003a633403540119a660074594400b800a03046e84009800636d2000c0031b6a00140138d6500fe003c6df8dd30012366c00080d7100e426483a896d2c9a2cb2004c0091ba200140138d6500fe259c6e940098006001400f8db50016362c0088d9b01d26aa44e382750012353c6408d3717c60b9400a8b2c80230e240058d8b000636d40078dbf003e1b7cc79818a8017003c6df8627000636d400f80111b360494031805f19022f8c00d800a802300140138d65000636d400f8011165a04844e380e901362ed413a8253190240746a782b522aa34da008c00f1b7e000c6da84d5003d000e00b80130032000c01b8d9b1b162cb46d48dcf0d62004200fc005004e359403f8dd2802f0014009838d0106005c060818a802f003c00b8019165234cc006802917be01646a54017806e366a009c005004e01d46b24011804a004c640801517c5000e00280271aca000c6e780e320a2004448e8b2c802300140138d6500fe00dc061886f1b36003c6df838d002e20fc008843b1902049c6d493a5000a009c0e4858f0802020421e4019800a009c6b280bf0009003e002802702ce3592002c01f033a35e4002824100324d940df87650536003c0ea950f060e05b2002cd7900425cf400240219af200ac13084b7004206f4026402b8482001600298568053054c2c74007800e0212012c00700f100860039116803b001cd6e4015800e00d2008c007204d003e0038010800b00146bc8025001e0054640943d08ca008200ac0c50132163c023400f800e003c0628025002a3e545cc8c5502be01447b187c7295252d400e843b04665c148ea8d028043001c062801528520e2c022400f818a00dcc068029008e340a002cd79000e008426380432852009400a800f02b600bc002803d014e00fc0a7802b2e7a06f411f962e800b00bc2638043001e056c0108005006600c401281fd009e00b2019c031005e00140894031805e00940028259003d00be00384c7008600941c594b5003a08fc008802f008e00f41b881fd00724f1c1838170805f001c1c584c700860074008802f2e0a003c0ad94b5046652a421d802119d200c4bf38d19011e327c4ba8c968063001c2638043003a5c140108ce9071600440178032801f131c0218021071608aca7c8031287a003c0b4804718ee00ce046808f193900c62638043045607f4010838b29f2009400a80052852187c28f8047007600c4028802d104e4f1c0d1829b03ba5ab2018c371005609840209324805b142466f858502863342007c375005e00c2002c00700a6131c0218033007a0dd41b8838f00420094007815b0a1216142cc952701aa185c2868005009600b4a688227292e03fc02480c70212346400f805501a5012e0038033098e010c012838f0042003c0ad80530a12166406a86170a1a16141c580cd007a07f40178363059648f40f280c701ba03e415e970102be2cba002c4c7008600cc1c78021004a003c0ad80530a12161401e8231060e131c02181fd0212012c00291dd1a3203e400f805580b602ea025c04b03bd014e2638043006600f40fe804f84c201368999325060e012e15a80a28067001c263804328520e2c01280150066011601591172e7a09840de823f285a4c941bd8041859629fc995848501d500ce2638043008e019c0108c7d00e631da010c4c700866034010813d008900a6003803309be50ecc138631007a0dd402080ff33e2089c1664021b01a131c0218029008200f401040418c6200cc1ba8031859657ea014c007098e010ca1d982733e200cc26f863100a2209c0149455059a61ecafd4029b01a00860238c6e8027001c096400f8052098a006c0070019002e3cd8007800e01346bc4007800e004c2638043001e03d431880f3006207f401e4007800e00840058d9680430084009800f009604141628525000e03dc07281030e1613bc14d80411f55008601080071f5d012e02680070026131c787804f1f59010635786d88043004c263804b0086001c007804101ba41e47d68525058a053416480208097001c0268f0e804304cc00740078096008402b80068097015c009800b026e012c0298d87001e004c291816080a7004c09b8b208097004c2638043026e67ec87581ff0c5e0a6c0258f78809f0104021403db2760c4ca6c402180c23c74007808f0025002e005805d1af1002e01088d10025001e00782c1009e07440e780dd03d2094c00780130a460b0409b800b000e21743ea83b52e121b1c08083d508f206140548123007a032402a8b06809f404c074402180d2002c0039437004e013c0108d5a809f004c007852300ed008601084ef242e003c0058007286e0b0452540218016001ca1b8021009e367c31380530026003c010804f1b3e01941608027052a2964c9596331b25013e009804f001d01a60058007286e0f54af084ef1b3600860078021002501960138d5b00fe3682030c01304ea003a02ec013098e002c00394e50085015e00781450027004c026c083001d012e007800b000e149c94297c3011100c6005800703b1004e0268db5018a)) (q (ReplayFast.packedGroup 1 0x35c06e80bf0fca411c83a8011002637146998b29004600345ef8007132e352c63e8a6b002a365a009c00501060e2c8978013002e01d46c6401781ae) (ReplayFast.packedGroup 0 0x46d4800500160024001800f004e359403f80830186)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43046 : (runProg 6 (evenMask 217) (s43046,get4 s43046 0) p43046).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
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
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z641 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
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
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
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
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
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
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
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
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4283 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4287 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 44] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [28, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [28, 42] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 44] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 44] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4695 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4699 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [44, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z6217 := (m.poolC false [9, 54] [15] 0 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6219 := (m.poolC false [9, 54] [63] 0 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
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
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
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
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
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
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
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
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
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
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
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
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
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
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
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
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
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
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h10 h50 h51 h55 h57 h69 h74 h85 h89 h114 h117 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u16 := (R (R (R (R Z6217 u10 10) u55 55) u74 74) u119 119)
  have u80 := (R (R (R (R Z6218 u10 10) u55 55) u74 74) u119 119)
  have u64 := (R (R (R (R Z6219 u10 10) u55 55) u74 74) u119 119)
  have u128 := (R (R (R (R Z6220 u10 10) u55 55) u74 74) u119 119)
  have u25 := (R (R (R (R (R Z7244 u10 10) u55 55) u74 74) u89 89) u119 119)
  have u17 := (R u49 (R u25 (R u1 Z850 1) 25) 49)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s43046 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z3491,(R (R Z7843 u55 55) u119 119),(R u1 Z14 1)⟩,⟨Z1019,Z4511,Z1019,Z1019⟩,⟨Z1860,Z6939,Z1860,Z1860⟩,⟨(R u112 Z2433 112),Z7329,(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨Z287,Z3699,Z287,Z287⟩,⟨(R u96 Z1236 96),Z4840,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R Z1998 u55 55),(R (R (R (R Z7049 u10 10) u55 55) u74 74) u119 119),(R Z1998 u55 55),(R Z1998 u55 55)⟩,⟨(R Z2759 u50 50),(R (R Z7457 u55 55) u119 119),(R Z2759 u50 50),(R Z2759 u50 50)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z3875,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1457 96),Z6732,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2165,Z7153,Z2165,Z2165⟩,⟨Z3047,Z7589,Z3047,Z3047⟩⟩,⟨⟨(R Z721 u80 80),Z4251,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6851,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u112 Z2287 112),(R (R Z7248 u10 10) u74 74),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3211,Z7768,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3555,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1039,Z4596,Z1039,Z1039⟩,⟨Z1886,Z6966,Z1886,Z1886⟩,⟨(R u113 Z2513 113),Z7370,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z310,Z3760,Z310,Z310⟩,⟨(R u25 Z1316 25),Z4997,(R u25 Z1316 25),(R u25 Z1316 25)⟩,⟨(R u48 Z2035 48),Z7069,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2882,(R (R Z7479 u55 55) u119 119),Z2882,Z2882⟩⟩,⟨⟨Z564,Z4023,Z564,Z564⟩,⟨(R Z1515 u89 89),(R (R Z6754 u10 10) u74 74),(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨Z2203,Z7171,Z2203,Z2203⟩,⟨Z3087,Z7610,Z3087,Z3087⟩⟩,⟨⟨Z768,Z4319,Z768,Z768⟩,⟨Z1756,Z6871,Z1756,Z1756⟩,⟨Z2334,(R (R Z7264 u10 10) u74 74),Z2334,Z2334⟩,⟨Z3321,Z7784,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3617,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u85 Z1127 85),Z4651,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z1931,Z7006,Z1931,Z1931⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R Z7394 u55 55) u119 119),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨(R Z347 u69 69),Z3810,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u25 Z1374 25),Z5241,(R u25 Z1374 25),(R u25 Z1374 25)⟩,⟨(R u112 Z2074 112),Z7097,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2962,Z7522,Z2962,Z2962⟩⟩,⟨⟨Z622,Z4096,Z622,Z622⟩,⟨(R u96 Z1558 96),Z6786,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2228,(R (R Z7189 u10 10) u74 74),Z2228,Z2228⟩,⟨Z3125,Z7632,Z3125,Z3125⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z4387,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨Z1800,Z6893,Z1800,Z1800⟩,⟨(R u48 Z2351 48),(R (R Z7280 u10 10) u74 74),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3372,Z7802,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3653,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u85 Z1186 85),Z4699,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z1963,Z7026,Z1963,Z1963⟩,⟨(R u49 Z2687 49),Z7420,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z392,Z3853,Z392,Z392⟩,⟨(R Z1412 u89 89),Z5591,(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨Z2125,Z7136,Z2125,Z2125⟩,⟨Z3005,(R (R Z7542 u55 55) u119 119),Z3005,Z3005⟩⟩,⟨⟨Z660,Z4175,Z660,Z660⟩,⟨(R u96 Z1604 96),Z6813,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2247 48),(R (R Z7209 u10 10) u74 74),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3158,Z7748,Z3158,Z3158⟩⟩,⟨⟨(R Z984 u81 81),Z4455,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1841,(R (R Z6912 u10 10) u74 74),Z1841,Z1841⟩,⟨(R u112 Z2390 112),Z7302,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3439,Z7818,Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3498,Z7848,(R u65 Z23 65)⟩,⟨Z1024,Z4536,Z1024,Z1024⟩,⟨Z1866,Z6943,Z1866,Z1866⟩,⟨(R u112 Z2437 112),Z7355,(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨Z291,Z3706,Z291,Z291⟩,⟨(R u96 Z1244 96),Z4861,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2014,Z7053,Z2014,Z2014⟩,⟨Z2780,(R (R Z7464 u55 55) u119 119),Z2780,Z2780⟩⟩,⟨⟨Z545,Z3881,Z545,Z545⟩,⟨(R u25 Z1472 25),Z6739,(R u25 Z1472 25),(R u25 Z1472 25)⟩,⟨Z2176,Z7157,Z2176,Z2176⟩,⟨Z3051,Z7595,Z3051,Z3051⟩⟩,⟨⟨Z739,Z4267,Z739,Z739⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6856,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2313,(R (R Z7252 u10 10) u74 74),Z2313,Z2313⟩,⟨Z3249,(R (R Z7772 u55 55) u119 119),Z3249,Z3249⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3566,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z4607,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨Z1893,Z6992,Z1893,Z1893⟩,⟨(R u113 Z2604 113),Z7374,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z320,Z3765,Z320,Z320⟩,⟨(R (R Z1354 u74 74) u89 89),Z5060,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R u48 Z2045 48),Z7076,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R (R Z2891 u119 119) u128 128),(R (R Z7483 u55 55) u119 119),(R (R Z2891 u119 119) u128 128),(R (R Z2891 u119 119) u128 128)⟩⟩,⟨⟨(R (R Z591 u10 10) u16 16),Z4039,(R (R Z591 u10 10) u16 16),(R (R Z591 u10 10) u16 16)⟩,⟨(R u32 Z1522 32),(R (R Z6758 u10 10) u74 74),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2210,(R (R Z7175 u10 10) u74 74),Z2210,Z2210⟩,⟨Z3094,Z7618,Z3094,Z3094⟩⟩,⟨⟨(R Z773 u80 80),Z4335,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1762 u114 114),Z6877,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨Z2339,(R (R (R (R Z7268 u10 10) u55 55) u74 74) u119 119),Z2339,Z2339⟩,⟨Z3325,Z7790,Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z185,Z3632,Z185,Z185⟩,⟨(R u85 Z1131 85),Z4660,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨Z1945,Z7011,Z1945,Z1945⟩,⟨Z2662,Z7401,Z2662,Z2662⟩⟩,⟨⟨(R Z352 u69 69),Z3817,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1385,Z5257,Z1385,Z1385⟩,⟨Z2084,(R (R Z7103 u55 55) u119 119),Z2084,Z2084⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z7527 u55 55) u119 119),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z634,Z4123,Z634,Z634⟩,⟨Z1572,Z6790,Z1572,Z1572⟩,⟨Z2232,(R (R Z7195 u10 10) u74 74),Z2232,Z2232⟩,⟨(R Z3130 u57 57),Z7736,(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z936,Z4404,Z936,Z936⟩,⟨Z1811,Z6898,Z1811,Z1811⟩,⟨(R u48 Z2361 48),(R (R Z7284 u10 10) u74 74),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3384,Z7806,Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z247,Z3660,Z247,Z247⟩,⟨Z1201,Z4711,Z1201,Z1201⟩,⟨Z1969,(R (R Z7033 u55 55) u119 119),Z1969,Z1969⟩,⟨Z2737,Z7445,Z2737,Z2737⟩⟩,⟨⟨(R Z404 u80 80),Z3857,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u32 Z1425 32),Z5667,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2133,(R (R Z7141 u55 55) u119 119),Z2133,Z2133⟩,⟨(R (R Z3023 u51 51) u57 57),Z7546,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R Z668 u69 69),Z4204,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u96 Z1608 96),Z6817,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2259 48),(R (R Z7213 u10 10) u74 74),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3184 u64 64),Z7754,(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨Z989,Z4464,Z989,Z989⟩,⟨Z1846,(R (R Z6916 u10 10) u74 74),Z1846,Z1846⟩,⟨(R u48 Z2404 48),Z7306,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3447,(R (R Z7823 u55 55) u119 119),Z3447,Z3447⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3506,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨Z1029,Z4551,Z1029,Z1029⟩,⟨Z1870,Z6952,Z1870,Z1870⟩,⟨(R u112 Z2474 112),Z7359,(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨(R Z295 u69 69),Z3719,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u25 Z1255 25),Z4924,(R u25 Z1255 25),(R u25 Z1255 25)⟩,⟨(R Z2024 u119 119),Z7059,(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨(R Z2784 u117 117),Z7471,(R Z2784 u117 117),(R Z2784 u117 117)⟩⟩,⟨⟨Z554,Z3983,Z554,Z554⟩,⟨(R Z1490 u21 21),(R (R Z6744 u55 55) u119 119),(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R Z2186 u74 74),Z7162,(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨(R Z3073 u64 64),Z7602,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R Z749 u16 16),Z4287,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1723,Z6861,Z1723,Z1723⟩,⟨Z2326,(R (R Z7256 u10 10) u74 74),Z2326,Z2326⟩,⟨(R (R Z3258 u119 119) u128 128),Z7776,(R (R Z3258 u119 119) u128 128),(R (R Z3258 u119 119) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3591,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z4623,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨Z1899,Z6996,Z1899,Z1899⟩,⟨(R u113 Z2617 113),Z7380,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z326 u3 3),Z3773,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R (R Z1358 u74 74) u89 89),Z5122,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨(R u112 Z2058 112),Z7080,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u113 Z2927 113),Z7487,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z611,Z4059,Z611,Z611⟩,⟨(R u32 Z1532 32),(R (R Z6762 u10 10) u74 74),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2217,(R (R Z7181 u10 10) u74 74),Z2217,Z2217⟩,⟨(R Z3104 u128 128),(R (R Z7623 u55 55) u119 119),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z894,Z4355,Z894,Z894⟩,⟨(R Z1787 u3 3),Z6881,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨Z2343,(R (R Z7272 u10 10) u74 74),Z2343,Z2343⟩,⟨Z3333,Z7794,Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z189,Z3639,Z189,Z189⟩,⟨Z1147,Z4671,Z1147,Z1147⟩,⟨Z1954,Z7015,Z1954,Z1954⟩,⟨Z2673,(R (R Z7407 u55 55) u119 119),Z2673,Z2673⟩⟩,⟨⟨Z359,Z3828,Z359,Z359⟩,⟨Z1403,Z5375,Z1403,Z1403⟩,⟨(R (R Z2109 u9 9) u57 57),Z7128,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨Z2988,Z7532,Z2988,Z2988⟩⟩,⟨⟨(R Z643 u9 9),Z4143,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u32 Z1576 32),Z6796,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2236,(R (R Z7199 u10 10) u74 74),Z2236,Z2236⟩,⟨Z3141,Z7740,Z3141,Z3141⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4419,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1815,(R (R Z6902 u10 10) u74 74),Z1815,Z1815⟩,⟨(R u112 Z2376 112),(R (R (R (R Z7288 u10 10) u55 55) u74 74) u119 119),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3424,Z7810,Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z267,Z3668,Z267,Z267⟩,⟨(R u32 Z1215 32),Z4727,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1973,(R (R Z7039 u10 10) u74 74),Z1973,Z1973⟩,⟨Z2744,(R (R Z7449 u55 55) u119 119),Z2744,Z2744⟩⟩,⟨⟨(R u65 Z450 65),Z3863,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u96 Z1440 96),(R (R Z6714 u10 10) u74 74),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2138,Z7145,Z2138,Z2138⟩,⟨Z3032,(R (R Z7553 u55 55) u119 119),Z3032,Z3032⟩⟩,⟨⟨Z679,Z4219,Z679,Z679⟩,⟨(R u96 Z1644 96),Z6843,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2273 112),(R (R Z7219 u10 10) u74 74),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3201,Z7758,Z3201,Z3201⟩⟩,⟨⟨Z993,Z4483,Z993,Z993⟩,⟨Z1851,(R (R Z6928 u55 55) u119 119),Z1851,Z1851⟩,⟨(R u48 Z2408 48),(R (R Z7316 u55 55) u119 119),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3456,(R (R Z7828 u55 55) u119 119),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3531,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1035,Z4575,Z1035,Z1035⟩,⟨Z1879,Z6962,Z1879,Z1879⟩,⟨(R (R u112 (R Z2487 u80 80) 112) u128 128),Z7363,(R (R u112 (R Z2487 u80 80) 112) u128 128),(R (R u112 (R Z2487 u80 80) 112) u128 128)⟩⟩,⟨⟨Z300,Z3738,Z300,Z300⟩,⟨(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),Z4946,(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57)⟩,⟨(R Z2028 u119 119),(R (R Z7064 u55 55) u119 119),(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨(R (R Z2865 u55 55) u64 64),(R (R Z7475 u55 55) u119 119),(R (R Z2865 u55 55) u64 64),(R (R Z2865 u55 55) u64 64)⟩⟩,⟨⟨Z560,Z4007,Z560,Z560⟩,⟨(R u85 Z1506 85),(R (R Z6748 u10 10) u74 74),(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨Z2191,(R (R Z7167 u55 55) u119 119),Z2191,Z2191⟩,⟨Z3080,Z7606,Z3080,Z3080⟩⟩,⟨⟨Z764,Z4303,Z764,Z764⟩,⟨(R (R Z1737 u2 2) u50 50),(R (R Z6865 u55 55) u119 119),(R (R Z1737 u2 2) u50 50),(R (R Z1737 u2 2) u50 50)⟩,⟨Z2330,(R (R Z7260 u10 10) u74 74),Z2330,Z2330⟩,⟨Z3317,Z7780,Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z159,Z3613,Z159,Z159⟩,⟨(R u85 Z1122 85),Z4635,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R (R Z1923 u69 69) u117 117),Z7002,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨Z2646,Z7386,Z2646,Z2646⟩⟩,⟨⟨Z336,Z3799,Z336,Z336⟩,⟨(R u25 Z1363 25),Z5211,(R u25 Z1363 25),(R u25 Z1363 25)⟩,⟨(R u112 Z2067 112),(R (R Z7091 u55 55) u119 119),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R Z2942 u89 89),(R (R Z7497 u55 55) u119 119),(R Z2942 u89 89),(R Z2942 u89 89)⟩⟩,⟨⟨(R Z616 u80 80),Z4079,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u96 Z1548 96),(R (R Z6775 u55 55) u119 119),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2224,(R (R Z7185 u10 10) u74 74),Z2224,Z2224⟩,⟨Z3115,(R (R Z7628 u55 55) u119 119),Z3115,Z3115⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4371,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1796,Z6885,Z1796,Z1796⟩,⟨Z2347,(R (R Z7276 u10 10) u74 74),Z2347,Z2347⟩,⟨Z3352,Z7798,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z193,Z3645,Z193,Z193⟩,⟨(R u85 Z1175 85),Z4688,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z1958,Z7020,Z1958,Z1958⟩,⟨(R Z2677 u114 114),Z7414,(R Z2677 u114 114),(R Z2677 u114 114)⟩⟩,⟨⟨Z382,Z3847,Z382,Z382⟩,⟨(R Z1407 u89 89),Z5459,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨Z2115,Z7132,Z2115,Z2115⟩,⟨(R Z2996 u114 114),Z7537,(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨Z651,Z4163,Z651,Z651⟩,⟨(R u96 Z1600 96),Z6808,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2240,(R (R Z7205 u10 10) u74 74),Z2240,Z2240⟩,⟨(R Z3153 u117 117),(R (R Z7744 u55 55) u119 119),(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨Z979,Z4435,Z979,Z979⟩,⟨Z1822,(R (R Z6908 u10 10) u74 74),Z1822,Z1822⟩,⟨(R u112 Z2386 112),(R (R Z7292 u10 10) u74 74),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3432,(R (R Z7814 u55 55) u119 119),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R Z273 u2 2),Z3679,(R Z273 u2 2),(R Z273 u2 2)⟩,⟨(R u32 Z1221 32),Z4785,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1977,(R (R Z7045 u10 10) u74 74),Z1977,Z1977⟩,⟨Z2754,Z7453,Z2754,Z2754⟩⟩,⟨⟨Z519,Z3869,Z519,Z519⟩,⟨(R u96 Z1450 96),Z6724,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2157,Z7149,Z2157,Z2157⟩,⟨Z3042,(R (R Z7561 u55 55) u119 119),Z3042,Z3042⟩⟩,⟨⟨(R (R Z697 u10 10) u16 16),Z4236,(R (R Z697 u10 10) u16 16),(R (R Z697 u10 10) u16 16)⟩,⟨(R u96 Z1652 96),Z6847,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2280 112),(R (R (R (R Z7223 u10 10) u55 55) u74 74) u119 119),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R Z3206 u128 128),(R (R Z7764 u55 55) u119 119),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z1014,Z4496,Z1014,Z1014⟩,⟨Z1856,Z6933,Z1856,Z1856⟩,⟨(R u112 Z2429 112),Z7324,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3465,(R (R Z7838 u55 55) u119 119),Z3465,Z3465⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),Z3493,(R (R Z7844 u55 55) u119 119),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17)⟩,⟨Z1021,Z4519,Z1021,Z1021⟩,⟨Z1863,Z6940,Z1863,Z1863⟩,⟨(R u112 Z2434 112),Z7331,(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨Z288,Z3701,Z288,Z288⟩,⟨(R u96 Z1238 96),Z4844,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2004,(R (R Z7050 u10 10) u74 74),Z2004,Z2004⟩,⟨Z2774,Z7458,Z2774,Z2774⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z3878,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1458 96),Z6733,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2167,(R (R Z7154 u55 55) u119 119),Z2167,Z2167⟩,⟨Z3048,Z7590,Z3048,Z3048⟩⟩,⟨⟨(R (R Z723 u74 74) u80 80),Z4255,(R (R Z723 u74 74) u80 80),(R (R Z723 u74 74) u80 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6852 u55 55) u119 119),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2292,(R (R Z7249 u10 10) u74 74),Z2292,Z2292⟩,⟨Z3223,Z7769,Z3223,Z3223⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3559,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1040,Z4599,Z1040,Z1040⟩,⟨Z1887,(R (R Z6967 u55 55) u119 119),Z1887,Z1887⟩,⟨(R u113 Z2518 113),Z7371,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z314,Z3761,Z314,Z314⟩,⟨(R Z1333 u10 10),Z5001,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u48 Z2038 48),Z7072,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R (R Z2887 u119 119) u128 128),Z7480,(R (R Z2887 u119 119) u128 128),(R (R Z2887 u119 119) u128 128)⟩⟩,⟨⟨Z565,Z4027,Z565,Z565⟩,⟨Z1519,(R (R Z6755 u10 10) u74 74),Z1519,Z1519⟩,⟨Z2204,Z7172,Z2204,Z2204⟩,⟨Z3088,Z7611,Z3088,Z3088⟩⟩,⟨⟨Z770,Z4323,Z770,Z770⟩,⟨(R Z1759 u114 114),Z6872,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨Z2335,(R (R Z7265 u10 10) u74 74),Z2335,Z2335⟩,⟨Z3322,Z7785,Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z178,Z3618,Z178,Z178⟩,⟨(R u85 Z1128 85),Z4652,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨Z1934,Z7007,Z1934,Z1934⟩,⟨Z2659,Z7395,Z2659,Z2659⟩⟩,⟨⟨(R Z348 u69 69),Z3811,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u25 Z1375 25),Z5242,(R u25 Z1375 25),(R u25 Z1375 25)⟩,⟨(R u112 Z2076 112),Z7099,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2965,Z7523,Z2965,Z2965⟩⟩,⟨⟨Z628,Z4107,Z628,Z628⟩,⟨(R u96 Z1559 96),Z6787,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2229,(R (R Z7192 u10 10) u74 74),Z2229,Z2229⟩,⟨(R Z3126 u57 57),Z7733,(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩,⟨⟨(R (R Z932 u81 81) u114 114),Z4391,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨Z1808,Z6894,Z1808,Z1808⟩,⟨(R u48 Z2352 48),(R (R Z7281 u10 10) u74 74),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3375,Z7803,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3654,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u85 Z1188 85),Z4704,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z1966,(R (R Z7027 u55 55) u119 119),Z1966,Z1966⟩,⟨(R u49 Z2698 49),Z7421,(R u49 Z2698 49),(R u49 Z2698 49)⟩⟩,⟨⟨(R Z400 u80 80),Z3854,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1413,Z5592,Z1413,Z1413⟩,⟨Z2128,Z7137,Z2128,Z2128⟩,⟨Z3006,Z7543,Z3006,Z3006⟩⟩,⟨⟨Z663,Z4179,Z663,Z663⟩,⟨(R u96 Z1605 96),(R (R Z6814 u55 55) u119 119),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2249 48),(R (R Z7210 u10 10) u74 74),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3163,(R (R Z7750 u55 55) u119 119),Z3163,Z3163⟩⟩,⟨⟨(R Z985 u81 81),Z4459,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1843,(R (R (R (R Z6913 u10 10) u55 55) u74 74) u119 119),Z1843,Z1843⟩,⟨Z2401,(R (R Z7303 u55 55) u119 119),Z2401,Z2401⟩,⟨Z3443,(R (R Z7819 u55 55) u119 119),Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3500,(R (R Z7849 u55 55) u119 119),(R u65 Z25 65)⟩,⟨Z1025,Z4539,Z1025,Z1025⟩,⟨Z1867,Z6944,Z1867,Z1867⟩,⟨(R (R u48 (R Z2471 u16 16) 48) u64 64),Z7356,(R (R u48 (R Z2471 u16 16) 48) u64 64),(R (R u48 (R Z2471 u16 16) 48) u64 64)⟩⟩,⟨⟨Z292,Z3708,Z292,Z292⟩,⟨(R u96 Z1245 96),Z4879,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2016,Z7054,Z2016,Z2016⟩,⟨(R (R Z2781 u114 114) u117 117),Z7468,(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩⟩,⟨⟨Z548,Z3886,Z548,Z548⟩,⟨(R u25 Z1473 25),Z6740,(R u25 Z1473 25),(R u25 Z1473 25)⟩,⟨Z2179,(R (R Z7159 u55 55) u119 119),Z2179,Z2179⟩,⟨Z3052,Z7598,Z3052,Z3052⟩⟩,⟨⟨Z741,Z4275,Z741,Z741⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6857,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2314,(R (R (R (R Z7253 u10 10) u55 55) u74 74) u119 119),Z2314,Z2314⟩,⟨Z3250,Z7773,Z3250,Z3250⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3569,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z4611,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨Z1894,Z6993,Z1894,Z1894⟩,⟨(R u113 Z2605 113),Z7375,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z321 u3 3),Z3767,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨(R Z1355 u89 89),Z5091,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u48 Z2047 48),Z7077,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R Z2892 u128 128),(R (R Z7484 u55 55) u119 119),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨Z599,Z4043,Z599,Z599⟩,⟨(R u32 Z1523 32),(R (R Z6759 u10 10) u74 74),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2211,(R (R Z7178 u10 10) u74 74),Z2211,Z2211⟩,⟨(R Z3099 u128 128),(R (R Z7619 u55 55) u119 119),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R Z774 u80 80),Z4339,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1763 u114 114),(R (R Z6878 u55 55) u119 119),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2340,(R (R Z7269 u10 10) u74 74),Z2340,Z2340⟩,⟨Z3326,(R (R Z7791 u55 55) u119 119),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z186,Z3633,Z186,Z186⟩,⟨Z1137,Z4663,Z1137,Z1137⟩,⟨Z1948,(R (R Z7012 u55 55) u119 119),Z1948,Z1948⟩,⟨Z2663,Z7403,Z2663,Z2663⟩⟩,⟨⟨Z353,Z3823,Z353,Z353⟩,⟨Z1394,Z5330,Z1394,Z1394⟩,⟨(R Z2105 u9 9),Z7104,(R Z2105 u9 9),(R Z2105 u9 9)⟩,⟨Z2975,Z7529,Z2975,Z2975⟩⟩,⟨⟨Z638,Z4127,Z638,Z638⟩,⟨(R u32 Z1573 32),Z6791,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2233,(R (R Z7196 u10 10) u74 74),Z2233,Z2233⟩,⟨(R Z3131 u57 57),(R (R Z7737 u55 55) u119 119),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z4407,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1812,Z6899,Z1812,Z1812⟩,⟨(R u48 Z2363 48),(R (R Z7285 u10 10) u74 74),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3385,Z7807,Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z257,Z3661,Z257,Z257⟩,⟨(R u32 Z1203 32),Z4715,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1970,Z7036,Z1970,Z1970⟩,⟨Z2738,Z7446,Z2738,Z2738⟩⟩,⟨⟨(R Z405 u80 80),Z3858,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R u32 Z1426 32),Z5694,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2134,Z7142,Z2134,Z2134⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R Z7548 u55 55) u119 119),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R Z669 u69 69),Z4207,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1624,Z6839,Z1624,Z1624⟩,⟨(R u48 Z2260 48),(R (R Z7214 u10 10) u74 74),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3189,(R (R Z7755 u55 55) u119 119),Z3189,Z3189⟩⟩,⟨⟨Z990,Z4468,Z990,Z990⟩,⟨Z1847,Z6917,Z1847,Z1847⟩,⟨(R u48 Z2405 48),Z7310,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3452,Z7824,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3510,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1030,Z4555,Z1030,Z1030⟩,⟨Z1871,(R (R Z6955 u55 55) u119 119),Z1871,Z1871⟩,⟨(R u112 Z2477 112),Z7360,(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨(R Z296 u69 69),Z3722,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u25 (R (R Z1275 u9 9) u17 17) 25),Z4938,(R u25 (R (R Z1275 u9 9) u17 17) 25),(R u25 (R (R Z1275 u9 9) u17 17) 25)⟩,⟨Z2025,Z7060,Z2025,Z2025⟩,⟨(R (R Z2785 u114 114) u117 117),Z7472,(R (R Z2785 u114 114) u117 117),(R (R Z2785 u114 114) u117 117)⟩⟩,⟨⟨Z556,Z3987,Z556,Z556⟩,⟨(R u85 Z1500 85),Z6745,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨(R Z2187 u74 74),(R (R Z7163 u55 55) u119 119),(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨(R Z3075 u64 64),Z7603,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z761,Z4291,Z761,Z761⟩,⟨(R Z1734 u2 2),Z6862,(R Z1734 u2 2),(R Z1734 u2 2)⟩,⟨Z2327,(R (R Z7257 u10 10) u74 74),Z2327,Z2327⟩,⟨(R Z3260 u128 128),Z7777,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3594,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1095,Z4624,Z1095,Z1095⟩,⟨(R Z1919 u69 69),(R (R Z6997 u55 55) u119 119),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R Z2626 u119 119),Z7381,(R Z2626 u119 119),(R Z2626 u119 119)⟩⟩,⟨⟨Z333,Z3774,Z333,Z333⟩,⟨(R Z1359 u74 74),Z5129,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R u112 Z2061 112),Z7082,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u113 Z2930 113),Z7491,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R (R Z612 u74 74) u80 80),Z4063,(R (R Z612 u74 74) u80 80),(R (R Z612 u74 74) u80 80)⟩,⟨(R u32 Z1535 32),(R (R Z6763 u10 10) u74 74),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2218,(R (R Z7182 u10 10) u74 74),Z2218,Z2218⟩,⟨Z3105,Z7625,Z3105,Z3105⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4359,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R (R Z1788 u3 3) u51 51),Z6882,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨Z2344,(R (R Z7273 u10 10) u74 74),Z2344,Z2344⟩,⟨Z3335,Z7795,Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z190,Z3641,Z190,Z190⟩,⟨Z1148,Z4676,Z1148,Z1148⟩,⟨Z1955,Z7016,Z1955,Z1955⟩,⟨Z2674,Z7408,Z2674,Z2674⟩⟩,⟨⟨(R Z377 u16 16),Z3830,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1404,Z5436,Z1404,Z1404⟩,⟨Z2110,Z7129,Z2110,Z2110⟩,⟨Z2991,Z7533,Z2991,Z2991⟩⟩,⟨⟨(R Z644 u9 9),Z4147,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u32 Z1580 32),Z6798,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2237,(R (R Z7200 u10 10) u74 74),Z2237,Z2237⟩,⟨Z3147,Z7741,Z3147,Z3147⟩⟩,⟨⟨Z967,Z4423,Z967,Z967⟩,⟨Z1817,(R (R Z6903 u10 10) u74 74),Z1817,Z1817⟩,⟨(R u112 Z2377 112),(R (R (R (R Z7289 u10 10) u55 55) u74 74) u119 119),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3427,Z7811,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R Z268 u2 2),Z3670,(R Z268 u2 2),(R Z268 u2 2)⟩,⟨(R u32 Z1216 32),Z4731,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1974,(R (R Z7040 u10 10) u74 74),Z1974,Z1974⟩,⟨Z2748,Z7450,Z2748,Z2748⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z3864,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R u96 Z1444 96),Z6716,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2141,Z7146,Z2141,Z2141⟩,⟨Z3033,Z7556,Z3033,Z3033⟩⟩,⟨⟨Z680,Z4223,Z680,Z680⟩,⟨(R u96 Z1645 96),(R (R Z6844 u55 55) u119 119),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2274 112),(R (R Z7220 u10 10) u74 74),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3202,(R (R Z7759 u55 55) u119 119),Z3202,Z3202⟩⟩,⟨⟨Z999,Z4487,Z999,Z999⟩,⟨Z1852,Z6929,Z1852,Z1852⟩,⟨(R u48 Z2409 48),Z7318,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3458,(R (R Z7829 u55 55) u119 119),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3534,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1036,Z4579,Z1036,Z1036⟩,⟨Z1880,Z6963,Z1880,Z1880⟩,⟨(R u49 Z2500 49),Z7364,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z304,Z3756,Z304,Z304⟩,⟨Z1307,Z4969,Z1307,Z1307⟩,⟨(R Z2029 u119 119),Z7065,(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨(R Z2866 u64 64),Z7476,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z561,Z4011,Z561,Z561⟩,⟨(R u85 Z1507 85),(R (R Z6749 u10 10) u74 74),(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨Z2193,(R (R Z7168 u55 55) u119 119),Z2193,Z2193⟩,⟨Z3081,Z7607,Z3081,Z3081⟩⟩,⟨⟨Z765,Z4307,Z765,Z765⟩,⟨Z1749,Z6866,Z1749,Z1749⟩,⟨Z2331,(R (R (R (R Z7261 u10 10) u55 55) u74 74) u119 119),Z2331,Z2331⟩,⟨Z3318,Z7781,Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z160,Z3614,Z160,Z160⟩,⟨(R u85 Z1124 85),Z4639,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z1924,Z7003,Z1924,Z1924⟩,⟨Z2647,(R (R Z7388 u55 55) u119 119),Z2647,Z2647⟩⟩,⟨⟨Z343,Z3800,Z343,Z343⟩,⟨(R u25 Z1371 25),Z5217,(R u25 Z1371 25),(R u25 Z1371 25)⟩,⟨(R u112 Z2070 112),Z7092,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2946,Z7498,Z2946,Z2946⟩⟩,⟨⟨(R (R Z617 u74 74) u80 80),Z4083,(R (R Z617 u74 74) u80 80),(R (R Z617 u74 74) u80 80)⟩,⟨(R u96 Z1549 96),Z6777,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2225,(R (R Z7186 u10 10) u74 74),Z2225,Z2225⟩,⟨Z3119,(R (R Z7629 u55 55) u119 119),Z3119,Z3119⟩⟩,⟨⟨Z920,Z4375,Z920,Z920⟩,⟨Z1797,Z6886,Z1797,Z1797⟩,⟨Z2348,(R (R Z7277 u10 10) u74 74),Z2348,Z2348⟩,⟨Z3357,(R (R Z7799 u55 55) u119 119),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3647,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u85 Z1177 85),Z4691,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z1959,(R (R Z7023 u55 55) u119 119),Z1959,Z1959⟩,⟨(R Z2678 u114 114),Z7416,(R Z2678 u114 114),(R Z2678 u114 114)⟩⟩,⟨⟨Z385,Z3848,Z385,Z385⟩,⟨(R Z1408 u89 89),Z5491,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2116,(R (R Z7133 u55 55) u119 119),Z2116,Z2116⟩,⟨(R Z2997 u114 114),Z7539,(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨Z654,Z4164,Z654,Z654⟩,⟨(R u96 Z1601 96),Z6809,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2241,(R (R Z7206 u10 10) u74 74),Z2241,Z2241⟩,⟨(R Z3155 u117 117),Z7745,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z980,Z4444,Z980,Z980⟩,⟨Z1828,(R (R Z6909 u10 10) u74 74),Z1828,Z1828⟩,⟨(R u112 Z2387 112),Z7298,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3433,Z7815,Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z284,Z3680,Z284,Z284⟩,⟨(R u96 Z1229 96),Z4789,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z1978,(R (R Z7046 u10 10) u74 74),Z1978,Z1978⟩,⟨(R Z2755 u50 50),Z7454,(R Z2755 u50 50),(R Z2755 u50 50)⟩⟩,⟨⟨Z522,Z3870,Z522,Z522⟩,⟨(R u96 Z1451 96),(R (R Z6727 u55 55) u119 119),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R Z2158 u10 10),Z7150,(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨Z3043,(R (R Z7562 u55 55) u119 119),Z3043,Z3043⟩⟩,⟨⟨Z705,Z4239,Z705,Z705⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),Z6848,(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,⟨(R u112 Z2281 112),(R (R Z7224 u10 10) u74 74),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R Z3207 u128 128),(R (R Z7765 u55 55) u119 119),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z1016,Z4499,Z1016,Z1016⟩,⟨Z1857,Z6936,Z1857,Z1857⟩,⟨(R u112 Z2430 112),Z7325,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3467,(R (R Z7839 u55 55) u119 119),Z3467,Z3467⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3495,(R (R Z7845 u55 55) u119 119),(R u65 Z19 65)⟩,⟨Z1022,Z4527,Z1022,Z1022⟩,⟨Z1864,Z6941,Z1864,Z1864⟩,⟨(R u112 Z2435 112),Z7353,(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨Z289,Z3703,Z289,Z289⟩,⟨(R u96 Z1241 96),Z4845,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2007,(R (R Z7051 u10 10) u74 74),Z2007,Z2007⟩,⟨Z2775,Z7459,Z2775,Z2775⟩⟩,⟨⟨Z541,Z3879,Z541,Z541⟩,⟨Z1463,Z6734,Z1463,Z1463⟩,⟨Z2168,Z7155,Z2168,Z2168⟩,⟨Z3049,Z7591,Z3049,Z3049⟩⟩,⟨⟨Z724,Z4259,Z724,Z724⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6853,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2295,(R (R Z7250 u10 10) u74 74),Z2295,Z2295⟩,⟨(R (R Z3235 u55 55) u64 64),Z7770,(R (R Z3235 u55 55) u64 64),(R (R Z3235 u55 55) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3560,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1041,Z4603,Z1041,Z1041⟩,⟨Z1891,Z6969,Z1891,Z1891⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u117 117),Z7372,(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u117 117),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u117 117)⟩⟩,⟨⟨Z315,Z3763,Z315,Z315⟩,⟨Z1348,Z5014,Z1348,Z1348⟩,⟨(R u48 Z2041 48),Z7073,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R (R Z2888 u119 119) u128 128),Z7481,(R (R Z2888 u119 119) u128 128),(R (R Z2888 u119 119) u128 128)⟩⟩,⟨⟨(R (R Z588 u10 10) u16 16),Z4031,(R (R Z588 u10 10) u16 16),(R (R Z588 u10 10) u16 16)⟩,⟨(R u32 Z1520 32),(R (R Z6756 u10 10) u74 74),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2205,(R (R Z7173 u10 10) u74 74),Z2205,Z2205⟩,⟨Z3092,(R (R Z7614 u55 55) u119 119),Z3092,Z3092⟩⟩,⟨⟨(R Z771 u80 80),Z4327,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1760,Z6873,Z1760,Z1760⟩,⟨Z2336,(R (R Z7266 u10 10) u74 74),Z2336,Z2336⟩,⟨Z3323,(R (R Z7787 u55 55) u119 119),Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z179,Z3619,Z179,Z179⟩,⟨(R u85 Z1129 85),Z4656,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z1943,Z7009,Z1943,Z1943⟩,⟨Z2660,Z7396,Z2660,Z2660⟩⟩,⟨⟨(R Z349 u69 69),Z3813,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u25 Z1376 25),Z5252,(R u25 Z1376 25),(R u25 Z1376 25)⟩,⟨Z2079,Z7100,Z2079,Z2079⟩,⟨(R (R Z2968 u50 50) u57 57),Z7524,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z632,Z4111,Z632,Z632⟩,⟨(R u96 Z1560 96),Z6788,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2230,(R (R Z7193 u10 10) u74 74),Z2230,Z2230⟩,⟨(R Z3127 u57 57),Z7734,(R Z3127 u57 57),(R Z3127 u57 57)⟩⟩,⟨⟨(R (R Z933 u81 81) u114 114),Z4399,(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨Z1809,Z6895,Z1809,Z1809⟩,⟨(R u48 Z2359 48),(R (R Z7282 u10 10) u74 74),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3378,(R (R Z7804 u55 55) u119 119),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3656,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1191,Z4707,Z1191,Z1191⟩,⟨Z1967,(R (R Z7031 u55 55) u119 119),Z1967,Z1967⟩,⟨(R (R Z2705 u21 21) u55 55),Z7422,(R (R Z2705 u21 21) u55 55),(R (R Z2705 u21 21) u55 55)⟩⟩,⟨⟨(R Z401 u80 80),Z3855,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u32 Z1420 32),Z5603,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2130,Z7138,Z2130,Z2130⟩,⟨Z3009,Z7544,Z3009,Z3009⟩⟩,⟨⟨(R Z665 u69 69),Z4191,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u96 Z1606 96),Z6815,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2253 48),(R (R (R (R Z7211 u10 10) u55 55) u74 74) u119 119),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R Z3181 u64 64),Z7752,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R Z986 u81 81),Z4460,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1844,(R (R Z6914 u10 10) u74 74),Z1844,Z1844⟩,⟨(R u48 Z2402 48),Z7304,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3445,Z7820,Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3503,(R (R Z7850 u55 55) u119 119),(R u65 Z27 65)⟩,⟨Z1027,Z4543,Z1027,Z1027⟩,⟨Z1868,Z6945,Z1868,Z1868⟩,⟨(R u112 Z2472 112),Z7357,(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z293,Z3710,Z293,Z293⟩,⟨(R u96 Z1247 96),Z4880,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2018,Z7055,Z2018,Z2018⟩,⟨(R (R Z2782 u114 114) u117 117),Z7469,(R (R Z2782 u114 114) u117 117),(R (R Z2782 u114 114) u117 117)⟩⟩,⟨⟨Z550,Z3975,Z550,Z550⟩,⟨(R u25 Z1479 25),Z6741,(R u25 Z1479 25),(R u25 Z1479 25)⟩,⟨(R Z2184 u74 74),Z7160,(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨Z3054,Z7600,Z3054,Z3054⟩⟩,⟨⟨(R Z747 u16 16),Z4279,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6859 u55 55) u119 119),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2315,(R (R Z7254 u10 10) u74 74),Z2315,Z2315⟩,⟨Z3253,Z7774,Z3253,Z3253⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3579,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z4615,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨Z1896,Z6994,Z1896,Z1896⟩,⟨(R u113 Z2615 113),Z7378,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z322 u3 3),Z3769,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨(R (R Z1356 u74 74) u89 89),Z5097,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R u48 Z2048 48),(R (R Z7078 u55 55) u119 119),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u113 Z2921 113),(R (R Z7485 u55 55) u119 119),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z600,Z4047,Z600,Z600⟩,⟨(R u32 Z1530 32),(R (R (R (R Z6760 u10 10) u55 55) u74 74) u119 119),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2212,(R (R Z7179 u10 10) u74 74),Z2212,Z2212⟩,⟨(R Z3101 u128 128),Z7621,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R Z775 u80 80),Z4343,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1765,(R (R Z6879 u55 55) u119 119),Z1765,Z1765⟩,⟨Z2341,(R (R Z7270 u10 10) u74 74),Z2341,Z2341⟩,⟨Z3327,(R (R Z7792 u55 55) u119 119),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z187,Z3635,Z187,Z187⟩,⟨Z1140,Z4664,Z1140,Z1140⟩,⟨Z1951,Z7013,Z1951,Z1951⟩,⟨Z2671,Z7404,Z2671,Z2671⟩⟩,⟨⟨Z354,Z3826,Z354,Z354⟩,⟨Z1395,Z5357,Z1395,Z1395⟩,⟨(R (R Z2107 u9 9) u57 57),Z7105,(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨Z2978,Z7530,Z2978,Z2978⟩⟩,⟨⟨(R Z640 u9 9),Z4135,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u32 Z1574 32),Z6792,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2234,(R (R Z7197 u10 10) u74 74),Z2234,Z2234⟩,⟨Z3134,Z7738,Z3134,Z3134⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4411,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1813,Z6900,Z1813,Z1813⟩,⟨(R u48 Z2364 48),(R (R Z7286 u10 10) u74 74),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3395,(R (R Z7808 u55 55) u119 119),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z262,Z3663,Z262,Z262⟩,⟨(R u32 Z1206 32),Z4719,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1971,(R (R Z7037 u10 10) u74 74),Z1971,Z1971⟩,⟨Z2742,Z7447,Z2742,Z2742⟩⟩,⟨⟨(R u65 Z443 65),Z3860,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u32 Z1431 32),Z5706,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2135,Z7143,Z2135,Z2135⟩,⟨Z3028,Z7550,Z3028,Z3028⟩⟩,⟨⟨(R Z670 u69 69),Z4211,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R (R u32 (R Z1642 u16 16) 32) u64 64),Z6840,(R (R u32 (R Z1642 u16 16) 32) u64 64),(R (R u32 (R Z1642 u16 16) 32) u64 64)⟩,⟨(R u48 Z2261 48),(R (R Z7217 u10 10) u74 74),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3190,Z7756,Z3190,Z3190⟩⟩,⟨⟨Z991,Z4475,Z991,Z991⟩,⟨Z1848,Z6922,Z1848,Z1848⟩,⟨(R u48 Z2406 48),Z7312,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3454,Z7825,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3528,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1031,Z4563,Z1031,Z1031⟩,⟨Z1874,Z6957,Z1874,Z1874⟩,⟨(R u112 Z2478 112),Z7361,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨(R Z297 u69 69),Z3724,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),Z4940,(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57)⟩,⟨(R Z2026 u119 119),Z7062,(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨Z2840,Z7473,Z2840,Z2840⟩⟩,⟨⟨Z557,Z3991,Z557,Z557⟩,⟨(R u85 Z1501 85),Z6746,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R Z2188 u74 74),Z7164,(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨(R Z3077 u64 64),Z7604,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z762,Z4296,Z762,Z762⟩,⟨(R (R Z1735 u2 2) u50 50),Z6863,(R (R Z1735 u2 2) u50 50),(R (R Z1735 u2 2) u50 50)⟩,⟨Z2328,(R (R Z7258 u10 10) u74 74),Z2328,Z2328⟩,⟨(R (R Z3261 u119 119) u128 128),(R (R Z7778 u55 55) u119 119),(R (R Z3261 u119 119) u128 128),(R (R Z3261 u119 119) u128 128)⟩⟩⟩,⟨⟨⟨Z141,Z3595,Z141,Z141⟩,⟨Z1114,Z4627,Z1114,Z1114⟩,⟨(R (R Z1920 u69 69) u117 117),Z7000,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨Z2628,(R (R Z7384 u55 55) u119 119),Z2628,Z2628⟩⟩,⟨⟨Z334,Z3793,Z334,Z334⟩,⟨Z1360,Z5196,Z1360,Z1360⟩,⟨(R u112 Z2064 112),Z7087,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u113 Z2933 113),Z7493,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R Z613 u74 74) u80 80),Z4067,(R (R Z613 u74 74) u80 80),(R (R Z613 u74 74) u80 80)⟩,⟨(R u96 Z1546 96),Z6771,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2219,(R (R Z7183 u10 10) u74 74),Z2219,Z2219⟩,⟨Z3108,Z7626,Z3108,Z3108⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4363,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R (R Z1789 u3 3) u51 51),Z6883,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨Z2345,(R (R (R (R Z7274 u10 10) u55 55) u74 74) u119 119),Z2345,Z2345⟩,⟨Z3339,Z7796,Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z191,Z3642,Z191,Z191⟩,⟨Z1165,Z4679,Z1165,Z1165⟩,⟨Z1956,(R (R Z7018 u55 55) u119 119),Z1956,Z1956⟩,⟨(R Z2675 u114 114),Z7409,(R Z2675 u114 114),(R Z2675 u114 114)⟩⟩,⟨⟨(R Z378 u16 16),Z3831,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1405,Z5440,Z1405,Z1405⟩,⟨Z2112,Z7130,Z2112,Z2112⟩,⟨(R Z2993 u114 114),(R (R Z7535 u55 55) u119 119),(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨Z648,Z4151,Z648,Z648⟩,⟨(R u32 Z1582 32),Z6799,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2238,(R (R Z7201 u10 10) u74 74),Z2238,Z2238⟩,⟨Z3150,Z7742,Z3150,Z3150⟩⟩,⟨⟨Z968,Z4424,Z968,Z968⟩,⟨Z1818,(R (R Z6904 u10 10) u74 74),Z1818,Z1818⟩,⟨(R u112 Z2378 112),(R (R Z7290 u10 10) u74 74),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3428,(R (R Z7812 u55 55) u119 119),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3674,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨(R u32 Z1218 32),Z4737,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1975,(R (R Z7043 u10 10) u74 74),Z1975,Z1975⟩,⟨Z2749,Z7451,Z2749,Z2749⟩⟩,⟨⟨Z512,Z3866,Z512,Z512⟩,⟨(R u96 Z1445 96),Z6718,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2142,Z7147,Z2142,Z2142⟩,⟨Z3035,(R (R Z7557 u55 55) u119 119),Z3035,Z3035⟩⟩,⟨⟨(R (R Z694 u10 10) u16 16),Z4227,(R (R Z694 u10 10) u16 16),(R (R Z694 u10 10) u16 16)⟩,⟨(R u96 Z1648 96),Z6845,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2275 112),(R (R Z7221 u10 10) u74 74),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3204,Z7762,Z3204,Z3204⟩⟩,⟨⟨Z1001,Z4491,Z1001,Z1001⟩,⟨Z1853,Z6930,Z1853,Z1853⟩,⟨(R u48 Z2411 48),Z7322,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3460,(R (R Z7833 u55 55) u119 119),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3540,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1037,Z4583,Z1037,Z1037⟩,⟨Z1881,Z6964,Z1881,Z1881⟩,⟨(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),(R (R Z7366 u55 55) u119 119),(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57)⟩⟩,⟨⟨Z308,Z3758,Z308,Z308⟩,⟨(R u25 Z1309 25),Z4979,(R u25 Z1309 25),(R u25 Z1309 25)⟩,⟨Z2030,Z7066,Z2030,Z2030⟩,⟨Z2878,Z7477,Z2878,Z2878⟩⟩,⟨⟨Z562,Z4015,Z562,Z562⟩,⟨Z1508,(R (R Z6750 u10 10) u74 74),Z1508,Z1508⟩,⟨Z2200,(R (R Z7169 u55 55) u119 119),Z2200,Z2200⟩,⟨Z3082,(R (R Z7608 u55 55) u119 119),Z3082,Z3082⟩⟩,⟨⟨Z766,Z4311,Z766,Z766⟩,⟨Z1751,Z6867,Z1751,Z1751⟩,⟨Z2332,(R (R Z7262 u10 10) u74 74),Z2332,Z2332⟩,⟨Z3319,Z7782,Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z161,Z3615,Z161,Z161⟩,⟨(R u85 Z1125 85),Z4643,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨Z1925,Z7004,Z1925,Z1925⟩,⟨Z2648,(R (R Z7392 u55 55) u119 119),Z2648,Z2648⟩⟩,⟨⟨Z344,Z3806,Z344,Z344⟩,⟨(R u25 Z1372 25),Z5235,(R u25 Z1372 25),(R u25 Z1372 25)⟩,⟨(R u112 Z2071 112),Z7093,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2958,Z7499,Z2958,Z2958⟩⟩,⟨⟨Z618,Z4087,Z618,Z618⟩,⟨(R u96 Z1556 96),Z6784,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2226,(R (R Z7187 u10 10) u74 74),Z2226,Z2226⟩,⟨Z3120,Z7630,Z3120,Z3120⟩⟩,⟨⟨Z921,Z4379,Z921,Z921⟩,⟨Z1798,Z6888,Z1798,Z1798⟩,⟨(R u48 Z2349 48),(R (R Z7278 u10 10) u74 74),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3359,Z7800,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3649,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1180,Z4695,Z1180,Z1180⟩,⟨Z1960,Z7024,Z1960,Z1960⟩,⟨(R Z2680 u114 114),Z7418,(R Z2680 u114 114),(R Z2680 u114 114)⟩⟩,⟨⟨Z386,Z3849,Z386,Z386⟩,⟨(R Z1409 u89 89),Z5492,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2121,Z7134,Z2121,Z2121⟩,⟨(R Z2998 u114 114),Z7540,(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z656,Z4167,Z656,Z656⟩,⟨(R u96 Z1602 96),Z6810,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2242,(R (R Z7207 u10 10) u74 74),Z2242,Z2242⟩,⟨(R Z3156 u117 117),Z7746,(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨Z981,Z4448,Z981,Z981⟩,⟨Z1834,(R (R Z6910 u10 10) u74 74),Z1834,Z1834⟩,⟨(R u112 Z2388 112),Z7300,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3434,Z7816,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z285,Z3684,Z285,Z285⟩,⟨(R u96 Z1232 96),Z4792,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z1990,(R (R Z7047 u10 10) u74 74),Z1990,Z1990⟩,⟨(R Z2756 u50 50),Z7455,(R Z2756 u50 50),(R Z2756 u50 50)⟩⟩,⟨⟨Z531,Z3872,Z531,Z531⟩,⟨(R u96 Z1452 96),Z6729,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R Z2162 u10 10),Z7151,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z3044,(R (R Z7563 u55 55) u119 119),Z3044,Z3044⟩⟩,⟨⟨Z706,Z4243,Z706,Z706⟩,⟨Z1659,Z6849,Z1659,Z1659⟩,⟨(R u112 Z2285 112),(R (R Z7225 u10 10) u74 74),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R Z3208 u128 128),Z7766,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z1017,Z4503,Z1017,Z1017⟩,⟨Z1858,Z6937,Z1858,Z1858⟩,⟨(R u112 Z2431 112),Z7327,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3488,Z7840,Z3488,Z3488⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3496,Z7847,(R u65 Z21 65)⟩,⟨Z1023,Z4531,Z1023,Z1023⟩,⟨Z1865,(R (R Z6942 u55 55) u119 119),Z1865,Z1865⟩,⟨(R u112 Z2436 112),Z7354,(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨Z290,Z3704,Z290,Z290⟩,⟨(R u96 Z1242 96),Z4860,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2010,(R (R Z7052 u10 10) u74 74),Z2010,Z2010⟩,⟨Z2776,Z7460,Z2776,Z2776⟩⟩,⟨⟨Z544,Z3880,Z544,Z544⟩,⟨Z1466,Z6738,Z1466,Z1466⟩,⟨Z2170,Z7156,Z2170,Z2170⟩,⟨Z3050,(R (R Z7593 u55 55) u119 119),Z3050,Z3050⟩⟩,⟨⟨Z735,Z4263,Z735,Z735⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6854,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2312,(R (R Z7251 u10 10) u74 74),Z2312,Z2312⟩,⟨(R (R Z3236 u55 55) u64 64),Z7771,(R (R Z3236 u55 55) u64 64),(R (R Z3236 u55 55) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3561,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u85 Z1070 85),Z4604,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1892,Z6970,Z1892,Z1892⟩,⟨(R u113 Z2603 113),(R (R Z7373 u55 55) u119 119),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z316,Z3764,Z316,Z316⟩,⟨Z1351,Z5058,Z1351,Z1351⟩,⟨(R u48 Z2044 48),Z7075,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R (R Z2890 u119 119) u128 128),Z7482,(R (R Z2890 u119 119) u128 128),(R (R Z2890 u119 119) u128 128)⟩⟩,⟨⟨(R Z590 u16 16),Z4035,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u32 Z1521 32),(R (R Z6757 u10 10) u74 74),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2209,(R (R Z7174 u10 10) u74 74),Z2209,Z2209⟩,⟨Z3093,Z7616,Z3093,Z3093⟩⟩,⟨⟨(R Z772 u80 80),Z4331,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1761 u114 114),(R (R Z6874 u55 55) u119 119),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨Z2338,(R (R Z7267 u10 10) u74 74),Z2338,Z2338⟩,⟨Z3324,Z7789,Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z182,Z3620,Z182,Z182⟩,⟨(R u85 Z1130 85),Z4659,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨Z1944,Z7010,Z1944,Z1944⟩,⟨Z2661,Z7397,Z2661,Z2661⟩⟩,⟨⟨(R Z350 u69 69),Z3816,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1380,Z5256,Z1380,Z1380⟩,⟨Z2083,Z7102,Z2083,Z2083⟩,⟨(R (R Z2970 u50 50) u57 57),Z7525,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z633,Z4119,Z633,Z633⟩,⟨(R u96 Z1561 96),(R (R Z6789 u55 55) u119 119),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2231,(R (R Z7194 u10 10) u74 74),Z2231,Z2231⟩,⟨(R Z3128 u57 57),Z7735,(R Z3128 u57 57),(R Z3128 u57 57)⟩⟩,⟨⟨(R (R Z934 u81 81) u114 114),Z4403,(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨Z1810,(R (R Z6897 u55 55) u119 119),Z1810,Z1810⟩,⟨(R u48 Z2360 48),(R (R (R (R Z7283 u10 10) u55 55) u74 74) u119 119),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3380,Z7805,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R Z218 u21 21),Z3658,(R Z218 u21 21),(R Z218 u21 21)⟩,⟨(R Z1199 u119 119),Z4708,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z1968,(R (R Z7032 u55 55) u119 119),Z1968,Z1968⟩,⟨Z2734,Z7444,Z2734,Z2734⟩⟩,⟨⟨(R Z403 u80 80),Z3856,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R u32 Z1424 32),Z5666,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2131,Z7139,Z2131,Z2131⟩,⟨Z3018,Z7545,Z3018,Z3018⟩⟩,⟨⟨(R Z666 u69 69),Z4199,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u96 Z1607 96),Z6816,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2255 48),(R (R Z7212 u10 10) u74 74),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R Z3182 u64 64),Z7753,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R Z988 u81 81),Z4463,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1845,(R (R Z6915 u10 10) u74 74),Z1845,Z1845⟩,⟨(R u48 Z2403 48),Z7305,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3446,Z7821,Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3505,(R (R Z7851 u55 55) u119 119),(R u65 Z32 65)⟩,⟨Z1028,Z4547,Z1028,Z1028⟩,⟨Z1869,Z6951,Z1869,Z1869⟩,⟨(R u112 Z2473 112),(R (R Z7358 u55 55) u119 119),(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨(R Z294 u69 69),Z3716,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1250,Z4921,Z1250,Z1250⟩,⟨Z2021,Z7058,Z2021,Z2021⟩,⟨(R (R Z2783 u114 114) u117 117),(R (R Z7470 u55 55) u119 119),(R (R Z2783 u114 114) u117 117),(R (R Z2783 u114 114) u117 117)⟩⟩,⟨⟨Z551,Z3979,Z551,Z551⟩,⟨(R u25 Z1485 25),Z6742,(R u25 Z1485 25),(R u25 Z1485 25)⟩,⟨(R Z2185 u74 74),Z7161,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3060,(R (R Z7601 u55 55) u119 119),Z3060,Z3060⟩⟩,⟨⟨(R Z748 u16 16),Z4283,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1712,Z6860,Z1712,Z1712⟩,⟨Z2319,(R (R Z7255 u10 10) u74 74),Z2319,Z2319⟩,⟨Z3256,Z7775,Z3256,Z3256⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3589,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z4619,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨Z1897,Z6995,Z1897,Z1897⟩,⟨(R u113 Z2616 113),(R (R Z7379 u55 55) u119 119),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z323 u3 3),Z3771,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R (R Z1357 u74 74) u89 89),Z5116,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨(R u48 Z2050 48),Z7079,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u113 Z2924 113),Z7486,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z601,Z4051,Z601,Z601⟩,⟨(R u32 Z1531 32),(R (R Z6761 u10 10) u74 74),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2214,(R (R Z7180 u10 10) u74 74),Z2214,Z2214⟩,⟨(R Z3103 u128 128),Z7622,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z883,Z4352,Z883,Z883⟩,⟨Z1770,(R (R Z6880 u55 55) u119 119),Z1770,Z1770⟩,⟨Z2342,(R (R Z7271 u10 10) u74 74),Z2342,Z2342⟩,⟨Z3328,(R (R Z7793 u55 55) u119 119),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z188,Z3637,Z188,Z188⟩,⟨Z1141,Z4668,Z1141,Z1141⟩,⟨Z1953,Z7014,Z1953,Z1953⟩,⟨Z2672,Z7406,Z2672,Z2672⟩⟩,⟨⟨Z356,Z3827,Z356,Z356⟩,⟨Z1396,Z5361,Z1396,Z1396⟩,⟨(R (R Z2108 u9 9) u57 57),Z7106,(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨Z2984,Z7531,Z2984,Z2984⟩⟩,⟨⟨(R Z641 u9 9),Z4139,(R Z641 u9 9),(R Z641 u9 9)⟩,⟨(R u32 Z1575 32),Z6793,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2235,(R (R (R (R Z7198 u10 10) u55 55) u74 74) u119 119),Z2235,Z2235⟩,⟨Z3138,Z7739,Z3138,Z3138⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4415,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1814,(R (R Z6901 u10 10) u74 74),Z1814,Z1814⟩,⟨(R u112 Z2375 112),(R (R (R (R Z7287 u10 10) u55 55) u74 74) u119 119),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3399,Z7809,Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z263,Z3665,Z263,Z263⟩,⟨(R u32 Z1212 32),Z4723,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1972,(R (R Z7038 u10 10) u74 74),Z1972,Z1972⟩,⟨Z2743,Z7448,Z2743,Z2743⟩⟩,⟨⟨(R u65 Z447 65),Z3861,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u32 Z1432 32),Z6713,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2136,Z7144,Z2136,Z2136⟩,⟨Z3031,Z7551,Z3031,Z3031⟩⟩,⟨⟨Z671,Z4215,Z671,Z671⟩,⟨(R u96 Z1643 96),Z6842,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2269 112),(R (R Z7218 u10 10) u74 74),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3191,Z7757,Z3191,Z3191⟩⟩,⟨⟨Z992,Z4479,Z992,Z992⟩,⟨Z1850,Z6924,Z1850,Z1850⟩,⟨(R u48 Z2407 48),Z7313,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3455,(R (R Z7827 u55 55) u119 119),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3530,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1034,Z4571,Z1034,Z1034⟩,⟨Z1875,Z6961,Z1875,Z1875⟩,⟨(R u112 Z2481 112),Z7362,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨(R Z298 u69 69),Z3733,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),Z4945,(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57)⟩,⟨(R Z2027 u119 119),Z7063,(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨(R (R Z2864 u55 55) u64 64),Z7474,(R (R Z2864 u55 55) u64 64),(R (R Z2864 u55 55) u64 64)⟩⟩,⟨⟨Z559,Z3995,Z559,Z559⟩,⟨Z1502,Z6747,Z1502,Z1502⟩,⟨Z2189,Z7166,Z2189,Z2189⟩,⟨(R Z3078 u64 64),Z7605,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z763,Z4299,Z763,Z763⟩,⟨(R (R Z1736 u2 2) u50 50),Z6864,(R (R Z1736 u2 2) u50 50),(R (R Z1736 u2 2) u50 50)⟩,⟨Z2329,(R (R Z7259 u10 10) u74 74),Z2329,Z2329⟩,⟨(R (R Z3262 u119 119) u128 128),Z7779,(R (R Z3262 u119 119) u128 128),(R (R Z3262 u119 119) u128 128)⟩⟩⟩,⟨⟨⟨Z158,Z3596,Z158,Z158⟩,⟨(R Z1119 u21 21),Z4632,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨(R (R Z1922 u69 69) u117 117),Z7001,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨Z2645,Z7385,Z2645,Z2645⟩⟩,⟨⟨Z335,Z3794,Z335,Z335⟩,⟨(R u25 Z1362 25),Z5202,(R u25 Z1362 25),(R u25 Z1362 25)⟩,⟨(R u112 Z2065 112),Z7089,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u113 Z2936 113),Z7496,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R (R Z614 u74 74) u80 80),Z4072,(R (R Z614 u74 74) u80 80),(R (R Z614 u74 74) u80 80)⟩,⟨(R u96 Z1547 96),Z6772,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2223,(R (R (R (R Z7184 u10 10) u55 55) u74 74) u119 119),Z2223,Z2223⟩,⟨Z3109,(R (R Z7627 u55 55) u119 119),Z3109,Z3109⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4367,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R (R Z1791 u3 3) u51 51),(R (R Z6884 u10 10) u74 74),(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨Z2346,(R (R Z7275 u10 10) u74 74),Z2346,Z2346⟩,⟨Z3351,Z7797,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z192,Z3644,Z192,Z192⟩,⟨(R (R Z1172 u21 21) u55 55),Z4683,(R (R Z1172 u21 21) u55 55),(R (R Z1172 u21 21) u55 55)⟩,⟨Z1957,Z7019,Z1957,Z1957⟩,⟨(R Z2676 u114 114),Z7410,(R Z2676 u114 114),(R Z2676 u114 114)⟩⟩,⟨⟨Z380,Z3842,Z380,Z380⟩,⟨Z1406,Z5441,Z1406,Z1406⟩,⟨Z2113,Z7131,Z2113,Z2113⟩,⟨(R Z2994 u114 114),Z7536,(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨Z650,Z4155,Z650,Z650⟩,⟨(R u96 Z1599 96),(R (R Z6802 u55 55) u119 119),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2239,(R (R Z7202 u10 10) u74 74),Z2239,Z2239⟩,⟨(R Z3152 u117 117),Z7743,(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨Z969,Z4427,Z969,Z969⟩,⟨Z1821,(R (R Z6907 u10 10) u74 74),Z1821,Z1821⟩,⟨(R u112 Z2385 112),(R (R Z7291 u10 10) u74 74),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3430,(R (R Z7813 u55 55) u119 119),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3677,(R Z272 u2 2),(R Z272 u2 2)⟩,⟨(R u32 Z1219 32),Z4744,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1976,(R (R Z7044 u10 10) u74 74),Z1976,Z1976⟩,⟨Z2750,Z7452,Z2750,Z2750⟩⟩,⟨⟨Z518,Z3868,Z518,Z518⟩,⟨(R u96 Z1446 96),Z6721,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2144,(R (R Z7148 u55 55) u119 119),Z2144,Z2144⟩,⟨Z3041,Z7560,Z3041,Z3041⟩⟩,⟨⟨(R Z695 u16 16),Z4231,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u96 Z1649 96),Z6846,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2279 112),(R (R Z7222 u10 10) u74 74),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R Z3205 u128 128),(R (R Z7763 u55 55) u119 119),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z1005,Z4492,Z1005,Z1005⟩,⟨Z1854,Z6931,Z1854,Z1854⟩,⟨(R u112 Z2428 112),Z7323,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3463,(R (R Z7837 u55 55) u119 119),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z3553,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z1038,Z4587,Z1038,Z1038⟩,⟨Z1885,Z6965,Z1885,Z1885⟩,⟨(R u113 Z2512 113),Z7368,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z309,Z3759,Z309,Z309⟩,⟨(R u25 Z1312 25),Z4985,(R u25 Z1312 25),(R u25 Z1312 25)⟩,⟨(R u48 Z2032 48),Z7067,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2879,Z7478,Z2879,Z2879⟩⟩,⟨⟨Z563,Z4019,Z563,Z563⟩,⟨(R u85 Z1512 85),(R (R Z6751 u10 10) u74 74),(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨Z2202,Z7170,Z2202,Z2202⟩,⟨Z3086,Z7609,Z3086,Z3086⟩⟩,⟨⟨Z767,Z4315,Z767,Z767⟩,⟨Z1753,(R (R Z6870 u55 55) u119 119),Z1753,Z1753⟩,⟨Z2333,(R (R Z7263 u10 10) u74 74),Z2333,Z2333⟩,⟨Z3320,(R (R Z7783 u55 55) u119 119),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3616,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u85 Z1126 85),Z4647,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z1930,(R (R Z7005 u55 55) u119 119),Z1930,Z1930⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R Z7393 u55 55) u119 119),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z346,Z3808,Z346,Z346⟩,⟨(R u25 Z1373 25),Z5236,(R u25 Z1373 25),(R u25 Z1373 25)⟩,⟨(R u112 Z2073 112),Z7094,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2959,Z7500,Z2959,Z2959⟩⟩,⟨⟨Z621,Z4095,Z621,Z621⟩,⟨(R u96 Z1557 96),Z6785,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2227,(R (R Z7188 u10 10) u74 74),Z2227,Z2227⟩,⟨Z3121,Z7631,Z3121,Z3121⟩⟩,⟨⟨Z926,Z4383,Z926,Z926⟩,⟨Z1799,Z6891,Z1799,Z1799⟩,⟨(R u48 Z2350 48),(R (R (R (R Z7279 u10 10) u55 55) u74 74) u119 119),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3361,Z7801,Z3361,Z3361⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3651,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u85 Z1185 85),Z4696,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨Z1962,Z7025,Z1962,Z1962⟩,⟨(R u49 Z2686 49),(R (R Z7419 u55 55) u119 119),(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨Z391,Z3852,Z391,Z391⟩,⟨(R Z1410 u89 89),Z5506,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨Z2122,Z7135,Z2122,Z2122⟩,⟨Z2999,Z7541,Z2999,Z2999⟩⟩,⟨⟨Z657,Z4168,Z657,Z657⟩,⟨(R u96 Z1603 96),Z6811,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2243 48),(R (R Z7208 u10 10) u74 74),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R Z3157 u117 117),Z7747,(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨(R Z983 u81 81),Z4452,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1839,(R (R Z6911 u10 10) u74 74),Z1839,Z1839⟩,⟨(R u112 Z2389 112),Z7301,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3437,Z7817,Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z286,Z3697,Z286,Z286⟩,⟨(R u96 Z1235 96),Z4816,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z1995,(R (R Z7048 u10 10) u74 74),Z1995,Z1995⟩,⟨(R Z2757 u50 50),Z7456,(R Z2757 u50 50),(R Z2757 u50 50)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z3874,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1456 96),(R (R Z6731 u10 10) u74 74),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2164,Z7152,Z2164,Z2164⟩,⟨Z3046,Z7588,Z3046,Z3046⟩⟩,⟨⟨(R (R Z720 u74 74) u80 80),Z4247,(R (R Z720 u74 74) u80 80),(R (R Z720 u74 74) u80 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6850,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u112 Z2286 112),(R (R Z7226 u10 10) u74 74),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R Z3210 u128 128),Z7767,(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩,⟨⟨Z1018,Z4507,Z1018,Z1018⟩,⟨Z1859,Z6938,Z1859,Z1859⟩,⟨(R u112 Z2432 112),(R (R Z7328 u55 55) u119 119),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3489,Z7841,Z3489,Z3489⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43046 ok43046)
