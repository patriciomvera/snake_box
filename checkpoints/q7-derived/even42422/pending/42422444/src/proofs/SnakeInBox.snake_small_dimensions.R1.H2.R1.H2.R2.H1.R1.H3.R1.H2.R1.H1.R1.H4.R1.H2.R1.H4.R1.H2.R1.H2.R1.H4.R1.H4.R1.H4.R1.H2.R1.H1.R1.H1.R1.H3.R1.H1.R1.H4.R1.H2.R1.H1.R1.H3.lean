import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s38233 : Store4 := (node (node (node (node (node (node (lf 1204363) (lf 3457393) (lf 1044926379994791974) (lf 1204363)) (node (lf 11879653521) (lf 8855364983772758523934) (lf 11879653521) (lf 11879653521)) (node (lf 122609439694991) (lf 639588115115261964) (lf 122609439694991) (lf 122609439694991)) (node (lf 1117024664621220008) (lf 1044912086343630860) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 927837190414786698) (lf 7600743184681767469072) (lf 1098993765584617522) (lf 927837190414786698)) (node (lf 8254906427) (lf 9371846803936382615596) (lf 8254906427) (lf 8254906427)) (node (lf 119311307530389) (lf 91262015512598) (lf 119311307530389) (lf 119311307530389)) (node (lf 68177774944308) (lf 1071934784022134798) (lf 68177774944308) (lf 68177774944308))) (node (node (lf 33537051025429) (lf 9371648634557661675544) (lf 33537051025429) (lf 33537051025429)) (node (lf 1564857) (lf 8855419039062914973748) (lf 1564857) (lf 1564857)) (node (lf 1794139) (lf 1157552658723962918) (lf 1794139) (lf 1794139)) (node (lf 69827243499579) (lf 1044916484390141972) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 1333096279248805926) (lf 8855274910680699322396) (lf 1333096279248805926) (lf 1333096279248805926)) (node (lf 15638012101) (lf 9298276015816687157320) (lf 15638012101) (lf 15638012101)) (node (lf 14967038159) (lf 1157562556744679498) (lf 14967038159) (lf 14967038159)) (node (lf 3457297) (lf 1126027458379579414) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13423018128) (lf 3506557) (lf 8781541983078813581350) (lf 13423018128)) (node (lf 12685058197) (lf 8855256902879259574312) (lf 12685058197) (lf 12685058197)) (node (lf 5436448841) (lf 945844441829752844) (lf 5436448841) (lf 5436448841)) (node (lf 62129856700463) (lf 7748542315054057996300) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 11879456909) (lf 6346391609265000529936) (lf 9224263857341322543172) (lf 11879456909)) (node (lf 8389107771) (lf 9298140892434703007788) (lf 8389107771) (lf 8389107771)) (node (lf 9003002017000365523092) (lf 141302814277654) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9150688575524852891828) (lf 9076689875064563744782) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 8117414157133615890572) (lf 7896026202248525037592) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1630403) (lf 9298140897932261146678) (lf 1630403) (lf 1630403)) (node (lf 121510733439179) (lf 115459526115378) (lf 121510733439179) (lf 121510733439179)) (node (lf 8389615733) (lf 134148203429910) (lf 8389615733) (lf 8389615733))) (node (node (lf 3892690988) (lf 9372026939125384740892) (lf 3892690988) (lf 3892690988)) (node (lf 120410416439435) (lf 9372062994310682837068) (lf 120410416439435) (lf 120410416439435)) (node (lf 106390194915959185433296928) (lf 1157560360137310318) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3522847) (lf 1125991174495322138) (lf 3522847) (lf 3522847)))) (node (node (node (lf 95117487743115) (lf 878288799225069596) (lf 9003056034351061729318) (lf 95117487743115)) (node (lf 135802102669479) (lf 9150503887250951602216) (lf 135802102669479) (lf 135802102669479)) (node (lf 1728595) (lf 882794047180668942) (lf 1728595) (lf 1728595)) (node (lf 1144046262788374734) (lf 891790796242731022) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 117108525670547) (lf 7895981161854204739600) (lf 9076707920249398837318) (lf 117108525670547)) (node (lf 16980091037) (lf 9297996778346138517550) (lf 16980091037) (lf 16980091037)) (node (lf 135804250415315) (lf 108856349040666) (lf 135804250415315) (lf 135804250415315)) (node (lf 136905775308983) (lf 9224480000436622770190) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 122056529404046) (lf 7526983236581629083676) (lf 122056529404046) (lf 122056529404046)) (node (lf 1026937276696404162) (lf 8043708259921224646714) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 6241869853) (lf 945863682545041476) (lf 6241869853) (lf 6241869853)) (node (lf 69826975227967) (lf 115454224252950) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 3154436111) (lf 9150368773764572102686) (lf 3154436111) (lf 3154436111)) (node (lf 114912724082829) (lf 9372026969911710318676) (lf 114912724082829) (lf 114912724082829)) (node (lf 1925349) (lf 6124985642184786214924) (lf 1925349) (lf 1925349)) (node (lf 3440961) (lf 1107993268392067098) (lf 3440961) (lf 3440961)))) (node (node (node (lf 25840603766799) (lf 1144021519950659638) (lf 1126007667169984562) (lf 25840603766799)) (node (lf 12416639157) (lf 9372062974519473537064) (lf 12416639157) (lf 12416639157)) (node (lf 8929206034056095482002) (lf 141297176461332) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1153054011731804368) (lf 1107963581577773070) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 5838921751) (lf 8855364976076177129488) (lf 9003056054142271029322) (lf 5838921751)) (node (lf 12819292319) (lf 9150666020136072118318) (lf 12819292319) (lf 12819292319)) (node (lf 5973385289) (lf 135250735710234) (lf 5973385289) (lf 5973385289)) (node (lf 66528305946681) (lf 1044916484389945364) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 15369412781) (lf 6715398554930970476572) (lf 15369412781) (lf 15369412781)) (node (lf 57729796874311) (lf 9372062984415078187066) (lf 57729796874311) (lf 57729796874311)) (node (lf 16980353181) (lf 1157540566243360838) (lf 16980353181) (lf 16980353181)) (node (lf 1056889) (lf 1044943972181000214) (lf 1056889) (lf 1056889))) (node (node (lf 1071961176664227982) (lf 7379535385880762466334) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 43435743043599) (lf 9372081016405773746266) (lf 43435743043599) (lf 43435743043599)) (node (lf 62129453998121) (lf 1044912086343434252) (lf 62129453998121) (lf 62129453998121)) (node (lf 3424599) (lf 1098993765584617498) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 188431) (lf 3375481) (lf 1125991174495420454) (lf 188431)) (node (lf 31889461510195) (lf 8043735266125826129950) (lf 31889461510195) (lf 31889461510195)) (node (lf 131405532684431) (lf 88520081457164) (lf 131405532684431) (lf 131405532684431)) (node (lf 137454927306954) (lf 7305793435686459179020) (lf 137454927306954) (lf 137454927306954))) (node (node (lf 26939175854093) (lf 6420169578360718196752) (lf 1108013059601662002) (lf 26939175854093)) (node (lf 67623924949019) (lf 9150503889449974857772) (lf 67623924949019) (lf 67623924949019)) (node (lf 134704470319301) (lf 10804936726) (lf 134704470319301) (lf 134704470319301)) (node (lf 139104664576181) (lf 7305793436785970806798) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 51131384569877) (lf 6862900447727854010392) (lf 51131384569877) (lf 51131384569877)) (node (lf 1548473) (lf 9372080995515052818484) (lf 1548473) (lf 1548473)) (node (lf 52232909905995) (lf 1098969576328445985) (lf 52232909905995) (lf 52232909905995)) (node (lf 140204713140467) (lf 8781695095570539806740) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 12416524455) (lf 8043681221830785957916) (lf 12416524455) (lf 12416524455)) (node (lf 50033081294923) (lf 9298086866831360507980) (lf 50033081294923) (lf 50033081294923)) (node (lf 14966972575) (lf 1157555960211685458) (lf 14966972575) (lf 14966972575)) (node (lf 3424537) (lf 1108019656671526934) (lf 3424537) (lf 3424537)))) (node (node (node (lf 9597722763) (lf 3408255) (lf 7748542329347709157414) (lf 9597722763)) (node (lf 1499191) (lf 8043618178033072422952) (lf 1499191) (lf 1499191)) (node (lf 5436416017) (lf 1157559254048997388) (lf 5436416017) (lf 5436416017)) (node (lf 61580100878382) (lf 666610811921399822) (lf 61580100878382) (lf 61580100878382))) (node (node (lf 14094074003) (lf 7526983229984559317008) (lf 8560235113882099269700) (lf 14094074003)) (node (lf 4094009373) (lf 9298276000423524368428) (lf 4094009373) (lf 4094009373)) (node (lf 48934106587159) (lf 134151224066070) (lf 48934106587159) (lf 48934106587159)) (node (lf 69827109511255) (lf 9002920913168100835342) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 52228882915351) (lf 9150503878454858579992) (lf 52228882915351) (lf 52228882915351)) (node (lf 46734412161093) (lf 9372062982216054931510) (lf 46734412161093) (lf 46734412161093)) (node (lf 138003676356819) (lf 141302814277682) (lf 138003676356819) (lf 138003676356819)) (node (lf 8389566557) (lf 882796790993436694) (lf 8389566557) (lf 8389566557))) (node (node (lf 1417261) (lf 8043537107742221467678) (lf 1417261) (lf 1417261)) (node (lf 8634058123378647646346) (lf 9371909873022863589454) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 2105567) (lf 1157562559563251828) (lf 2105567) (lf 2105567)) (node (lf 3522857) (lf 115454224252954) (lf 3522857) (lf 3522857)))) (node (node (node (lf 112711552835723) (lf 878297595452440606) (lf 9076870032243798425638) (lf 112711552835723)) (node (lf 135252682408119) (lf 9150512894450206359592) (lf 135252682408119) (lf 135252682408119)) (node (lf 6040485971) (lf 1157536164438687758) (lf 6040485971) (lf 6040485971)) (node (lf 1144045712696787118) (lf 1098956382188781582) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 117110136316053) (lf 7896026197850478526480) (lf 9002956972751445442630) (lf 117110136316053)) (node (lf 8523341883) (lf 9298077843139431333934) (lf 8523341883) (lf 8523341883)) (node (lf 135804116164807) (lf 111061479538714) (lf 135804116164807) (lf 135804116164807)) (node (lf 1144050661371822294) (lf 882786895388655636) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 1318945) (lf 8043492070646436053020) (lf 1318945) (lf 1318945)) (node (lf 5302198343) (lf 8043735281518988918842) (lf 5302198343) (lf 5302198343)) (node (lf 8389369933) (lf 1071964474259128388) (lf 8389369933) (lf 8389369933)) (node (lf 115457138711704186097745982) (lf 135247849472022) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 61026049777679) (lf 7527082316872943042590) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912724033677) (lf 9298140915524447191126) (lf 114912724033677) (lf 114912724033677)) (node (lf 1925315) (lf 747674506507763724) (lf 1925315) (lf 1925315)) (node (lf 3547567) (lf 1044943972181000218) (lf 3547567) (lf 3547567)))) (node (node (node (lf 87420906365067) (lf 981896882039767116) (lf 1071965570347876402) (lf 87420906365067)) (node (lf 12416622761) (lf 9297942734051098345516) (lf 12416622761) (lf 12416622761)) (node (lf 51132995625029) (lf 88520618557460) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577896691) (lf 7305658328797149446158) (lf 16577896691) (lf 16577896691))) (node (node (lf 10330573028833030774806) (lf 8855419019271705673744) (lf 8781695129655400267858) (lf 10330573028833030774806)) (node (lf 17114325151) (lf 9372062977818008420398) (lf 17114325151) (lf 17114325151)) (node (lf 5973286937) (lf 91270270042150) (lf 5973286937) (lf 5973286937)) (node (lf 113643749955257345633878072) (lf 7305658332095684329492) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 15302295724) (lf 9371729701549977747484) (lf 15302295724) (lf 15302295724)) (node (lf 12101532535098593321028) (lf 9298077857433082495048) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 8523604059) (lf 1157559257941311558) (lf 8523604059) (lf 8523604059)) (node (lf 2105593) (lf 1126008766681628694) (lf 2105593) (lf 2105593))) (node (node (lf 3288703017) (lf 7896044219945569435678) (lf 3288703017) (lf 3288703017)) (node (lf 61028197523471) (lf 9372081032898448162936) (lf 61028197523471) (lf 61028197523471)) (node (lf 61579698176040) (lf 747674507313201164) (lf 61579698176040) (lf 61579698176040)) (node (lf 3473755) (lf 1108013059601661978) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 581655) (lf 3473785) (lf 8560172046994641551398) (lf 581655)) (node (lf 1482805) (lf 9298140884738121613342) (lf 1482805) (lf 1482805)) (node (lf 8781587041621250719886) (lf 141296639623180) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 8389238829) (lf 9224254819355742208012) (lf 8389238829) (lf 8389238829))) (node (node (lf 82209907429036952849072140) (lf 7526974222785304559632) (lf 1126030756914511922) (lf 82209907429036952849072140)) (node (lf 137451705696443) (lf 9371873825534146887724) (lf 137451705696443) (lf 137451705696443)) (node (lf 119311307415701) (lf 108856349040662) (lf 119311307415701) (lf 119311307415701)) (node (lf 139104933028021) (lf 8781532962685419290638) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 103914386137229) (lf 8043492068447412797464) (lf 103914386137229) (lf 103914386137229)) (node (lf 1515697) (lf 9150485880549023481910) (lf 1515697) (lf 1515697)) (node (lf 67626341195803) (lf 1157562554328760358) (lf 67626341195803) (lf 67626341195803)) (node (lf 138005018534075) (lf 91262015455254) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 12416524455) (lf 9371864809538799108124) (lf 12416524455) (lf 12416524455)) (node (lf 6040436811) (lf 8855401037858544992332) (lf 6040436811) (lf 6040436811)) (node (lf 778273) (lf 1157555961688080488) (lf 778273) (lf 778273)) (node (lf 3375389) (lf 882796790993436698) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1155085) (lf 3539327) (lf 9076707902657212792870) (lf 1155085)) (node (lf 34638307680295) (lf 9371783751342576058408) (lf 34638307680295) (lf 34638307680295)) (node (lf 16174948559) (lf 88520215674894) (lf 16174948559) (lf 16174948559)) (node (lf 132507192090799) (lf 7453151216593801478158) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 46732801155093) (lf 8855148803294062952464) (lf 9224317900536851087428) (lf 46732801155093)) (node (lf 12685107373) (lf 7896026214343152943150) (lf 12685107373) (lf 12685107373)) (node (lf 65426781003847) (lf 141304022384662) (lf 65426781003847) (lf 65426781003847)) (node (lf 69277286588502) (lf 9002956941965119864846) (lf 69277286588502) (lf 69277286588502))) (node (node (lf 34636696838159) (lf 9372080980121890029592) (lf 34636696838159) (lf 34636696838159)) (node (lf 5637767237) (lf 8855337977568157040698) (lf 5637767237) (lf 5637767237)) (node (lf 999920078253867210) (lf 141303753916466) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 139105067245757) (lf 1044926379994693654) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 11879686285) (lf 8855211861385427648542) (lf 11879686285) (lf 11879686285)) (node (lf 5167996997) (lf 9298239990318203011150) (lf 5167996997) (lf 5167996997)) (node (lf 2105565) (lf 639588114377064460) (lf 2105565) (lf 2105565)) (node (lf 3391797) (lf 135247849472026) (lf 3391797) (lf 3391797)))) (node (node (node (lf 112711552966797) (lf 981891931754414110) (lf 9224480013630762303526) (lf 112711552966797)) (node (lf 1515577) (lf 9298113868637915480104) (lf 1515577) (lf 1515577)) (node (lf 120410819158163) (lf 1157555955648282638) (lf 120410819158163) (lf 120410819158163)) (node (lf 7584210993) (lf 78068681228302) (lf 7584210993) (lf 7584210993))) (node (node (lf 954862087519273109) (lf 8043618164838932889616) (lf 9003083073541012045894) (lf 954862087519273109)) (node (lf 4228243487) (lf 9150512897748741242926) (lf 4228243487) (lf 4228243487)) (node (lf 1108007568621101266) (lf 127550328414234) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 1144050111280234678) (lf 1071938082556788756) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 270353) (lf 9371657643955939688476) (lf 270353) (lf 270353)) (node (lf 118211393167559) (lf 8855419042361449857082) (lf 118211393167559) (lf 118211393167559)) (node (lf 14832853197) (lf 1157559257807093828) (lf 14832853197) (lf 14832853197)) (node (lf 140204578824415) (lf 945863679390810134) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 131404458746023) (lf 8855247890182446678046) (lf 131404458746023) (lf 131404458746023)) (node (lf 990906280989769868) (lf 9372026971011221946454) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 15638241477) (lf 945832893064855564) (lf 15638241477) (lf 15638241477)) (node (lf 3539273) (lf 1126008766681628698) (lf 3539273) (lf 3539273)))) (node (node (node (lf 113810124972175) (lf 1117009268907638868) (lf 945866977925742642) (lf 113810124972175)) (node (lf 16711622825) (lf 7527109346167288709164) (lf 16711622825) (lf 16711622825)) (node (lf 64327135158293) (lf 1157540562887917588) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577880275) (lf 9002758783581515202574) (lf 16577880275) (lf 16577880275))) (node (node (lf 32437673631771) (lf 9372026932528314974224) (lf 9076870068527682142312) (lf 32437673631771)) (node (lf 516129) (lf 8043618184630142189620) (lf 516129) (lf 516129)) (node (lf 16711885015) (lf 1157532867514368038) (lf 16711885015) (lf 16711885015)) (node (lf 9445854497302812360920) (lf 8781397857995132813332) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 3691372583) (lf 8043600157037493141532) (lf 3691372583) (lf 3691372583)) (node (lf 13490512069) (lf 7896161336625625464904) (lf 13490512069) (lf 13490512069)) (node (lf 6376054815) (lf 945866983227408458) (lf 6376054815) (lf 6376054815)) (node (lf 3482023) (lf 1107996566926999574) (lf 3482023) (lf 3482023))) (node (node (lf 7583703057) (lf 9297996769550045495326) (lf 7583703057) (lf 7583703057)) (node (lf 114912858300559) (lf 141300398063649) (lf 114912858300559) (lf 114912858300559)) (node (lf 136905372803273) (lf 8560036924712169029644) (lf 136905372803273) (lf 136905372803273)) (node (lf 3408225) (lf 1126030756914511898) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 13490135185) (lf 3391869) (lf 9224254833649393369126) (lf 13490135185)) (node (lf 93091568025198314593337364) (lf 9372026940224896368670) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5436465229) (lf 1157532865769537548) (lf 5436465229) (lf 5436465229)) (node (lf 8322121772) (lf 8781541968785162420236) (lf 8322121772) (lf 8322121772))) (node (node (lf 97316511015053) (lf 8043483056850111528976) (lf 8560181070686570725444) (lf 97316511015053)) (node (lf 16778772667) (lf 9150548925446248644652) (lf 16778772667) (lf 16778772667)) (node (lf 9003002018649834406084) (lf 111061479538710) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 139104664330421) (lf 7453376396575170412558) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 846764701413179532) (lf 9371657641756916432920) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 2105521) (lf 9150512902146787754038) (lf 2105521) (lf 2105521)) (node (lf 67626072629275) (lf 108862456250418) (lf 67626072629275) (lf 67626072629275)) (node (lf 9372081034554964132026) (lf 111055640674326) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 1515689) (lf 8855419025868775440412) (lf 1515689) (lf 1515689)) (node (lf 129207314784459) (lf 9150666036628746534988) (lf 129207314784459) (lf 129207314784459)) (node (lf 729169) (lf 1157562558757945448) (lf 729169) (lf 729169)) (node (lf 3490077) (lf 1044926379994693658) (lf 3490077) (lf 3490077)))) (node (node (node (lf 42334217805837) (lf 981891930814890000) (lf 9002956955159259398182) (lf 42334217805837)) (node (lf 65424633258007) (lf 7896107275837910876200) (lf 65424633258007) (lf 65424633258007)) (node (lf 14027432081) (lf 747686058359308302) (lf 14027432081) (lf 14027432081)) (node (lf 140203773485263) (lf 78067070582798) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 86321931657363) (lf 6641602564839673528336) (lf 7748542346939895201862) (lf 86321931657363)) (node (lf 12685058205) (lf 7600896323561772761134) (lf 12685058205) (lf 12685058205)) (node (lf 65426780905495) (lf 107756703195162) (lf 65426780905495) (lf 65426780905495)) (node (lf 69277219209270) (lf 9076842997451894620174) (lf 69277219209270) (lf 69277219209270))) (node (node (lf 86441664369572614550798350) (lf 6641539521041959993372) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 125908377247941) (lf 8855355991966666555450) (lf 125908377247941) (lf 125908377247941)) (node (lf 1126021967331868874) (lf 891820487016497220) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 69827243729007) (lf 1125991174495322134) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 3288719399) (lf 6862972508620426952734) (lf 3288719399) (lf 3288719399)) (node (lf 5436448837) (lf 9372081009808703979598) (lf 5436448837) (lf 5436448837)) (node (lf 1777825) (lf 7231763265011608305676) (lf 1777825) (lf 1777825)) (node (lf 3391803) (lf 945863679390810138) (lf 3391803) (lf 3391803)))) (node (node (node (lf 918828892453707914) (lf 954870334929666092) (lf 1044942872669356082) (lf 918828892453707914)) (node (lf 8120639541) (lf 9371927866530652176424) (lf 8120639541) (lf 8120639541)) (node (lf 8929206034056162730178) (lf 1157560353694859278) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 111225898279995991730552880) (lf 945833992576516110) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 3691192343) (lf 9150503874056812068880) (lf 8781596046065551425610) (lf 3691192343)) (node (lf 12819325103) (lf 9150548926545760272430) (lf 12819325103) (lf 12819325103)) (node (lf 5973401685) (lf 130852689133594) (lf 5973401685) (lf 5973401685)) (node (lf 66528440393785) (lf 81367216111636) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1319057) (lf 7527046286976412385308) (lf 1319057) (lf 1319057)) (node (lf 117661570228418) (lf 9150666026733141884986) (lf 117661570228418) (lf 117661570228418)) (node (lf 16980353237) (lf 1157536168196784198) (lf 16980353237) (lf 16980353237)) (node (lf 9445881518900173848766) (lf 1107993268392067094) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 1071961176731410598) (lf 8043600158137004769310) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 61028331806795) (lf 9298239996915272777818) (lf 61028331806795) (lf 61028331806795)) (node (lf 1876165) (lf 76969169600524) (lf 1876165) (lf 1876165)) (node (lf 3539279) (lf 1098989367538040858) (lf 3539279) (lf 3539279)))) (node (node (node (lf 113811198697611) (lf 5756068777307456864272) (lf 1107996566926999602) (lf 113811198697611)) (node (lf 4094124059) (lf 9297996777246626889772) (lf 4094124059) (lf 4094124059)) (node (lf 102762974726248130400632852) (lf 1157559254585868308) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 68727597867061) (lf 891790796242960398) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 49481915793435) (lf 6346382606463792283672) (lf 49481915793435) (lf 49481915793435)) (node (lf 466977) (lf 8855355988668131672116) (lf 466977) (lf 466977)) (node (lf 14564368537) (lf 1157536166049300518) (lf 14564368537) (lf 14564368537)) (node (lf 2056315) (lf 882786895388885012) (lf 2056315) (lf 2056315))) (node (node (lf 11678318759) (lf 7600896313666168111132) (lf 11678318759) (lf 11678318759)) (node (lf 15638012103) (lf 8855401035659521736776) (lf 15638012103) (lf 15638012103)) (node (lf 14967070935) (lf 1157555959674814538) (lf 14967070935) (lf 14967070935)) (node (lf 3383707) (lf 1126015363751493654) (lf 3383707) (lf 3383707))) (node (node (lf 16174686383) (lf 8855355976573503766558) (lf 16174686383) (lf 16174686383)) (node (lf 122609439695047) (lf 141303619682337) (lf 122609439695047) (lf 122609439695047)) (node (lf 1117024664621449416) (lf 882782497342373900) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3514795) (lf 882796790993535014) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 1597579) (lf 3482023) (lf 1071947978161668134) (lf 1597579)) (node (lf 16174686377) (lf 9150512888952648220702) (lf 16174686377) (lf 16174686377)) (node (lf 131405532717199) (lf 725157614727577612) (lf 131405532717199) (lf 131405532717199)) (node (lf 16846282987) (lf 1071933684510507020) (lf 16846282987) (lf 16846282987))) (node (node (lf 927837191354318991) (lf 9371630615761105649680) (lf 1126015363751493682) (lf 927837191354318991)) (node (lf 67624193450011) (lf 7600977387255553949740) (lf 67624193450011) (lf 67624193450011)) (node (lf 121510330785989) (lf 91270269943830) (lf 121510330785989) (lf 121510330785989)) (node (lf 65978550091828) (lf 1098956382189010958) (lf 65978550091828) (lf 65978550091828))) (node (node (lf 51129237069845) (lf 6346391613663047041048) (lf 51129237069845) (lf 51129237069845)) (node (lf 1564849) (lf 9298140896832749518900) (lf 1564849) (lf 1564849)) (node (lf 51133398278219) (lf 1071947978161569825) (lf 51133398278219) (lf 51133398278219)) (node (lf 69277555056698) (lf 1071938082557018132) (lf 69277555056698) (lf 69277555056698))) (node (node (lf 10920940896786848227366) (lf 9150422815860589019164) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 15638077641) (lf 9372062992111659581512) (lf 15638077641) (lf 15638077641)) (node (lf 17114587351) (lf 1044950573076250706) (lf 17114587351) (lf 17114587351)) (node (lf 3490065) (lf 1099009158747635734) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13423149200) (lf 3539325) (lf 9002902911963730853926) (lf 13423149200)) (node (lf 16443220149) (lf 9150404808059149271080) (lf 16443220149) (lf 16443220149)) (node (lf 7583965261) (lf 1157540562351046668) (lf 7583965261) (lf 7583965261)) (node (lf 69826438094895) (lf 9076870017950147264524) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 14026940557) (lf 6420178585559972954128) (lf 7748542345840383574084) (lf 14026940557)) (node (lf 4094074925) (lf 9371927868729675431980) (lf 4094074925) (lf 4094074925)) (node (lf 9003002018649834291348) (lf 130849265950742) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 9298262528114529304756) (lf 9224263827654508593166) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1302559) (lf 9371765728147973521432) (lf 1302559) (lf 1302559)) (node (lf 1663171) (lf 9150666024534118629430) (lf 1663171) (lf 1663171)) (node (lf 138003542139091) (lf 115457378631730) (lf 138003542139091) (lf 138003542139091)) (node (lf 68727732084797) (lf 135247849275414) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 376876) (lf 9372062967922403770396) (lf 376876) (lf 376876)) (node (lf 8634058124478226456770) (lf 9372081008709192351820) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1827037) (lf 1126030759531855982) (lf 1827037) (lf 1827037)) (node (lf 3424553) (lf 107756703334426) (lf 3424553) (lf 3424553)))) (node (node (node (lf 112709673787531) (lf 878304192388087836) (lf 9076843010646034153510) (lf 112709673787531)) (node (lf 135802505322663) (lf 9298077839840896450600) (lf 135802505322663) (lf 135802505322663)) (node (lf 50033618231379) (lf 1157532865903755278) (lf 50033618231379) (lf 50033618231379)) (node (lf 1144046262788374702) (lf 909805195020648462) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 117110136283283) (lf 8043555114444149587984) (lf 9224281872839343685702) (lf 117110136283283)) (node (lf 4228341815) (lf 9371783754641110941742) (lf 4228341815) (lf 4228341815)) (node (lf 135804250415303) (lf 108862456250394) (lf 135804250415303) (lf 135804250415303)) (node (lf 140204310421719) (lf 81365605466132) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 122058542678175) (lf 7600770212876601507868) (lf 122058542678175) (lf 122058542678175)) (node (lf 1026937276964839618) (lf 8855364999165921312826) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 6241820749) (lf 1157540566109143108) (lf 6241820749) (lf 6241820749)) (node (lf 115457138711704186634747998) (lf 127550328553494) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 7449468967) (lf 9297942726354516951070) (lf 7449468967) (lf 7449468967)) (node (lf 121509793849541) (lf 9298276022413756923988) (lf 121509793849541) (lf 121509793849541)) (node (lf 1990885) (lf 666609714020384780) (lf 1990885) (lf 1990885)) (node (lf 3473729) (lf 1126007667169984538) (lf 3473729) (lf 3473729)))) (node (node (node (lf 43432789811215) (lf 954870335869190202) (lf 909835981346619442) (lf 43432789811215)) (node (lf 12416639145) (lf 9372080988917983051816) (lf 12416639145) (lf 12416639145)) (node (lf 1744981) (lf 88520618360852) (lf 1744981) (lf 1744981)) (node (lf 1153054011731804336) (lf 1125977980355690510) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 1253401) (lf 9298086833846011674640) (lf 9076870052035007725642) (lf 1253401)) (node (lf 17114325175) (lf 9298239972726016966702) (lf 17114325175) (lf 17114325175)) (node (lf 8120901717) (lf 141303753916442) (lf 8120901717) (lf 8120901717)) (node (lf 113643749955258445950943288) (lf 1071938082556821524) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 12081004712) (lf 6862972507520915324956) (lf 12081004712) (lf 12081004712)) (node (lf 57730333745221) (lf 9372080998813587701818) (lf 57730333745221) (lf 57730333745221)) (node (lf 9298154428528259072156) (lf 1157552660871446598) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 1056881) (lf 1071965570347876374) (lf 1056881) (lf 1056881))) (node (node (lf 3288719401) (lf 7527109338470707314718) (lf 3288719401) (lf 3288719401)) (node (lf 61029271330891) (lf 9298276037806919712880) (lf 61029271330891) (lf 61029271330891)) (node (lf 66527500509225) (lf 1098955282677186572) (lf 66527500509225) (lf 66527500509225)) (node (lf 3539287) (lf 1126015363751493658) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 319503) (lf 3408249) (lf 7305793449980110340134) (lf 319503)) (node (lf 3624304691) (lf 8043744273325080887326) (lf 3624304691) (lf 3624304691)) (node (lf 131406606491791) (lf 141296639590412) (lf 131406606491791) (lf 131406606491791)) (node (lf 8389533773) (lf 7748515293456293724172) (lf 8389533773) (lf 8389533773))) (node (node (lf 44531361898509) (lf 6715317483540607893520) (lf 1126027458379579442) (lf 44531361898509)) (node (lf 8254873627) (lf 9298077842039919706156) (lf 8254873627) (lf 8254873627)) (node (lf 117112149942421) (lf 17247387670) (lf 117112149942421) (lf 117112149942421)) (node (lf 134706483601589) (lf 7453367389375915655182) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 85837127663781805736280084) (lf 7526983234382605828120) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1548465) (lf 8043618185729653817398) (lf 1548465) (lf 1548465)) (node (lf 67626341195859) (lf 1157559255793827878) (lf 67626341195859) (lf 67626341195859)) (node (lf 140204713140459) (lf 9003056024455457079316) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 1384615) (lf 8043699236229295472668) (lf 1384615) (lf 1384615)) (node (lf 49483258363979) (lf 8043735291414593568844) (lf 49483258363979) (lf 49483258363979)) (node (lf 17114587295) (lf 1157559258746617938) (lf 17114587295) (lf 17114587295)) (node (lf 3473689) (lf 1126034055449444374) (lf 3473689) (lf 3473689)))) (node (node (node (lf 13624254603) (lf 3441023) (lf 8560199068592405823526) (lf 13624254603)) (node (lf 31339772796967) (lf 8855274917277769089064) (lf 31339772796967) (lf 31339772796967)) (node (lf 7583965201) (lf 1157560353560641548) (lf 7583965201) (lf 7583965201)) (node (lf 69276682272814) (lf 6124985643284297842702) (lf 69276682272814) (lf 69276682272814))) (node (node (lf 1220629) (lf 7600770206279531741200) (lf 8781596042767016542276) (lf 1220629)) (node (lf 8389107757) (lf 9372062976718496792620) (lf 8389107757) (lf 8389107757)) (node (lf 65426915254343) (lf 141303619682326) (lf 65426915254343) (lf 65426915254343)) (node (lf 69827109511223) (lf 9076707889463073259534) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 34636696870927) (lf 9371864807339775852568) (lf 34636696870927) (lf 34636696870927)) (node (lf 46184589230149) (lf 9372080996614564446262) (lf 46184589230149) (lf 46184589230149)) (node (lf 138003676356811) (lf 130849266090017) (lf 138003676356811) (lf 138003676356811)) (node (lf 8389566525) (lf 891803990382395414) (lf 8389566525) (lf 8389566525))) (node (node (lf 401453) (lf 6862963501421172195358) (lf 401453) (lf 401453)) (node (lf 8634058124478159274122) (lf 9298140911126400680014) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1826977) (lf 1126035157578367094) (lf 1826977) (lf 1826977)) (node (lf 3359023) (lf 127550328553498) (lf 3359023) (lf 3359023)))) (node (node (node (lf 95118293082253) (lf 878304192522305566) (lf 9224443984833743274022) (lf 95118293082253)) (node (lf 135252279746726) (lf 9298086847040151207976) (lf 135252279746726) (lf 135252279746726)) (node (lf 6040502355) (lf 945844441963970574) (lf 6040502355) (lf 6040502355)) (node (lf 1974385) (lf 1107963581577740302) (lf 1974385) (lf 1974385))) (node (node (lf 117110136348821) (lf 9371765723749927010320) (lf 9076743949046417866822) (lf 117110136348821)) (node (lf 4228309039) (lf 9371864819434403758126) (lf 4228309039) (lf 4228309039)) (node (lf 135804653068487) (lf 141300800765978) (lf 135804653068487) (lf 135804653068487)) (node (lf 1144050661371822262) (lf 891794094777614356) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 270367) (lf 8855148809891132719132) (lf 270367) (lf 270367)) (node (lf 5839069255) (lf 8043744288718243676218) (lf 5839069255) (lf 5839069255)) (node (lf 6241755165) (lf 1071964472111644740) (lf 6241755165) (lf 6241755165)) (node (lf 115457138711701987074490430) (lf 137447141163030) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 91277957943850287122137102) (lf 7600869293167915466782) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 121509793800333) (lf 9371927891819419615318) (lf 121509793800333) (lf 121509793800333)) (node (lf 1990851) (lf 76969169567756) (lf 1990851) (lf 1990851)) (node (lf 3424585) (lf 1071965570347876378) (lf 3424585) (lf 3424585)))) (node (node (node (lf 96216999387275) (lf 1144026468625399884) (lf 1098987168514752562) (lf 96216999387275)) (node (lf 12416622745) (lf 9371729710346070769708) (lf 12416622745) (lf 12416622745)) (node (lf 64327672045651) (lf 1157532866306408468) (lf 64327672045651) (lf 64327672045651)) (node (lf 16846332147) (lf 7453232281387094294542) (lf 16846332147) (lf 16846332147))) (node (node (lf 10330573028833030774804) (lf 9371927853336512643088) (lf 9003056058540317540434) (lf 10330573028833030774804)) (node (lf 9371806279240076607646) (lf 9372080992216517935150) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 8120901657) (lf 141298384650278) (lf 8120901657) (lf 8120901657)) (node (lf 136905775554793) (lf 7453232284685629177876) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1368103) (lf 6862999529118679597084) (lf 1368103) (lf 1368103)) (node (lf 114912455614661) (lf 9371864833728054919240) (lf 114912455614661) (lf 114912455614661)) (node (lf 6376087583) (lf 1157560357452955718) (lf 6376087583) (lf 6376087583)) (node (lf 2105585) (lf 945866977925742614) (lf 2105585) (lf 2105585))) (node (node (lf 3288702993) (lf 8043618172535514284062) (lf 3288702993) (lf 3288702993)) (node (lf 100949364644900102929432590) (lf 88520216551438) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 65977744687144) (lf 7231871351402665394188) (lf 65977744687144) (lf 65977744687144)) (node (lf 3490139) (lf 1126027458379579418) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 581671) (lf 3506553) (lf 8781532975879558823974) (lf 581671)) (node (lf 64325255864371) (lf 9371927861033094037534) (lf 64325255864371) (lf 64325255864371)) (node (lf 8781650092566125297806) (lf 747686058225090572) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8322416716) (lf 7453376395475658784780) (lf 8322416716) (lf 8322416716))) (node (node (lf 10035389090458612408334) (lf 7600761199080276983824) (lf 1126035154961088562) (lf 10035389090458612408334)) (node (lf 137451705696443) (lf 8043735273822407524396) (lf 137451705696443) (lf 137451705696443)) (node (lf 134705007206597) (lf 108862456250390) (lf 134705007206597) (lf 134705007206597)) (node (lf 136905641074869) (lf 9002893891570336563214) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 121506572181645) (lf 8855148807692109463576) (lf 121506572181645) (lf 121506572181645)) (node (lf 1515681) (lf 9371846809433940754486) (lf 1515681) (lf 1515681)) (node (lf 67626072694859) (lf 107762944606258) (lf 67626072694859) (lf 67626072694859)) (node (lf 9372081034555501134042) (lf 3355656214) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 128105521160359) (lf 8043708243428550230044) (lf 128105521160359) (lf 128105521160359)) (node (lf 120410416455883) (lf 8855419052257054507084) (lf 120410416455883) (lf 120410416455883)) (node (lf 761945) (lf 1157559260223012968) (lf 761945) (lf 761945)) (node (lf 3391773) (lf 891803990382395418) (lf 3391773) (lf 3391773)))) (node (node (node (lf 24740957921293) (lf 878287698908119056) (lf 9224281855247157641254) (lf 24740957921293)) (node (lf 65425170161715) (lf 7527172394363048755240) (lf 65425170161715) (lf 65425170161715)) (node (lf 14027448465) (lf 141296773808142) (lf 14027448465) (lf 14027448465)) (node (lf 140203907735759) (lf 7748299121773691174926) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 46732801187861) (lf 9150296708473952649232) (lf 8781695121958818873412) (lf 46732801187861)) (node (lf 12685107357) (lf 9150404811357684154414) (lf 12685107357) (lf 12685107357)) (node (lf 47834326425623) (lf 91270269943834) (lf 47834326425623) (lf 47834326425623)) (node (lf 69277286588470) (lf 9076743918260092289038) (lf 69277286588470) (lf 69277286588470))) (node (node (lf 52228882882575) (lf 6198817663272125448220) (lf 52228882882575) (lf 52228882882575)) (node (lf 117111747322053) (lf 9298059835337991585850) (lf 117111747322053) (lf 117111747322053)) (node (lf 1126021967399051474) (lf 141304022384690) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 1153060609606779068) (lf 1071947978161569814) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 12684992653) (lf 9297933719155262193694) (lf 12684992653) (lf 12684992653)) (node (lf 42336231399437) (lf 9372026966613175435342) (lf 42336231399437) (lf 42336231399437)) (node (lf 1810593) (lf 639588114645499916) (lf 1810593) (lf 1810593)) (node (lf 3424565) (lf 137447141163034) (lf 3424565) (lf 3424565)))) (node (node (node (lf 774704907479523466) (lf 1080971123556745246) (lf 891820483057057842) (lf 774704907479523466)) (node (lf 3825655833) (lf 8855401018067335692328) (lf 3825655833) (lf 3825655833)) (node (lf 133605361377491) (lf 1098966829294845966) (lf 133605361377491) (lf 133605361377491)) (node (lf 7584161873) (lf 882783596853805070) (lf 7584161873) (lf 7584161873))) (node (node (lf 2080579607) (lf 9297996761853464100880) (lf 9224444002425929318470) (lf 2080579607)) (node (lf 8523341871) (lf 9298086850338686091310) (lf 8523341871) (lf 8523341871)) (node (lf 1108004270019068102) (lf 127554154201114) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 2039929) (lf 1107966880112623636) (lf 2039929) (lf 2039929))) (node (node (lf 1319071) (lf 6862945485923151052828) (lf 1319071) (lf 1319071)) (node (lf 963883583378350274) (lf 9150566947541339553850) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 16980353243) (lf 1157560357318737988) (lf 16980353243) (lf 16980353243)) (node (lf 140204578824383) (lf 1044942872669356054) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 131403384938639) (lf 9150395795362336374814) (lf 131403384938639) (lf 131403384938639)) (node (lf 990906280989720716) (lf 9298276023513268551766) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 1908965) (lf 1044912086343401484) (lf 1908965) (lf 1908965)) (node (lf 3359055) (lf 945866977925742618) (lf 3359055) (lf 3359055)))) (node (node (node (lf 113811198713999) (lf 981902379597906006) (lf 1044946171204288562) (lf 113811198713999)) (node (lf 16711622809) (lf 7896044227642150830124) (lf 16711622809) (lf 16711622809)) (node (lf 48933972254741) (lf 1044923634168954900) (lf 48933972254741) (lf 48933972254741)) (node (lf 16846315731) (lf 9076545759876487626766) (lf 16846315731) (lf 16846315731))) (node (node (lf 50029859676187) (lf 9298275985030361579536) (lf 9224444021117626990696) (lf 50029859676187)) (node (lf 1056831) (lf 8855274923874838855732) (lf 1056831) (lf 1056831)) (node (lf 14564384921) (lf 891803996489564198) (lf 14564384921) (lf 14564384921)) (node (lf 9445854497302812229816) (lf 9002758786880050085908) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 29689901285415) (lf 9371765730346996776988) (lf 29689901285415) (lf 29689901285415)) (node (lf 14027399367) (lf 8855392028460266979400) (lf 14027399367) (lf 14027399367)) (node (lf 8523604047) (lf 1157540566511796298) (lf 8523604047) (lf 8523604047)) (node (lf 3514795) (lf 1126010965704917014) (lf 3514795) (lf 3514795))) (node (node (lf 11879702701) (lf 9371783745845017919518) (lf 11879702701) (lf 11879702701)) (node (lf 131405666967751) (lf 141300800765985) (lf 131405666967751) (lf 131405666967751)) (node (lf 136905372803241) (lf 9002758782482003574796) (lf 136905372803241) (lf 136905372803241)) (node (lf 3440993) (lf 1108019656671526938) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 13490266257) (lf 3416479) (lf 7453376409769309945894) (lf 13490266257)) (node (lf 11363716799950966136852) (lf 9298275992726942973982) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 5436465225) (lf 891789696731193356) (lf 5436465225) (lf 5436465225)) (node (lf 1957999) (lf 9002902897670079692812) (lf 1957999) (lf 1957999))) (node (node (lf 114908697059469) (lf 8855139796094808195088) (lf 8781541999571487998020) (lf 114908697059469)) (node (lf 4094124085) (lf 9298122878036193493036) (lf 4094124085) (lf 4094124085)) (node (lf 8117540287063797563540) (lf 141300800765974) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 9298276040563618513108) (lf 7748524301755060109326) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 990879889489035404) (lf 6862963498122637312024) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 2105505) (lf 9371900852629469298742) (lf 2105505) (lf 2105505)) (node (lf 104576584825608357357961290) (lf 141300532297778) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 9298289549712696230074) (lf 115454224056342) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 15637881001) (lf 9150566931048665137180) (lf 15637881001) (lf 15637881001)) (node (lf 120410282221707) (lf 9298239989218691383372) (lf 120410282221707) (lf 120410282221707)) (node (lf 1056857) (lf 1099009158747635745) (lf 1056857) (lf 1056857)) (node (lf 3522845) (lf 1071947978161569818) (lf 3522845) (lf 3522845)))) (node (node (node (lf 24191134990349) (lf 878288798956634136) (lf 9076743931454231822374) (lf 24191134990349)) (node (lf 65425170161703) (lf 9298059825442386935848) (lf 65425170161703) (lf 65425170161703)) (node (lf 16174948553) (lf 1157516373229092878) (lf 16174948553) (lf 16174948553)) (node (lf 140203773485231) (lf 747675606019391502) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 99516071190675) (lf 6862963493724590800912) (lf 8560199086184591867974) (lf 99516071190675)) (node (lf 16980091061) (lf 8043618181331607306286) (lf 16980091061) (lf 16980091061)) (node (lf 103367511432038939215151126) (lf 107762944606234) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 136905775538391) (lf 9224416950041839468558) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 86441664369572614550765582) (lf 6715326497336932417564) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 8412670172896167502018) (lf 9150503897146556252218) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6241869909) (lf 1157533969039278148) (lf 6241869909) (lf 6241869909)) (node (lf 69827243663455) (lf 107756703334422) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 3288719375) (lf 7600842271570151194654) (lf 3288719375) (lf 3288719375)) (node (lf 44535388872717) (lf 9371927890719907987540) (lf 44535388872717) (lf 44535388872717)) (node (lf 2105553) (lf 7305550241306580729868) (lf 2105553) (lf 2105553)) (node (lf 3506491) (lf 1044942872669356058) (lf 3506491) (lf 3506491)))) (node (node (node (lf 918828892453732493) (lf 954870335063883822) (lf 1071964470836232242) (lf 918828892453732493)) (node (lf 3825541145) (lf 9298239969427482083368) (lf 3825541145) (lf 3825541145)) (node (lf 8043744303020015894674) (lf 1125988427059118094) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 132507192074449) (lf 1044913185855062030) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 47832447000599) (lf 9298077826646756917264) (lf 9002956974950468698186) (lf 47832447000599)) (node (lf 12819325087) (lf 9371909855430677545006) (lf 12819325087) (lf 12819325087)) (node (lf 5973401673) (lf 141303216979994) (lf 5973401673) (lf 5973401673)) (node (lf 66528440295513) (lf 882786895388688404) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 12148121769) (lf 8043555121041219354652) (lf 12148121769) (lf 12148121769)) (node (lf 1646665) (lf 9298239979323086733370) (lf 1646665) (lf 1646665)) (node (lf 14832803997) (lf 945864778902454305) (lf 14832803997) (lf 14832803997)) (node (lf 2105473) (lf 1126007667169984534) (lf 2105473) (lf 2105473))) (node (node (lf 1071953480082833550) (lf 8855256897381701435422) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 44535523139599) (lf 9372026973210245202010) (lf 44535523139599) (lf 44535523139599)) (node (lf 1908841) (lf 882782497342177292) (lf 1908841) (lf 1908841)) (node (lf 3391829) (lf 1107996566926999578) (lf 3391829) (lf 3391829)))) (node (node (node (lf 113811198828687) (lf 5829855753602429288464) (lf 1126010965704917042) (lf 113811198828687)) (node (lf 67624059232283) (lf 9371783753541599313964) (lf 67624059232283) (lf 67624059232283)) (node (lf 102762974726248130400518164) (lf 1157560354097512468) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 66528305913909) (lf 909805195020877838) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 49481915809819) (lf 6862891440528599253016) (lf 49481915809819) (lf 49481915809819)) (node (lf 401441) (lf 9150503893848021368884) (lf 401441) (lf 401441)) (node (lf 16711885001) (lf 1157540564095877158) (lf 16711885001) (lf 16711885001)) (node (lf 69827377979483) (lf 891794094777843732) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 12215189671) (lf 7822257242551085383708) (lf 12215189671) (lf 12215189671)) (node (lf 128107132035269) (lf 9150548940839411433544) (lf 128107132035269) (lf 128107132035269)) (node (lf 14967070927) (lf 1098989367538040865) (lf 14967070927) (lf 14967070927)) (node (lf 3375377) (lf 1071984262045827094) (lf 3375377) (lf 3375377))) (node (node (lf 11879686313) (lf 9298077834343338311710) (lf 11879686313) (lf 11879686313)) (node (lf 131405532717255) (lf 141303753916449) (lf 131405532717255) (lf 131405532717255)) (node (lf 1117024664621449384) (lf 891789696731332620) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3539297) (lf 891803990382493734) (lf 3539297) (lf 3539297)))))) (node (node (node (node (node (lf 1597587) (lf 3506545) (lf 1098969576328544294) (lf 1597587)) (node (lf 16174686353) (lf 9298086841542593069086) (lf 16174686353) (lf 16174686353)) (node (lf 131406606491847) (lf 1157503178955145228) (lf 131406606491847) (lf 131406606491847)) (node (lf 16040943819) (lf 1107962482066341900) (lf 16040943819) (lf 16040943819))) (node (node (lf 927837191354310794) (lf 5829873768000938803216) (lf 1071984262045827122) (lf 927837191354310794)) (node (lf 3959840795) (lf 7896125292435443646508) (lf 3959840795) (lf 3959840795)) (node (lf 134705007206611) (lf 91268122460182) (lf 134705007206611) (lf 134705007206611)) (node (lf 68177573347380) (lf 1107963581577969678) (lf 68177573347380) (lf 68177573347380))) (node (node (lf 33537051025421) (lf 6420178589958019465240) (lf 33537051025421) (lf 33537051025421)) (node (lf 1564833) (lf 9298239976024551850036) (lf 1564833) (lf 1564833)) (node (lf 51133398212635) (lf 1071947981584711718) (lf 51133398212635) (lf 51133398212635)) (node (lf 68177976049722) (lf 1098959680723894292) (lf 68177976049722) (lf 68177976049722))) (node (node (lf 1333122668064800809) (lf 9297996768450533867548) (lf 1333122668064800809) (lf 1333122668064800809)) (node (lf 8560262142083443769540) (lf 9372081006510169096264) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 14967038111) (lf 1157552661676752978) (lf 14967038111) (lf 14967038111)) (node (lf 3522833) (lf 1108016358136594454) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13423149208) (lf 3359103) (lf 9076689888258703278118) (lf 13423149208)) (node (lf 16443154581) (lf 9371765736944066543656) (lf 16443154581) (lf 16443154581)) (node (lf 5436448785) (lf 1157552656979132428) (lf 5436448785) (lf 5436448785)) (node (lf 69276749652046) (lf 9224470992137856385036) (lf 69276749652046) (lf 69276749652046))) (node (node (lf 7674638256168252850316) (lf 6641539514444890226704) (lf 9002920942854914785348) (lf 7674638256168252850316)) (node (lf 4094074909) (lf 9150666019036560490540) (lf 4094074909) (lf 4094074909)) (node (lf 1761367) (lf 130852689133590) (lf 1761367) (lf 1761367)) (node (lf 9298276040562678857908) (lf 7748542316153569624078) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 17044242358287) (lf 8043618169236979400728) (lf 17044242358287) (lf 17044242358287)) (node (lf 1728707) (lf 9372026953419035902006) (lf 1728707) (lf 1728707)) (node (lf 138003542139083) (lf 141301337702450) (lf 138003542139083) (lf 138003542139083)) (node (lf 8389615709) (lf 137447140966422) (lf 8389615709) (lf 8389615709))) (node (node (lf 475180) (lf 9372080982320913285148) (lf 475180) (lf 475180)) (node (lf 8043708269824413548682) (lf 8855392031758801862734) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1827033) (lf 1157562559160598638) (lf 1827033) (lf 1827033)) (node (lf 3457321) (lf 108856349179930) (lf 3457321) (lf 3457321)))) (node (node (node (lf 95118293049483) (lf 981891931620196380) (lf 9224416963235979001894) (lf 95118293049483)) (node (lf 104465954168998) (lf 9371864816135868874792) (lf 104465954168998) (lf 104465954168998)) (node (lf 49483795300435) (lf 891790796242821134) (lf 49483795300435) (lf 49483795300435)) (node (lf 1080995317913600174) (lf 945833992576483342) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 99516339658901) (lf 9297933711458680799248) (lf 8560235114981610897478) (lf 99516339658901)) (node (lf 4228341807) (lf 7600977388355065577518) (lf 4228341807) (lf 4228341807)) (node (lf 122609976631495) (lf 108860308766746) (lf 122609976631495) (lf 122609976631495)) (node (lf 135805995245751) (lf 747678904554274836) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 999903581619609742) (lf 7822131141761518780444) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 1630279) (lf 9298086856935755857978) (lf 1630279) (lf 1630279)) (node (lf 8389369941) (lf 1157552660737228868) (lf 8389369941) (lf 8389369941)) (node (lf 115457138711704186634747966) (lf 130849266090006) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 7449600047) (lf 9371729702649489375262) (lf 7449600047) (lf 7449600047)) (node (lf 112713566560397) (lf 9372081013107238862932) (lf 112713566560397) (lf 112713566560397)) (node (lf 1876163) (lf 7305577262904345001996) (lf 1876163) (lf 1876163)) (node (lf 3506497) (lf 909835981346619418) (lf 3506497) (lf 3506497)))) (node (node (node (lf 43433863553039) (lf 981891933633462330) (lf 945864778902454322) (lf 43433863553039)) (node (lf 12416639129) (lf 7600842279266732589100) (lf 12416639129) (lf 12416639129)) (node (lf 48933972369477) (lf 747686058761961492) (lf 48933972369477) (lf 48933972369477)) (node (lf 1153054011731607728) (lf 747675606824828942) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 48932092846101) (lf 8043744265628499492880) (lf 9076897073632771997770) (lf 48932092846101)) (node (lf 12819226783) (lf 9372026949020989390894) (lf 12819226783) (lf 12819226783)) (node (lf 5973385241) (lf 137449758998554) (lf 5973385241) (lf 5973385241)) (node (lf 113643749955258445950812216) (lf 747678905359712276) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 15302230184) (lf 8043564128240474112028) (lf 15302230184) (lf 15302230184)) (node (lf 12101460473106039095364) (lf 8855355999663247949896) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 6376087639) (lf 1157555959406379078) (lf 6376087639) (lf 6376087639)) (node (lf 2105599) (lf 1098987168514752534) (lf 2105599) (lf 2105599))) (node (node (lf 3288719377) (lf 7600896314765679738910) (lf 3288719377) (lf 3288719377)) (node (lf 52232104534031) (lf 9372063014101892137072) (lf 52232104534031) (lf 52232104534031)) (node (lf 65978214719560) (lf 1107962482066145292) (lf 65978214719560) (lf 65978214719560)) (node (lf 3359067) (lf 1071984262045827098) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 581647) (lf 3424633) (lf 7453367402570055188518) (lf 581647)) (node (lf 3892740147) (lf 8855419026968287068190) (lf 3892740147) (lf 3892740147)) (node (lf 8781650092566125297862) (lf 76968028749836) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8389533741) (lf 8781532961585907662860) (lf 8389533741) (lf 8389533741))) (node (node (lf 10035244966473436872716) (lf 6862891436130552741904) (lf 1099009158747635762) (lf 10035244966473436872716)) (node (lf 94905178124558541550665754) (lf 9371864818334892130348) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 134704470319253) (lf 107762944606230) (lf 134704470319253) (lf 134704470319253)) (node (lf 139104933028069) (lf 7748515294555805351950) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 85837127663781805736280076) (lf 7600770210677578252312) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1548449) (lf 9297996782744185028662) (lf 1548449) (lf 1548449)) (node (lf 52232909905947) (lf 1157560355305472038) (lf 52232909905947) (lf 52232909905947)) (node (lf 139105067163835) (lf 9003083046053221351444) (lf 139105067163835) (lf 139105067163835))) (node (node (lf 15637749927) (lf 8855355975473992138780) (lf 15637749927) (lf 15637749927)) (node (lf 5235114059) (lf 8855392030659290234956) (lf 5235114059) (lf 5235114059)) (node (lf 778329) (lf 1157560358258262098) (lf 778329) (lf 778329)) (node (lf 3490073) (lf 1126035154961088534) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13624270987) (lf 3473791) (lf 8781559997477323096102) (lf 13624270987)) (node (lf 65424767508531) (lf 9150422822457658785832) (lf 65424767508531) (lf 65424767508531)) (node (lf 14027448525) (lf 1125988426924900364) (lf 14027448525) (lf 14027448525)) (node (lf 140203907735787) (lf 666610813532012558) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 29139004497941) (lf 7822131135164449013776) (lf 9002956971651933814852) (lf 29139004497941)) (node (lf 8389107741) (lf 9372080991117006307372) (lf 8389107741) (lf 8389107741)) (node (lf 65427317907539) (lf 141303753916438) (lf 65427317907539) (lf 65427317907539)) (node (lf 66528440148023) (lf 8560235084195285319694) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 52228882915343) (lf 9371927857734559154200) (lf 52228882915343) (lf 52228882915343)) (node (lf 5100863557) (lf 7527172404258653405242) (lf 5100863557) (lf 5100863557)) (node (lf 138003407855819) (lf 141303216980018) (lf 138003407855819) (lf 138003407855819)) (node (lf 114852675792889672658288700) (lf 909818389160312854) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 499757) (lf 7527046288075924013086) (lf 499757) (lf 499757)) (node (lf 1679437) (lf 9371927887421373104206) (lf 1679437) (lf 1679437)) (node (lf 1810649) (lf 1157562559697469558) (lf 1810649) (lf 1810649)) (node (lf 3440943) (lf 130849266090010) (lf 3440943) (lf 3440943)))) (node (node (node (lf 112710479126669) (lf 927848736225869854) (lf 9076897053841562697766) (lf 112710479126669)) (node (lf 1107989974287311014) (lf 8855392010868080934952) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 120410953392339) (lf 1157540562485264398) (lf 120410953392339) (lf 120410953392339)) (node (lf 7584211049) (lf 1125977980355657742) (lf 7584211049) (lf 7584211049))) (node (node (lf 954862087250813074) (lf 7527109330774125920272) (lf 9224317901636362715206) (lf 954862087250813074)) (node (lf 4228309023) (lf 8043708253324154880046) (lf 4228309023) (lf 4228309023)) (node (lf 9076798002144061571270) (lf 115459526115354) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1117028513516011702) (lf 909808493555531796) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 270365) (lf 9150296715071022415900) (lf 270365) (lf 270365)) (node (lf 5839118407) (lf 9298122885732774887482) (lf 5839118407) (lf 5839118407)) (node (lf 8389369885) (lf 1157555959272161348) (lf 8389369885) (lf 8389369885)) (node (lf 140204578889967) (lf 891820483057057814) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 131403519221927) (lf 7822230222052832739358) (lf 131403519221927) (lf 131403519221927)) (node (lf 990906280989769924) (lf 9150666042126304673878) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 133056612303042) (lf 882782497342144524) (lf 133056612303042) (lf 133056612303042)) (node (lf 3457353) (lf 1098987168514752538) (lf 3457353) (lf 3457353)))) (node (node (node (lf 113809185431691) (lf 963883583041880142) (lf 1107994367903711282) (lf 113809185431691)) (node (lf 16711622837) (lf 9371756731943835041836) (lf 16711622837) (lf 16711622837)) (node (lf 64327135158341) (lf 1157533965818052628) (lf 64327135158341) (lf 64327135158341)) (node (lf 16443662547) (lf 7748380186566983991310) (lf 16443662547) (lf 16443662547))) (node (node (lf 12416393365) (lf 9150666003643397701648) (lf 9003083080138081812562) (lf 12416393365)) (node (lf 516153) (lf 7896026217641687826484) (lf 516153) (lf 516153)) (node (lf 14564384981) (lf 882796790993436705) (lf 14564384981) (lf 14564384981)) (node (lf 136905775554777) (lf 7748380189865518874644) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 30239724216359) (lf 8043591149838238384156) (lf 30239724216359) (lf 30239724216359)) (node (lf 119310502125765) (lf 8855365006862502707272) (lf 119310502125765) (lf 119310502125765)) (node (lf 6376054863) (lf 1126008769299300422) (lf 6376054863) (lf 6376054863)) (node (lf 3416479) (lf 1044946171204288534) (lf 3416479) (lf 3416479))) (node (node (lf 3288670225) (lf 8855274911780210950174) (lf 3288670225) (lf 3288670225)) (node (lf 114912858300615) (lf 88520619204628) (lf 114912858300615) (lf 114912858300615)) (node (lf 136904835899593) (lf 7305658327697637818380) (lf 136904835899593) (lf 136904835899593)) (node (lf 3539291) (lf 1099009158747635738) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1179981587828359182) (lf 3539321) (lf 9002893904764476096550) (lf 1179981587828359182)) (node (lf 64325524299827) (lf 9150666011339979096094) (lf 64325524299827) (lf 64325524299827)) (node (lf 8781650092566125265038) (lf 88520081686540) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8322416684) (lf 7748524300655548481548) (lf 8322416684) (lf 8322416684))) (node (node (lf 10035389090458612408332) (lf 7822122127965194256400) (lf 7453376426261984362564) (lf 10035389090458612408332)) (node (lf 137451705696443) (lf 9371900847131911159852) (lf 137451705696443) (lf 137451705696443)) (node (lf 121510330671253) (lf 141300532297750) (lf 121510330671253) (lf 121510330671253)) (node (lf 139104664461525) (lf 9076680867865308987406) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 121508719730837) (lf 9150296712871999160344) (lf 121508719730837) (lf 121508719730837)) (node (lf 2105529) (lf 9371864823832450269238) (lf 2105529) (lf 2105529)) (node (lf 50033349713947) (lf 141300398063666) (lf 50033349713947) (lf 50033349713947)) (node (lf 9372081034555501134010) (lf 107756703137814) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 15637749927) (lf 8043735265026314502172) (lf 15637749927) (lf 15637749927)) (node (lf 129206509478091) (lf 9150566957436944203852) (lf 129206509478091) (lf 129206509478091)) (node (lf 761937) (lf 1157560359734657128) (lf 761937) (lf 761937)) (node (lf 3440925) (lf 909818389160312858) (lf 3440925) (lf 3440925)))) (node (node (node (lf 42333143965709) (lf 878288798419763216) (lf 8560235097389424853030) (lf 42333143965709)) (node (lf 30239992635415) (lf 7600959370658021179432) (lf 30239992635415) (lf 30239992635415)) (node (lf 14027432137) (lf 88520215707662) (lf 14027432137) (lf 14027432137)) (node (lf 140203907735727) (lf 8559955861018387841038) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 46182978224149) (lf 9297870661063897497616) (lf 9003083072441500418116) (lf 46182978224149)) (node (lf 16980091067) (lf 9297978763947629002798) (lf 16980091067) (lf 16980091067)) (node (lf 65426781003799) (lf 10804936730) (lf 65426781003799) (lf 65426781003799)) (node (lf 567519531733008438) (lf 9224317870850037137422) (lf 567519531733008438) (lf 567519531733008438))) (node (node (lf 52231030431767) (lf 6346391615862070296604) (lf 52231030431767) (lf 52231030431767)) (node (lf 125907840344261) (lf 9371846811632964010042) (lf 125907840344261) (lf 125907840344261)) (node (lf 1126021967399051466) (lf 891820483057057825) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 1153060609204125884) (lf 1098969576328445974) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 103365905588364) (lf 9371720695450234617886) (lf 103365905588364) (lf 103365905588364)) (node (lf 6241755211) (lf 9298276019115222040654) (lf 6241755211) (lf 6241755211)) (node (lf 1777873) (lf 6124958620587021942796) (lf 1777873) (lf 1777873)) (node (lf 3359031) (lf 891820483057057818) (lf 3359031) (lf 3359031)))) (node (node (node (lf 918820095555379338) (lf 1135014319085289502) (lf 909834881834975282) (lf 918820095555379338)) (node (lf 8120639543) (lf 9150548923247225389096) (lf 8120639543) (lf 8120639543)) (node (lf 120410953375891) (lf 1157559254183215118) (lf 120410953375891) (lf 120410953375891)) (node (lf 7584161841) (lf 891790796242763790) (lf 7584161841) (lf 7584161841))) (node (node (lf 30238650343447) (lf 9371783738148436525072) (lf 9076897071433748742214) (lf 30238650343447)) (node (lf 8523341855) (lf 9371873826633658515502) (lf 8523341855) (lf 8523341855)) (node (lf 1108007568621101254) (lf 127552006717466) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 66528440393833) (lf 1125981278890541076) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1319069) (lf 8043537106642709839900) (lf 1319069) (lf 1319069)) (node (lf 113263121064130) (lf 9298140900131284402234) (lf 113263121064130) (lf 113263121064130)) (node (lf 14832853149) (lf 1126007669787672644) (lf 14832853149) (lf 14832853149)) (node (lf 9445881521099733975230) (lf 1071964470836232214) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 131404458745999) (lf 9297969747952281223198) (lf 131404458745999) (lf 131404458745999)) (node (lf 1695823) (lf 9372081014206750490710) (lf 1695823) (lf 1695823)) (node (lf 16443547845) (lf 1098955282677153804) (lf 16443547845) (lf 16443547845)) (node (lf 3457359) (lf 1044946171204288538) (lf 3457359) (lf 3457359)))) (node (node (node (lf 96217938911371) (lf 1144046259834699888) (lf 1071967769371164722) (lf 96217938911371)) (node (lf 1531963) (lf 8043618180232095678508) (lf 1531963) (lf 1531963)) (node (lf 51132995510293) (lf 1157552657516003348) (lf 51132995510293) (lf 51132995510293)) (node (lf 2007157) (lf 9224119712466432475150) (lf 2007157) (lf 2007157))) (node (node (lf 50031738724379) (lf 9372080975723843518480) (lf 9224480053213180903534) (lf 50031738724379)) (node (lf 499745) (lf 9297996781644673400884) (lf 499745) (lf 499745)) (node (lf 14564368585) (lf 1157533967026012198) (lf 14564368585) (lf 14564368585)) (node (lf 9445854497302006923448) (lf 9076545763175022510100) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 100617059377319) (lf 7379535384781250838556) (lf 100617059377319) (lf 100617059377319)) (node (lf 128107668906183) (lf 9150539933640156676168) (lf 128107668906183) (lf 128107668906183)) (node (lf 6375989279) (lf 1044946175029739594) (lf 6375989279) (lf 6375989279)) (node (lf 3547567) (lf 1044950569250865174) (lf 3547567) (lf 3547567))) (node (node (lf 11879702697) (lf 8043681222930297585694) (lf 11879702697) (lf 11879702697)) (node (lf 114912858267791) (lf 141302814277665) (lf 114912858267791) (lf 114912858267791)) (node (lf 132506789159081) (lf 9076545758776975998988) (lf 132506789159081) (lf 132506789159081)) (node (lf 3473761) (lf 1126034055449444378) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 13490266265) (lf 3441021) (lf 7748524314949199642662) (lf 13490266265)) (node (lf 12416622741) (lf 9372080983420424912926) (lf 12416622741) (lf 12416622741)) (node (lf 7583965263) (lf 1157533965281181708) (lf 7583965263) (lf 7583965263)) (node (lf 69826572574799) (lf 9076689873965052117004) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 11879456911) (lf 9297861653864642740240) (lf 9002902928456405270596) (lf 11879456911)) (node (lf 4094124077) (lf 9371909854331165917228) (lf 4094124077) (lf 4094124077)) (node (lf 9003002018649834406036) (lf 141301337702422) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 9298276040563618513076) (lf 8781541969884674048014) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 990895282853224596) (lf 7527046284777389129752) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 9445588753034933305504) (lf 8855401025763917086774) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 104576584825608357357961242) (lf 141300800766002) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9372076526007534436538) (lf 127550328356886) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 1908905) (lf 9298140883638609985564) (lf 1908905) (lf 1908905)) (node (lf 129206375243915) (lf 9372026965513663807564) (lf 129206375243915) (lf 129206375243915)) (node (lf 729121) (lf 1099009159620100206) (lf 729121) (lf 729121)) (node (lf 3359007) (lf 1098969576328445978) (lf 3359007) (lf 3359007)))) (node (node (node (lf 41784394874893) (lf 954870333587488792) (lf 9224317884044176670758) (lf 41784394874893)) (node (lf 65424633159703) (lf 9371846801737359360040) (lf 65424633159703) (lf 65424633159703)) (node (lf 14027399313) (lf 88520215904270) (lf 14027399313) (lf 14027399313)) (node (lf 131407411798191) (lf 78068681195534) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 117108257235091) (lf 7527046280379342618640) (lf 8781560015069509140550) (lf 117108257235091)) (node (lf 12684992669) (lf 8855274920576303972398) (lf 12684992669) (lf 12684992669)) (node (lf 103367511432038939215052822) (lf 107760797122586) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 140204444672215) (lf 9076870019049658892302) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 122608365592719) (lf 6862900449926877265948) (lf 122608365592719) (lf 122608365592719)) (node (lf 954875284611965122) (lf 9298077849736501100602) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 6241869901) (lf 1157536168062566468) (lf 6241869901) (lf 6241869901)) (node (lf 69827243663423) (lf 108856349179926) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 7449485359) (lf 8043564129339985739806) (lf 7449485359) (lf 7449485359)) (node (lf 5167947789) (lf 9150666041026793046100) (lf 5167947789) (lf 5167947789)) (node (lf 1712289) (lf 7748272099076415275020) (lf 1712289) (lf 1712289)) (node (lf 3375425) (lf 1071964470836232218) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1171471) (lf 963877534318641198) (lf 1098986069003108402) (lf 1171471)) (node (lf 8120639529) (lf 9372026945722454507560) (lf 8120639529) (lf 8120639529)) (node (lf 8929188018558074372242) (lf 1157562552718147598) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 132507192074417) (lf 1071934784021938190) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 5838725143) (lf 9371864802941729341456) (lf 9224317903835385970762) (lf 5838725143)) (node (lf 17114325179) (lf 8855419035764380090414) (lf 17114325179) (lf 17114325179)) (node (lf 8120901719) (lf 134151224066074) (lf 8120901719) (lf 8120901719)) (node (lf 66528440295481) (lf 891794094777647124) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 15369347241) (lf 9297933718055750565916) (lf 15369347241) (lf 15369347241)) (node (lf 44535120453701) (lf 9372026955618059157562) (lf 44535120453701) (lf 44535120453701)) (node (lf 16980353229) (lf 945864784204152902) (lf 16980353229) (lf 16980353229)) (node (lf 1056895) (lf 909835981346619414) (lf 1056895) (lf 1056895))) (node (node (lf 1071961176731410574) (lf 9297978755151535980574) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 52232104534087) (lf 9298276025712291807322) (lf 52232104534087) (lf 52232104534087)) (node (lf 66528037642313) (lf 891789696731136012) (lf 66528037642313) (lf 66528037642313)) (node (lf 3424597) (lf 1126010965704917018) (lf 3424597) (lf 3424597)))) (node (node (node (lf 783713206245908618) (lf 6346364587667236257808) (lf 1044950569250865202) (lf 783713206245908618)) (node (lf 4228341811) (lf 7527172396562072010796) (lf 4228341811) (lf 4228341811)) (node (lf 119311307530437) (lf 10804740118) (lf 119311307530437) (lf 119311307530437)) (node (lf 68727329169461) (lf 945833992576712718) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1286173) (lf 7526974227183351070744) (lf 1286173) (lf 1286173)) (node (lf 96718788214909369626001440) (lf 9371864822732938641460) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14564270233) (lf 1044926379994693665) (lf 14564270233) (lf 14564270233)) (node (lf 69827377979451) (lf 909808493555761172) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 12215238823) (lf 7896044218846057807900) (lf 12215238823) (lf 12215238823)) (node (lf 14027399365) (lf 9298239987019668127816) (lf 14027399365) (lf 14027399365)) (node (lf 17114587355) (lf 1157559258209747018) (lf 17114587355) (lf 17114587355)) (node (lf 3408145) (lf 1099005860212703254) (lf 3408145) (lf 3408145))) (node (node (lf 11879686289) (lf 9371864810638310735902) (lf 11879686289) (lf 11879686289)) (node (lf 113813078204559) (lf 141304022384673) (lf 113813078204559) (lf 113813078204559)) (node (lf 1080992018976014504) (lf 909804095509250060) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3375473) (lf 909818389160411174) (lf 3375473) (lf 3375473)))))) (node (node (node (node (node (lf 13020315786) (lf 3539313) (lf 1107976775717503014) (lf 13020315786)) (node (lf 32439284441139) (lf 9371873817837565493278) (lf 32439284441139) (lf 32439284441139)) (node (lf 122609439662223) (lf 76968028717068) (lf 122609439662223) (lf 122609439662223)) (node (lf 16846250187) (lf 1125976880844259340) (lf 16846250187) (lf 16846250187))) (node (node (lf 1187857) (lf 6346382602065745772560) (lf 1099005860212703282) (lf 1187857)) (node (lf 8254873651) (lf 8043699245025388494892) (lf 8254873651) (lf 8254873651)) (node (lf 121510330785941) (lf 141298384551958) (lf 121510330785941) (lf 121510330785941)) (node (lf 139104664576213) (lf 1125977980355887118) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 51129237069837) (lf 6641539518842936737816) (lf 51129237069837) (lf 51129237069837)) (node (lf 2105535) (lf 9372026952319524274228) (lf 2105535) (lf 2105535)) (node (lf 67626206978075) (lf 1157555957258895398) (lf 67626206978075) (lf 67626206978075)) (node (lf 69277487677498) (lf 7305793440084505690132) (lf 69277487677498) (lf 69277487677498))) (node (node (lf 11879653543) (lf 9371783744745506291740) (lf 11879653543) (lf 11879653543)) (node (lf 1663051) (lf 8855365009061525962828) (lf 1663051) (lf 1663051)) (node (lf 17114587343) (lf 1071972170840522834) (lf 17114587343) (lf 17114587343)) (node (lf 3408153) (lf 1126030756914511894) (lf 3408153) (lf 3408153)))) (node (node (node (lf 109962438312080) (lf 3383707) (lf 9224263840848648126502) (lf 109962438312080)) (node (lf 1098981675520925844) (lf 7379535391378320605224) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 7583965257) (lf 1157555955514064908) (lf 7583965257) (lf 7583965257)) (node (lf 69276749652014) (lf 666610811652964366) (lf 69276749652014) (lf 69276749652014))) (node (node (lf 14161191059) (lf 6862900443329807499280) (lf 9224281871739832057924) (lf 14161191059)) (node (lf 8389107765) (lf 9372026947921477763116) (lf 8389107765) (lf 8389107765)) (node (lf 65426915254355) (lf 141303216979990) (lf 65426915254355) (lf 65426915254355)) (node (lf 2023543) (lf 8560199055398266290190) (lf 2023543) (lf 2023543))) (node (node (lf 34636696870935) (lf 9371783742546483036184) (lf 34636696870935) (lf 34636696870935)) (node (lf 1613893) (lf 9298276005921082507318) (lf 1613893) (lf 1613893)) (node (lf 122610245066955) (lf 127554154201138) (lf 122610245066955) (lf 122610245066955)) (node (lf 8389615677) (lf 91262820859926) (lf 8389615677) (lf 8389615677))) (node (node (lf 475182) (lf 6862945487022662680606) (lf 475182) (lf 475182)) (node (lf 8634004080183119200394) (lf 9150548944137946316878) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1827025) (lf 1157560360539963508) (lf 1827025) (lf 1827025)) (node (lf 3506473) (lf 111055640870938) (lf 3506473) (lf 3506473)))) (node (node (node (lf 112710479093899) (lf 878296495940796446) (lf 9003083055948826001446) (lf 112710479093899)) (node (lf 1107989974287311014) (lf 8855364989270316662824) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 5772050515) (lf 1157533965415399438) (lf 5772050515) (lf 5772050515)) (node (lf 1144046262788145326) (lf 1044913185855029262) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 117108525703317) (lf 9371720687753653223440) (lf 8781596043866528170054) (lf 117108525703317)) (node (lf 4228341791) (lf 8855355985369596788782) (lf 4228341791) (lf 4228341791)) (node (lf 135804653068499) (lf 141300532297754) (lf 135804653068499) (lf 135804653068499)) (node (lf 140204310192311) (lf 81367216078868) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 999903581619609742) (lf 7895918118056491204636) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 47834058006599) (lf 9371873833230728282170) (lf 47834058006599) (lf 47834058006599)) (node (lf 6241820701) (lf 1071964470836232225) (lf 6241820701) (lf 6241820701)) (node (lf 115457138711704186634616894) (lf 134148203626518) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 7449468943) (lf 6862999530218191224862) (lf 7449468943) (lf 7449468943)) (node (lf 121509793849485) (lf 8855419057754612645974) (lf 121509793849485) (lf 121509793849485)) (node (lf 1990891) (lf 76967558955020) (lf 1990891) (lf 1990891)) (node (lf 3522881) (lf 945864778902454298) (lf 3522881) (lf 3522881)))) (node (node (node (lf 43433863667727) (lf 981894683016511560) (lf 1044943972181000242) (lf 43433863667727)) (node (lf 16711622839) (lf 8855220876281263800364) (lf 16711622839) (lf 16711622839)) (node (lf 64327403610195) (lf 1157516373631746068) (lf 64327403610195) (lf 64327403610195)) (node (lf 1153054011328954544) (lf 7231871352502177021966) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 84628054252200188107210772) (lf 9371909838938003128336) (lf 9224471026222716846154) (lf 84628054252200188107210772)) (node (lf 17114325167) (lf 9298276001523035996206) (lf 17114325167) (lf 17114325167)) (node (lf 8120901705) (lf 141304022384666) (lf 8120901705) (lf 8120901705)) (node (lf 113643749955258445145505848) (lf 7231871355800711905300) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 15302295720) (lf 8855220867485170778140) (lf 15302295720) (lf 15302295720)) (node (lf 12101532535098593321030) (lf 9150503904843137646664) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 6376087631) (lf 1098987168514752545) (lf 6376087631) (lf 6376087631)) (node (lf 2105597) (lf 1107994367903711254) (lf 2105597) (lf 2105597))) (node (node (lf 7583703087) (lf 7822257243650597011486) (lf 7583703087) (lf 7583703087)) (node (lf 61028197556239) (lf 9372081028500401651824) (lf 61028197556239) (lf 61028197556239)) (node (lf 65978214719528) (lf 1125976880844062732) (lf 65978214719528) (lf 65978214719528)) (node (lf 3391835) (lf 1099005860212703258) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 319511) (lf 3449251) (lf 7748515307749944885286) (lf 319511)) (node (lf 3892756531) (lf 9150566932148176764958) (lf 3892756531) (lf 3892756531)) (node (lf 8191291231262545068174) (lf 88520081489932) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7583932461) (lf 9002893890470824935436) (lf 7583932461) (lf 7583932461))) (node (node (lf 10035389081661512728588) (lf 7379400270195359711248) (lf 1108016358136594482) (lf 10035389081661512728588)) (node (lf 12752224443) (lf 8855364991469339918380) (lf 12752224443) (lf 12752224443)) (node (lf 134704738771141) (lf 141300398063638) (lf 134704738771141) (lf 134704738771141)) (node (lf 139104933028053) (lf 8560172033800502018062) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 85837127663781805736230924) (lf 7822131139562495524888) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 2105533) (lf 8855337975369133785142) (lf 2105533) (lf 2105533)) (node (lf 52232909840411) (lf 1125991177113255974) (lf 52232909840411) (lf 52232909840411)) (node (lf 140204578857179) (lf 9224470996535902896148) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 11879653543) (lf 9298077833243826683932) (lf 11879653543) (lf 11879653543)) (node (lf 6040420427) (lf 9371900864724097204300) (lf 6040420427) (lf 6040420427)) (node (lf 778321) (lf 1157562557281550418) (lf 778321) (lf 778321)) (node (lf 3522841) (lf 91262820859930) (lf 3522841) (lf 3522841)))) (node (node (node (lf 111060205011083) (lf 3506559) (lf 9002920926362240368678) (lf 111060205011083)) (node (lf 65424767508519) (lf 9297996775047603634216) (lf 65424767508519) (lf 65424767508519)) (node (lf 14027448521) (lf 1157562552583929868) (lf 14027448521) (lf 14027448521)) (node (lf 132507192090831) (lf 7305577264003856629774) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 46731190542357) (lf 8043492064049366286352) (lf 9076743947946906239044) (lf 46731190542357)) (node (lf 12685107381) (lf 6863008546213539004462) (lf 12685107381) (lf 12685107381)) (node (lf 52232641470487) (lf 137449758998550) (lf 52232641470487) (lf 52232641470487)) (node (lf 69826975031351) (lf 8781596013080202592270) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 52231030431771) (lf 9372026936926361485336) (lf 52231030431771) (lf 52231030431771)) (node (lf 5637734469) (lf 8043681238323460374586) (lf 5637734469) (lf 5637734469)) (node (lf 9224371956933029675210) (lf 141303619682354) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 139105067245789) (lf 945847186716147734) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 368653) (lf 8043555122140730982430) (lf 368653) (lf 368653)) (node (lf 5436448843) (lf 9150666037728258162766) (lf 5436448843) (lf 5436448843)) (node (lf 1810641) (lf 5460875833932270125068) (lf 1810641) (lf 1810641)) (node (lf 3522863) (lf 134148203626522) (lf 3522863) (lf 3522863)))) (node (node (node (lf 112711552868493) (lf 963877533244899358) (lf 9224471006431507546150) (lf 112711552868493)) (node (lf 135252682399910) (lf 9150539916047970631720) (lf 135252682399910) (lf 135252682399910)) (node (lf 118211795902611) (lf 1157552657113350158) (lf 118211795902611) (lf 118211795902611)) (node (lf 7584211025) (lf 747675606019424270) (lf 7584211025) (lf 7584211025))) (node (node (lf 954862087519248530) (lf 7600896307069098344464) (lf 9003056051943247773766) (lf 954862087519248530)) (node (lf 8523341879) (lf 8855364992568851546158) (lf 8523341879) (lf 8523341879)) (node (lf 999917878962176198) (lf 141301337702426) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 1144050661371592886) (lf 1044916484389912596) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 270361) (lf 9297870667660967264284) (lf 270361) (lf 270361)) (node (lf 47284235075655) (lf 9371909862027747311674) (lf 47284235075655) (lf 47284235075655)) (node (lf 14832853205) (lf 1098986069003108385) (lf 14832853205) (lf 14832853205)) (node (lf 140204578889919) (lf 909834881834975254) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 105015105872015) (lf 8043591150937750011934) (lf 105015105872015) (lf 105015105872015)) (node (lf 8117504253868195217548) (lf 9298239994716249522262) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16443580645) (lf 891789696731103244) (lf 16443580645) (lf 16443580645)) (node (lf 3490121) (lf 1107994367903711258) (lf 3490121) (lf 3490121)))) (node (node (node (lf 96217938927759) (lf 981901280086278228) (lf 1126008766681628722) (lf 96217938927759)) (node (lf 12416524441) (lf 9371765739143089799212) (lf 12416524441) (lf 12416524441)) (node (lf 46734814781461) (lf 909815645347594260) (lf 46734814781461) (lf 46734814781461)) (node (lf 16846348531) (lf 8560036925811680657422) (lf 16846348531) (lf 16846348531))) (node (node (lf 972878685320454292) (lf 9298239956233342550032) (lf 9224471030620763357266) (lf 972878685320454292)) (node (lf 516145) (lf 9371765743541136310324) (lf 516145) (lf 516145)) (node (lf 14564384969) (lf 882796795087323174) (lf 14564384969) (lf 14564384969)) (node (lf 136905641238713) (lf 8560036929110215540756) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 3154452519) (lf 6863008536317934354460) (lf 3154452519) (lf 3154452519)) (node (lf 128106595147973) (lf 9150512912042392404040) (lf 128106595147973) (lf 128106595147973)) (node (lf 8523604055) (lf 1157562556476244038) (lf 8523604055) (lf 8523604055)) (node (lf 3449251) (lf 1098989367538040854) (lf 3449251) (lf 3449251))) (node (node (lf 7583703081) (lf 9150422816960100646942) (lf 7583703081) (lf 7583703081)) (node (lf 131405666967755) (lf 10805583898) (lf 131405666967755) (lf 131405666967755)) (node (lf 128108474212521) (lf 7748380185467472363532) (lf 128108474212521) (lf 128108474212521)) (node (lf 3375457) (lf 1108016358136594458) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 11342651537) (lf 3375485) (lf 9076680881059448520742) (lf 11342651537)) (node (lf 64324987412501) (lf 9298239963929923944478) (lf 64324987412501) (lf 64324987412501)) (node (lf 8781650092016033906830) (lf 882794047046451212) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7516815404) (lf 8560181039900245147660) (lf 7516815404) (lf 7516815404))) (node (node (lf 9731956877) (lf 7895909104260166680592) (lf 7748524331441874059332) (lf 9731956877)) (node (lf 16778756283) (lf 8855401020266358947884) (lf 16778756283) (lf 16778756283)) (node (lf 134704470204565) (lf 111055640731670) (lf 134704470204565) (lf 134704470204565)) (node (lf 139104664461493) (lf 9224254820455253835790) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 121508719730829) (lf 9297870665461944008728) (lf 121508719730829) (lf 121508719730829)) (node (lf 1450145) (lf 7896134305132256542774) (lf 1450145) (lf 1450145)) (node (lf 67626072694811) (lf 108856349179937) (lf 67626072694811) (lf 67626072694811)) (node (lf 9372081034555501002938) (lf 108856348983318) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 1450153) (lf 8043744272225569259548) (lf 1450153) (lf 1450153)) (node (lf 113813212455051) (lf 9298140910026889052236) (lf 113813212455051) (lf 113813212455051)) (node (lf 761889) (lf 1126027460996972648) (lf 761889) (lf 761889)) (node (lf 3473693) (lf 945847186716147738) (lf 3473693) (lf 3473693)))) (node (node (node (lf 42334217707533) (lf 963877532305375248) (lf 8781596026274342125606) (lf 42334217707533)) (node (lf 65424633258023) (lf 7822320299542938452008) (lf 65424633258023) (lf 65424633258023)) (node (lf 16174948557) (lf 141296773840910) (lf 16174948557) (lf 16174948557)) (node (lf 132507191861423) (lf 9002677718788222386190) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 46182978256917) (lf 9371657637358869921808) (lf 9076870048736472842308) (lf 46182978256917)) (node (lf 12685058221) (lf 9371765740242601426990) (lf 12685058221) (lf 12685058221)) (node (lf 65427317907479) (lf 17247387674) (lf 65427317907479) (lf 65427317907479)) (node (lf 65978684325942) (lf 9003056021156922195982) (lf 65978684325942) (lf 65978684325942))) (node (node (lf 86441664369572614550798358) (lf 6420178592157042720796) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 125908377215173) (lf 8043699252721969889338) (lf 125908377215173) (lf 125908377215173)) (node (lf 1126020867820241098) (lf 891820489163980868) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 2089087) (lf 1107976775717404694) (lf 2089087) (lf 2089087))) (node (node (lf 1433647) (lf 6641611579735509680158) (lf 1433647) (lf 1433647)) (node (lf 5167996941) (lf 9372062995410194464846) (lf 5167996941) (lf 5167996941)) (node (lf 2105561) (lf 639588116256112652) (lf 2105561) (lf 2105561)) (node (lf 3359035) (lf 909834881834975258) (lf 3359035) (lf 3359035)))) (node (node (node (lf 918828891648401546) (lf 954870334661230632) (lf 945863679390810162) (lf 918828891648401546)) (node (lf 3825639449) (lf 9298140890235679752232) (lf 3825639449) (lf 3825639449)) (node (lf 133605092909203) (lf 1107974028549603342) (lf 133605092909203) (lf 133605092909203)) (node (lf 7583965233) (lf 909805195020681230) (lf 7583965233) (lf 7583965233))) (node (node (lf 47830836387863) (lf 8043699229632225706000) (lf 9224471024023693590598) (lf 47830836387863)) (node (lf 12819325111) (lf 9150539919346505515054) (lf 12819325111) (lf 12819325111)) (node (lf 1108007568553951430) (lf 141302814277658) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 66528440393817) (lf 747678904554307604) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 1319065) (lf 6862963500321660567580) (lf 1319065) (lf 1319065)) (node (lf 117661167575234) (lf 9371927876426256826426) (lf 117661167575234) (lf 117661167575234)) (node (lf 14832804045) (lf 1157562556342026308) (lf 14832804045) (lf 14832804045)) (node (lf 9445881521099197104318) (lf 1098986069003108374) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 855780697969049742) (lf 6863008537417445982238) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 44535523139655) (lf 9150666044325327929434) (lf 44535523139655) (lf 44535523139655)) (node (lf 2007269) (lf 747674506507796492) (lf 2007269) (lf 2007269)) (node (lf 3490127) (lf 1071967769371164698) (lf 3490127) (lf 3490127)))) (node (node (node (lf 113810124955787) (lf 1144052856904466556) (lf 1098989367538040882) (lf 113810124955787)) (node (lf 4094124083) (lf 8855274919476792344620) (lf 4094124083) (lf 4094124083)) (node (lf 64327135043605) (lf 1071945231933227028) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727597867093) (lf 882783596854001678) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 50031738740763) (lf 5829873772398985314328) (lf 50031738740763) (lf 50031738740763)) (node (lf 466993) (lf 7527172400960118521908) (lf 466993) (lf 466993)) (node (lf 16711885013) (lf 909818394999078950) (lf 16711885013) (lf 16711885013)) (node (lf 9445854496202495295672) (lf 9224119715764967358484) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 100067236446375) (lf 7527109337371195686940) (lf 100067236446375) (lf 100067236446375)) (node (lf 14564270279) (lf 9298113886230101524552) (lf 14564270279) (lf 14564270279)) (node (lf 8523603999) (lf 1157552661139882058) (lf 8523603999) (lf 8523603999)) (node (lf 3358983) (lf 1071972167417741334) (lf 3358983) (lf 3358983))) (node (node (lf 11879702673) (lf 8043699237328807100446) (lf 11879702673) (lf 11879702673)) (node (lf 131405666967695) (lf 141303216980001) (lf 131405666967695) (lf 131405666967695)) (node (lf 136904835670185) (lf 9224119711366920847372) (lf 136904835670185) (lf 136904835670185)) (node (lf 3490145) (lf 1126035154961088538) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 11275534480) (lf 3473789) (lf 8560181054193896308774) (lf 11275534480)) (node (lf 16443187381) (lf 7379517376979811090472) (lf 16443187381) (lf 16443187381)) (node (lf 5436465169) (lf 1157536164304470028) (lf 5436465169) (lf 5436465169)) (node (lf 69826572574767) (lf 9224263826554996965388) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 14026940559) (lf 9371648630159615164432) (lf 9076689904751377694788) (lf 14026940559)) (node (lf 4094124061) (lf 8855419034664868462636) (lf 4094124061) (lf 4094124061)) (node (lf 9002984002601856041108) (lf 127554154201110) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 9298276040563618382004) (lf 9002902898769591320590) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 990895282853224588) (lf 9371720692151699734552) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1614019) (lf 9371909859828724056118) (lf 1614019) (lf 1614019)) (node (lf 104576584825608357357895706) (lf 115454224252961) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2072701) (lf 130849265893398) (lf 2072701) (lf 2072701))) (node (node (lf 3959808045) (lf 9371927859933582409756) (lf 3959808045) (lf 3959808045)) (node (lf 129207314800843) (lf 9298276018015710412876) (lf 129207314800843) (lf 129207314800843)) (node (lf 663585) (lf 1157559260625666158) (lf 663585) (lf 663585)) (node (lf 3490079) (lf 1107976775717404698) (lf 3490079) (lf 3490079)))) (node (node (node (lf 86321394720907) (lf 963877532842246168) (lf 8781695105466144456742) (lf 86321394720907)) (node (lf 93696104730989123407855638) (lf 8855355982071061905448) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16174948497) (lf 141296774037518) (lf 16174948497) (lf 16174948497)) (node (lf 140203773255855) (lf 882783596853772302) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 99516339626131) (lf 7822194185559232315408) (lf 9002920943954426413126) (lf 99516339626131)) (node (lf 16980091053) (lf 9150422825756193669166) (lf 16980091053) (lf 16980091053)) (node (lf 119311441748167) (lf 141300398063642) (lf 119311441748167) (lf 119311441748167)) (node (lf 140204444672183) (lf 9224470993237368012814) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 104464343359630) (lf 7379409283991684235292) (lf 104464343359630) (lf 104464343359630)) (node (lf 1026932878649893058) (lf 9371864826031473524794) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 8389369947) (lf 945863679390810145) (lf 8389369947) (lf 8389369947)) (node (lf 69826975227999) (lf 111055640870934) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 4228243495) (lf 8855220868584682405918) (lf 4228243495) (lf 4228243495)) (node (lf 114912724082885) (lf 9298239993616737894484) (lf 114912724082885) (lf 114912724082885)) (node (lf 9445732885817342951584) (lf 9076437672385918910476) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3408193) (lf 1098986069003108378) (lf 3408193) (lf 3408193)))) (node (node (node (lf 2080514063) (lf 963877534855512118) (lf 1107993268392067122) (lf 2080514063)) (node (lf 8120639513) (lf 9298275998224501112872) (lf 8120639513) (lf 8120639513)) (node (lf 8929206032956583854226) (lf 88520618328084) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 132507191877809) (lf 1098956382188814350) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 47832447049751) (lf 8043708236831480463376) (lf 8781695125257353756746) (lf 47832447049751)) (node (lf 12819292335) (lf 9371927869829187059758) (lf 12819292335) (lf 12819292335)) (node (lf 5973401625) (lf 141303619682330) (lf 5973401625) (lf 5973401625)) (node (lf 66528306077785) (lf 909808493555564564) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 15369412777) (lf 9371720694350722990108) (lf 15369412777) (lf 15369412777)) (node (lf 57729259987013) (lf 9298276008120105762874) (lf 57729259987013) (lf 57729259987013)) (node (lf 14832738461) (lf 945864782056669254) (lf 14832738461) (lf 14832738461)) (node (lf 1056893) (lf 945864778902454294) (lf 1056893) (lf 1056893))) (node (node (lf 8781505959783715618958) (lf 9371765731446508404766) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 61028197556295) (lf 9372063002007264231514) (lf 61028197556295) (lf 61028197556295)) (node (lf 66528037642281) (lf 945832893064888332) (lf 66528037642281) (lf 66528037642281)) (node (lf 3359063) (lf 1044950569250865178) (lf 3359063) (lf 3359063)))) (node (node (node (lf 927828394321764490) (lf 7526956208386795044880) (lf 1071972167417741362) (lf 927828394321764490)) (node (lf 4228341787) (lf 7896107278036934131756) (lf 4228341787) (lf 4228341787)) (node (lf 134704738771155) (lf 17247191062) (lf 134704738771155) (lf 134704738771155)) (node (lf 68177774944340) (lf 1044913185855258638) (lf 68177774944340) (lf 68177774944340))) (node (node (lf 15944730714125) (lf 8043483061248158040088) (lf 15944730714125) (lf 15944730714125)) (node (lf 1564861) (lf 8855364995867386429492) (lf 1564861) (lf 1564861)) (node (lf 16711884953) (lf 1044926381672955942) (lf 16711884953) (lf 16711884953)) (node (lf 68727731871803) (lf 945837291111596052) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 1384489) (lf 8043618171436002656284) (lf 1384489) (lf 1384489)) (node (lf 14564270277) (lf 9372026963314640552008) (lf 14564270277) (lf 14564270277)) (node (lf 14967070879) (lf 1157560357721391178) (lf 14967070879) (lf 14967070879)) (node (lf 3440913) (lf 1108013059601661974) (lf 3440913) (lf 3440913))) (node (node (lf 16174686381) (lf 8043708244528061857822) (lf 16174686381) (lf 16174686381)) (node (lf 131406606491851) (lf 137449759055994) (lf 131406606491851) (lf 131406606491851)) (node (lf 1117020815994978472) (lf 945832893065084940) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3441009) (lf 945847186716246054) (lf 3441009) (lf 3441009)))))))
set_option maxRecDepth 524288 in
private def p38233 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d9459582ad0a9a1dac592842b03e205443b48b290eb60c6c33b84e313bf1ba4405880d0eda1dbc3c9877f0fe6043404885a1025a01748e789de89bb1d943b58b250ece2cac8fc87650ed62c943b48b2909ba177c512801b1196007449191ff23fa477c3b2876b164a10ac3b48b2909d6053c3b38b2b006202543bf87810ede1dc43c487c30fea03a458f897300a2446258fc7670eca2cac3ad85a906360c1c2a682ad0b420bf409a914689bb1d943b48b290ed62c943b38b2b10c216ec2db85b10c1a182c5378b15240a48048fd83cd07a600ac018804f00a2232c4b9815103e2153415691f50efa1db43c9810d021e02ac8fb849b09ba2c7c2278006a40b1d943b491ff1651480e0248006a4031d943b48b291636138c3b38b2b0cee1d6c37488110ee21e94406876f0efe1dac592860b162a183453785bb0b6247f48fa83d3066a0e046c981850d4a056c51251f58062013c465815123e947fe12e825f144a007449151fd83de07c4512801b119547ee3b2876b164a1d9c595833323f3182c58a51f78eca1da4594876b164a1d9c595875b0b7616dc2d8831b061e02ac251811d0cea25cc37480ff101a1834305876f14de2c543bf83d3009e232c0f891f5885602528f9c80b23e3206c40c51ef88f2466440551ed8bf2364a8f5c66d0b991e3e3ba878e98f731ec36a8c74a3d334a41438d98a3cf03d48f2c6ff19cd478e6d482871a5d47862d8831b061e047a8efc7650ed62c943b38b2b06320c3c30681b514dd2f5e6b783df1b492e563b58769172a182c5eb51af8ed61da43b291af0c8147761d9838ea3b706a40d151d98eca161c2df51d78aaa047a8ead1d505420a744ae51d592ae0aac4c251d38ec213742b285a0a3a30c841ac51a78b521d948d351cf860e16a40a251cd8eba14ec38091cb8b421d1c8c987eea3930c9426751c78f62086a8e2c15505660b5c18e51a185be46828e1c5d302cd470633585cca37f07cc0da51bd89ea1272333c76b0876199a60ccc1718320c728ddc66f049146e63b58666a36f153c2a88342a36b0e4c20751b38f7e0bf28d8c64d0c5146be2e386c8a35710bc8d585bea35b0c7c1a05195a32a0bf2490c4b5047224828d5c36d081d46a61908006a34f103c20a86050c85469633786c8a3471dd43fd51a182ea09128cfc76f101946762d0879310361fc28cdc1550abe014408f519990361f6a3fbc7730fee16828cbc5a5081d46563de9193904e20928c8c4fb0de9463e2e88340a31b17dc37b518b922e19e448a5189866612623d9c80f0f65461e33785cc98cf17641e6413f82a604fa632cc6518ce0c728c2c2851ff1460e16b828ea3030ab48bc517f8bb21732257c4af095216823dbc8270f6d45f630185cca2f70c841a9474b8eba1d2a8bcc75f0a9a0bf408787bf22ef206c3c951758ec6196417e880110061f0a8b9c75f0ec618528b8c5a10fca209c3f7516f8bae17323efc8270fbd1f4e41387d2a2db08940b4516b8ed61d9c3b28bb90c3e2ec2564c76714d22b22516c319060e18140ec4a2b8b760c6c18c804f0149289e3b58769145a289c2ee8a2aa2c707040d3516187aa0e4289bc76b0ed2458a388c7110c061dac3b291370c8145761f08390a26f0c1c38886030ece1d94187915d0e22458420183fb226d45a61ad835f067e354a8b3c66b0d35458618387110c061d9c3b285b10b520c3c8b08530a2cb1dac3b485e10bc62c8a8b1c5e10bc62f328b0c6732295457e30191078ed61d9432047118ece1d941878307220e1c448aec28f0e31456e11e8c8aa28f050c4ef51198c1a29ba55bc3ad06611c4638891470a02441c0b58319060e34940ec91451a5a05ac3b48765062a0c1c3378d31048e070c55b91190895456619183c50685455e2368448a2ab030c003514d81fe03e289dc4a508951c468a385b10b5214c48a6866b0cde1c4489d8ccf1b1645540098d60a2ab363411b8d8902d60c1c18a824706460c648aa83fd03be31340e48285155d45566c6823702d60c1c18a824706aa455436a83791b0945563b587690eca2ca4591861d163144ee89d8cdf1b4e450e1429130a277450c0b58307062a091c89d51538386068a89dc501227545462368330a2771da43b3820b2276112255bc7690eca070c55b8ab3229f1aa4225514da20e45163b387652289452e1478714a293369c2368d52a28f441c3b387650ce645168878714a28708dc89a51418026356289fcda107be35aa89ec2450d9544ee33d867d164d44e607f80b6a26f002c0098c46a26b08d46565133814e001a898c237041d44be05f8006a25b1da43b3848d0d3544ae10b820ca25306a40d2512780520202890c3ad071d446635691138d5e2ba2888c6ad176d29a63b58767222629a2883c7670eca171c303910f0e2e4444280816b060e0c640ec85c7071e449c0e191192242441a893d113034544961d8838ea2471da43b284c90d914486696911f850a083a88ec0292237025c04051198ed21d9411486cb222f368411b8d2ca22b0ccc1e651138ed61d9c307861115c544466658d790386069c1428d1c94d329a43058a66a21f0c3c183828ea21b03fc01e510b8b9244260148006a20f070c66d5105899e1b22881c60f0c222f62880c00f0026325287fc1c3194d43f60e181a6a1f7070c6c850f9884e07bc2f08658a1ef16ec2db83510709) (ReplayFast.packedGroup 6 0x209c3da442580621dac3b28875084a001c18d83150b6e03bc05587670eca1dac5f3876917ca1d6c2d885a9060e029c05e80bb0172050c5e08b070d4a268450c85450cee0a9c5fc920b19be1e64079877317b620843dfc5330df21cb2212c31b062a16dc07780ab0ece1d943b58be70b520c1c0148147143210944d0877d808e0114565886a884b052c01887670eca1dac5f3876917ca1d6c187854d055a482c3c9876d0f7e1094553877d14ba09740f482fd059a0b1c26e918316b91df63b2876b003a005c5bf88f103d6488a212c7670eca1dac5f3854d029600c490587930eda1df40148319060e010402488f110d6109404a81e503da2b9452e818b03ad488e214814d0efa0252910c14d01e615ac8ced19d0219487e3b587650b7616c418d8319061e0f3c1cd802d072e2f6c052811f239e2ecc47889a11432018c0798c36a43b097c37280eb1026486e3fc878ca4330d7c6a984b11a85485e909921506be43ee87d8d00a42b33d40e18d64a42735340e18cf0a42300b4003520f8ed61d940e98642a41b358c6bb83df1b21482e156810e97431dac3b2842308322eca51ec76b0eca28f42ee8ba0947b1dac3b28a3d16fd48263ce87eea40f1dc43c052058eea1fb23cec8270f3948062db85a9014e133a491c92323ff1d9c3b482250d4947ee0758b15021d248e8f689230d1647e60c58b9c96d71da43b286690d922c962528446924712344358b6b09ba248c33485b70b522c92491cb6b09ba123443585b70b52248c592c4d1164947b63b48767044a175c34e4b6b862a0c1c1224b25963e1dac3b4876516d52bf63b587670eca2bf45928be6a26b144c2254ba18bc629725cec5d702cd2e3e6a983b11afd28f62ef8a3c96d72cfc3058be50d5a2f4259fc7690ece1d945f486ad17a92c963078aac95fb1dac3b28afc963f34c489a8d0c95fb182c565c611154d2a363b48767018202fc3524a45862a0c1c12449fd87020cfa4c8c7750f0923760928c4e90d71d943b38ba30ed62e748fc89fd11ba1da43b581610bf61da43b28ba10ed62e7446e8a450bbe21ac6948765061e0c1c6cc8291050e2cfa435c7690eca2e843b58b9d11ba29142ef899113fa2c7c0b0886b0b9a180c6c891db036e2daa4c8c9fd02c22ca410887690eca2e843b58b9d11ba29142ef886b0ece2e8c5468677171e2bf4390872b1b3226445658bf50c06173433786731a5236545928d8497eb0c6418a830f060e077401480070186089a4c8c7690eca2e843b58b9d11ba29142ef81b71322180c6c88b6b838605e46804991836e1da43b28ba10ed62e7446e8a450bbe2fd44fe81ef04ba2ca4018876717460c5418786431b22089c0e280ab019645e44c84b1b8e2a09d40d24afd8ed227f40b0876b11ba17ea546c9fd02c21da43b28ba10ed62e7446e8b1a93fb1da43b28ba10ed62e7446e8a450bbe1d9c5d18afd02ce19e42eb85d31b2523763b2886b0ed22e843b38ba30ed62e743ad88dd16d6139c2ee860d151a056c0ae8afd067e19e415382590dd2202c3b687b1043602ac8f6892b8ed21d9c2db85b10d3a1a94336849a91bb1d943b38ba30ed62e748fd8765003a24ac00d88dd0ed22e843b38ba30cf21d942d8831b061e27f405580ad023a26424fec7690eca2e8427582590ece2e8c153876b173a10ac0f88151165200c43ad85a906360c1c10d87b10eda1df43c387bf0122039c17e805d0262051c4fe51fd89d603aa8fdcafd02b647e63068a8ca3eb174c8e3c76b0ed206342fd5147846e137288cc19d0bf52ca618783190eca1dac5ce8767174618340da8a8c964b082c3568446963f19b46c2876510d6089463a868b23ee2e3c2378d44963729142ef85fb1b252c563c9881b0f0d2c4e3b8880095df01040034a258ed61da42fd801d0bf1277e3b587691b2625ce0ce860092471da43b286ca91971ba41b488110f9b200c3e646a58d4a170c34f44dd8ed61d9c3b28b2b164a44643b2876b164a1d9c59584dd23f1218605584a289bb1d943b48b2910c2248c12f814f09ba2c4c273876b164a109c4ef8051009e25cc46581f123ea1dfc3c0876f0ee21e243e187f5163e03a24efc7650ed22ca43b38b2b13be19e457788611246097c3b58b2509ba2c4c2ee84e7084e16ec2d883d3064e056c1b48a250fa207bc0c28a6f8eea1ea24efc7650ed22ca4430892304be1dac59284dd1626177427384270ece2cac3ad85bb0b621ba43058811162a1dc43e6836913be0c9c1e9486190c21d943b58b250ed22ca426e8b130bba139c3b38b2b0eb62c6c53780ab01922bbc15382590dd2202c3b691c6963721843b2876916521d9c595867915de032453749df80621d943b58b250ed22ca426e8b130bba139c213875b04be1ba4406876f13be053c3bf89730096232c0f8809493bf00c43b2876b164a1da459484dd1626177427387671656277c30588cb009e2c52537c5b706360c5407748618eca1dac59287691652137458985dd0ece2cac4308b1b0cee29bc1a0918f0baa364a537c765163616c42dd87650ece2cac3b58b2509ba2c4c3058b1507a600c41e6802b0ed22ca42ee88610b6e0c6c18a860d14de013c02888cb12e6451c12f825912462bbc00380bb01dd47de2ea8342a3bf00ac00349df8ece1d9459582ad0a9a1dac592842b03e205443b48b290eb60c6c4ef51478ece)) (q (ReplayFast.packedGroup 6 0x1ec43ed8bc10cee02bc08587950ede112c3ee847887771d943b583070b52086c18d814314320c3c09480f116ba1e1c5e08819125e02bc1dd48198ed61d943c38bc1060e16a410d831b028628640788b5d025216dc18a830f01de02ac1ddc3bb0df20a523c3c7650ed60c1c2d4831b028628640788b5d0f6216dc18a87db125e03bc3b2876b060e16a410d831b028628640788b5d0f621f6c497812524461e1c016839b124631523c3c7870eca1dac43a80068fb71d943b583070b52086c18d814314321d9c5f388750ed22f943ad85b70b6213ac12f80d701aa2f4426e844d09a214cc35386c50df217343df86750bb212623dfc2ad0a9a1cb48f986e48f0f1d943b583070b52086c18d8143143203c45ae81290ece2f9c156854d0ed22f943ad85b7061e0a4c37c852d015202ac1dd8bc1018602f4583892f0cf2096427580d70e5a2f4440c84d10edb1db4353880b0dc90eee3b387650ed62f9c156854d029a032c3b48be50eb619dc271872d10322074410876d0ede1dcc3c387f10fba1e642d0847b24160eec59483931766107c20d88f116fe006c00c8a5d125e097407547b1861e0c1c3038294884b0ab42a6875b0b6216a433a85d5246a1efa10dc21b084a1db43ed87670eca1dac5f3854d01961da45f285bb0b622bf41e9832706662f0433b84e30f6211ea57ec86b1457032c18c830f036a2bf23d8c0af1455086e3b387650ed62f9c06588750ed22f942dd85b116fe086c5e0867706820f4c435832915fa3544352815b0f610d062ec8340974306d4553c3d10ee32bf4435421b8eca1dac10d87b10ee22c1c0568a2b925e0c6c18a80ab0b6e03ba3d8c76b0eca1da45f28a3d0c0232823b8c21b015610943b688190ece1d943b58be7055a1534065875b0b7616c40ad87710cea1cb457e8b2907a6122437c87670eca1dac5f385b10b520c3c183829116ba1bfc2998bda8ee30c541878226843710943b687b10f261d9c3b2876b17ce0ab42a6814d019621d43b48be50b760c6c18c830f060e482c085821b160e28ac47880a518c2030c0038069051e1dc450c4a2b8ed61d94043803314562a9a10dc67904b2086a515c15b004510963b2876b029a1da45f28787084a24bc275825f01d110963b2876b084a2c1c2db831b062a03bc911822519551df62db831b062a02f407744258eca1da43b58be50f0e109449785b706360c5407787670eca1dac5f3876917ca19e410880cb10ea32ac3528923092e02f490f8006884b09640a684eb015a039a065c7670eca1dac5f3876917ca00c4212892f029e13ac12f80cb160e28ac91985b106360c3c08e8a2b0ece1d943b58be70ed22f940658b070cf221d43be8007151a32aa515c7670eca1dac5f3876917ca032c5838679245e2864212892f04be13ac018875b062a0c1c06a84dd04921a9c372880b0eda1e4c5728a2b13412b960a7854d015a482a515c7650ed21dac5f28425125e097c275875b0ece2f9c0658b070cf248bc50c80d509ba0c5418382490d4e1b94405876d10321ec415388750b620c6c187811d015608643be8007151a030466f8bc10a8a1cb437c828924551df63b387650ed61df45f347a581e647923b8c0f116b91a2e63d8c7881972b948fa80ca8c7b1e2c20cc8030f49032e20c9237084a007c06580970baa48d491b87650ed621d40b2804b1456268443591f70d161d9c3b2876b17ce0ab42a6922f14322b943b48be5084a24bc275803110ea1d6c2d885a906320c1c0bc85cd03ba1814301863d0a5e2e849108bda883348dc20c87650ed62b943b48be5084a24bc12f84eb00621d9c5f388750b7616dc2d88319060e0e1400f809702f605e406586750ee2175c0b280410096077400389a10a9a0ab45fa80af17821a2c24d85cd089e18f48e84bf5829e47ea3b8c7650ed21dac5f28425125e13ac0a7875b062a0c1c055923881971d943b5923714ba48bc50c8ae502d61da45f28425125e097c275814f062a0c3c11380ab01d648f43c580cb0ee22a9c3d281e903011066212802481972b943b5876502f61a9c055922f14321da45f28425125e13ac0a7876717ce21d43ad81610196035c5e886c50b9a10645e0867724391066572876b0eca05e40558a5d0ed22f94212892f04be13ac018887501862fd4003863d008201245d988f110d610640f6922881971d9c3b2876b17ce32ac39480caa47b0c54183824909ba03546558ca10daa32b291dc4c9049148e612486a7243948de0c58ae4a46b1da43b384890cda1a6a3c4c80f0f1148ce4d0854d015a482c58a80e68f831f0417e5231863600a48e7522f8b520c6c1838142a45b16c418d830f023948ae1498b5c95cb1d943b58425125e2b943b587650b520c6c18a83070286286406a824509b943fe2e885f895cb48ac643876b0eca48b4619922f15ca43fc2048646a45f321c9168c330eca1dac43a8319060e076420483550c8228b41b88c9b0b7616c464783cd076221aa916c76b0eca0c64183805d0382075c572522ba202321a914c14f01d60254913c789101e1dfa912c14f101a204c3b787730efe1f043c6809105fa04c407340cb81561d943b4876b17ca1094497825f09d6053c018876717ce32ac07386770cf21e1c5e08b070eda032c3c9920b1341488e3b387650ed62f9c3b48be50cee19e45e080c9160d2b2e0e38d068f6b) (q (ReplayFast.packedGroup 6 0xc3c34f85b1063604741cd44af9ac632842598d84873712bc3b2876712562c244d2814d0cea1da45f4887701961d6c2dd85b7062a0c1c465825f09d61dbc2ee85df170a298c1c2801b073623d401881f1085602543bd87830f02209c3fc88030f56204c3c586e501d21a9c40680072462287406b80d517aa2cac87b824d02ea2ee40b58aeb00c60b4431081ca901b00040ad80528edf1d9c3b2876917d2232c275825f095e26940a6869f0cea21dc3ad831b0b520c1c63a880d0dd202bc4098bc50ff21e34074876f11ba001c228814319ae2f840798a1c91bb1d9c3b292310052287446e8cd68edf1d9c3b289a50d3e1dba4d0c3bd07a62e8a465c7670eca1a7c371c31b0b6e0c54371480d8ece1d942db85b109362f445e244af8eca1d9c34f86750ed22fa4065875b063616dc18a8327095e2e14465825f0dc703bc49844af8eca1d9c4d287670eca1da45f484af096f097412f8a63003a24c2257c37115be1a7c33a87670eca1da45f480cb0eb616dc2d486e3126213ac25785df14c6006c47a81f10856203437286a7099a2f5425b8ba306662f140578c71134231b225bc14d0a9600d404a87850f021f2440187fb0f16168425b80e8901b032c21581f10ece1d943b48be909d605344068813101e1fe43bf878d012a03ac01a80af17460ccc5e244af8ece1d943b48be90dc624c4275837115be053434f867501961d6c2db85a918ea361437480af101a204c5e2880f0ff20ccc3f9878d174603a4211854b095e133c5ea46e386e22b7c0a685d70cea1d9c3b2876917d2032c3ad8019003a23d453181f10856177c6c28d63134236543718669101a1a6c40783330efe2e8c01a809493431d9c3b285b70b521a9c25884cd17a924ae3b38765134a175c34f86750ed22fa4065875b042209644958327134224c44658be51709232e21385dd09ce232a5f2c01d173926862eb87690ece084434e86690d3e24ac56f86a50eca2fa406580ad18ea17745c2833313422e8a5edc7670eca032c3078ba297a331d46a2846f1b09248e6c28ca109662f5234fcb5d0d3e248c2dd85b123fe125c1e94bc18176001a34fc923015619d43b387650ed22fa443b80cb063616a418380310092013c02888f5134a07c42158007014e050c50e8b3f0cd22f045e2869f09c602ec498825f24512f060538b3f0d4e032c21581f101561d9c3b2876917d21d6c06180bd161224c412c82a509d648943724bb38cd22dfe2e785cc96bb175c8b64b3f8ece1d943b48be90b6e16a418a830709a209245ea84dd0d5a037c6564b2981961d9c3b2860d00662692583c32106e20cfa57ec5b107a52b7e2ea9234954f19a45b584630d352a8e41087998ff21e6252ec6690b9928c61b880249343032c3b387650b6e16a418d8315060e134407782490c16137459f8bd51262036c656439ba21e0e6a4b4c5d50b9921d643a899f130e03dc4a8487590ea27cc0798b56924f336c3268cd68f4b0c842e6476f984a335c07f8c74873716c41cd83210ed21d9c2d4876f0f4a14cc33685d70d36114400347a58b620c3c3b387650b760c6433587150c0e2e823b7c76f0ece1d9433587168edf16c4187831b023e1d942dd831913420e745ab876f014a473c46a89f301e6304401981b50f491dbe3b2839d16ae16c4187831b023e26841cd85b70b520c54183896919ce28c43b78ccb0a26333c077814318fe249c4f980d501ae137491d8b4e94630c843b487670b7616c41fe83a5075617042e383550d3628ae19983d292d31d945ab85a906360c1c079814313e50e761ce828b12d126863b38765134a267c4c386ff073a25a61428d3287370c6418781b5073524be07b8ce68eeb1dd43d0439d99ce0a1c65b439b873a0e6a3d2c7670eca2ab44da8aa30f4a29ea3edc31501de00821cec02d125d0e6e18c83070fb624bc3b8839b072e0e7488381dd0b620c3c18d811f01961d9c3b28969134a18344af49698636473c2dd8319014a032c3b3876512d2183447a8aeb177200cc0328c0492d3032c3b28a9114d626d4551862101e6336a497c5bb0b622a9a478c0cb0ed21d945b085df146121d607a80f11425206632680ca8fb70c6418781b48f271d943c989688f630a2c0d247938ece1d945758adf23ce2b0a3c3c0f519cd1de63bc889f0072231a3bcc035006e257a3b9cd011b2a08dc694476f8b7616c41e8892284370dc401040cb861e032c2d8831b0eca1dac10d811f1341086e10d80cb0b7616c451583d116511db666583b7182110960da877087770c3c183829084370e1c10d876b0ece1d942d4831b062a0c1c0a18a1907762f6c079876d125e035426e842519ce181c8dd8712884b1d9c3b2876b17ce0c3c18384248edb1d943b583070b520c6c0a18a190ad603cc3b38be7055a15340a685b7062a0c3c07780ab02161e443bc87e50a3e109637c86ff24550eee3b387650ed62f9c156854d029a032c2dd85b70b620c6c18a83bb0eda24bc07780ab2446042c66f879912461dcc410842507a51db61dd87650ed60c1c2d4821b0636050c50c876717ce1da45f285b70b62035c06a8bd109ba1dbc3b68bc1089a14cc26886070d8a1c523b6c25f09d60ab42a6814d0eb60c541838677015e042c3c9876d04911dbe10d87650ed60c1c2d4831b0286286406b876917ca13ac1dd85010ece2f9c156854d029a) (ReplayFast.packedGroup 6 0xc641878ba0839307241c081c90ba21a7a0e4c03f00ba0e6c3b387650ed22fa40658315061e12dc5e284e3039217742ef8b8514c6006c00e81ef11ea24c40a8842b0126097c3c088030f1603ac05580b10a9507260e485950ece1d9443b8d630d1631d43b780068d171d943b384b7178a1da45f4839b1b2619ec5848315061e02ac11344b78b2a1a2c25b81c90ece1d9443b8006896f358c3b38765096e31d43b7c0a72402248a25bc39b1b261d9c3b28315061e02ac25b468b839200fc02e839b0ece1d943b48be910ee032c2db85b10bba177c5c28a630666006c0f7801d1746001c47a89310846054412f84eb01261e143c087c910061fec3c580eb01561274227845117aa2f8429e91d2839300fc02e87670eca1da45f480cb063616c41878029023e26940a681c90bba177c5c28a63003607bc00e88f5126210ac12f84eb01261e04401878b01d602bc0568bc516120ccc0ad87708c7b0f4419e459586e2032c3b387650ed22fa45c285dd039334a43b38765061e0c1c0e444b7844e34a410b8b0883930a3c66b828516c502ce3b5876906de43fa043cc55189e1b5462c403f810e02ac3b387650ed22fa406580b303de00fc00d801914c624c42ef825d08ea053c275863d01d500fe059803f06e216540f7808701561d9c3b2876917d2032c47a81c90bbe298c00e893104be13ac91480310ece1d942dd85b123c20f4c4d28035174507263b2876711ea0544059803f06e216540f7808701561da45f480cb0eb6072430d86591002201c40187c90f161ea423a8a63003a24c412f91fc88eb09740c241c9807e02cc1bc8319060e07240c581dd02f107266c88c4f0ece1d9418c830703923402059c03f068a0e6c3b387650ed22fa4065875b06320c1c5c284270bba139c1b389df0f9e1fe44028973189e02cc47a802303e2062c32c8d010c3607260e48a24816725cc3b38765170a021c43b831b0b760c640528475016617641a0833f0086013c8aa81688167032c3b387650ed22fa42ee839b0b6e16c46a2849901662f1223ac97301961d9c3b2876917d22e142ee808710ee029c00388dd194102ce06587670eca1da45f485dd10ee0ca42368ba31b0a010c8994087807e0e6c3b387650ed22fa443b80cb063616ec18c8315061e021c47a80a501662e142ee89df0d16176419f804f0243089c0b440b387361d9c3b2876917d2032c1b8837900361a2c53185df1b25021e01f839b0ece1d943b48be901960c6c2db85b1061e11d409089a5010e0dc41bc84a30d162f146c98c79185202cc2ef80331612298c0ad8aac810f0c6c04385b70fb511d6065842b03e2054401f83450ece1d943b48be9006202543c287810f92200c3fd87d10f1611d45c285dd09ce0d9a23ac03f07361d9c3b2876917d2032c3ad831b0b6e16c42d4830706e20de42518bc509c612dc3458c551b2635442ef847514c6168400e893104be1dbc074468b8ece1d943b48be9073616dc2d884a3178a0c5418785998cf6152e1138b08896f31e4635868b08da31c40efc6712245051e1e2802b00a90426275842b03e205442ee809506d21e143e487d0807f1d9c3b2876917d2032c18d85bb0b6e16c4187803f0bb617742ef8b8514c607bc1c2801d003624c447a814f04be13ac21581df012a48a43c187850f0202ac3fc87c910061f143fd878b01d2042408e87670eca269405780ad178a2c24199815b00b504263b387650b520c1c18d8147143a02ac3ad85b1061e301409081310266269417e81090b41077e3b2876701961da45f4803f0bba2e142ef8a63003623d400e89310b7616dc2ed8385063616c4187803103be02ac09089a5006602b4556815b1611077e01887670eca1da45f4839b23c226945948035155a2e8c0ad83331612077c5e2867b18f1077e8f080d0807f1d9c3b2876917d22cac25b8b2b03de2bac1c085950eca1d9c01f88f502a2077c3fc8783012602542a588070f921ea40c2819d14c5152e01880cb0ece1d943ad85bb0b6219645dc89a11a75077e3b28767007e23d45958aeb070216540f7876917d2032c3ad87a7100a196430d81df02d6065453182a984ba060a01fcb2b15d60e040f787670eca1da45f4831b0b760c64052801b0032298c498825d029e13ac2cc803f178a2f6c556804b134a02bc075878d0ff21e9c0c2403f8eca1d9c2cc8ba30ed22fa42758031073621dc2db85b10946126405580a7000e00fc02089a5155a152c1548bf48b331d9c3b2876917d213ac018839b10ee16dc2d88043009e01340038aad134a0aa42cc8bc50946029c24c4599815e151c5fa459587361d9c3b2876917d2032c18d85bb0b6e16c418c85990b2a10ac21188f51746029400d8019009e01340188a6312622ab44d2825d05522fd4057892a83df032c3b3876503de07c4531801b11e92ee63b387650b7616a430d83e9082a2ee20efc5bb0b520c6418381de92e71dac3b4897296571dac3b4897315d71d9c3b285a9060e0c6c0a38a1d189e32840928cd6925702ac2518bc483bf10540ef892a944b077c575492b8ece1d945dc80cb15d618843b3876517721dac575864700ca3142465c7f90f0520360f8842b01211dbe0a3813314390e6e1cd85d70ed21dac3b788cb101a067400f48cb8736175c512480d803617ea34fc7690d3d1dbe3b4839b0bae1a7e3b585f88737)))) (q (q (ReplayFast.packedGroup 6 0xc8c1d243a986460ea239ac7670e691bde3b486f68eb31d943ac46f58ed21bd2379c7690de51bc63b486f08283054c0a0414582a605123abc7650ead1d563b287548e671d9c39946e3863e1b8a34fc1570d3d459615e919aa2b7180c1a9c3210c8a0d4c325835b0bc91e8e40787a2a28f1c7c38d51418c960f5432247c785fa16848d187c6a22f1ae422587370a02445a412c7370a02142438e874904ea20940d28827035a1ef63de82fca26f0bf43e487c6a24700a404b8056a22f180c38c871f0c2a444e325864286b30c841ac51118c9619121acc40906b143fe04b807e9747083c5d1844a882f025c03e44118a260e420f0c4170b4e10420edc1db0606078267dccb1197f002462e4c498b6216ec1e68c4918860ec44954b17962e28944004cb7a22e341a3d5c8270f5532ae1d88d3a993b00440068c3297131da43b286cb04522e2264ac00d18b931ee2808390962f2c643b48765162d206639c881898f3316425c8c329713083c5cb844a87371d9c3b2839a96c72d8c5cb8b889687032c3b58767168531c63908d9297131d9c3b28b8896872d0c37e8bb098db35946b58d631ade304439c80ca98d7133c3674a3d8cfa2f4a19bc5bb0b6e0cdc1c24a1f943e28f2630c5bb0b6e0cd41c24b198ed21d9458c911109b92c6635486af163129266bf8a491b5930463268d6496df1b5435b4a358ed628d45b785e30bbe2db25b7c76b0ed22ebc2f08b6e943f287c51c4bf58ece1d942968712943f1abc50f4ba98d5e083a58bcb1717512fa652a8da0946b1dac3b48a34976f35bc5db8dac94a7294c6864be79ac636542588d8497cb1dac3b38acf0c1a2b4a565c1c11595294e67a84b119f528e63b48a5314712ede2588d8e94ab35942588d8894a71da4529913714a92dee2d485b709aa1da46b28d911a9a0d7c5db8a3994a62dec2ef8a3894b31da43b280cb17be177c52c4bb98b6216a429a4ba197723172590cba1172e1d9c26e8ba10dfa2c825f0c307062a091c1878da51a0e368469682370526336c1448ba097b71dac3b380cb17b21bf45a84bd58a02112a28dc51b0e8e1fac3fc882e97571c843824b4f8ece1d945d58b97169e1bec5a64bd18e721c1a3b8cd7f0e721dc2503c5b10b5214d43b587671af2281c54189309797335c6bb8bc98a320e425d5c7670eca2eac5a54bc58a2e112a5dbcda10972329a5c1cb83179235aa5c1cbc517052e9e55786ce95a32edc568861f175d2c5e58b86ab174d2c763b58769179a1aac58e4bc99ac212d464a4bc5896212e464e4a538ed6294a598c1b7034d2c7e1ea81b70c8d28865108c87163e08e46754a27947a1dac3b48a5b0dfa289c5ac85e31661296e3b587690ece296a5c1cd8d096632b2530cd6300223282529ca53226e2de251ec7690eca032c51e8a610bc22e0a588cb111add2ee61838315048e314461d8c59187e1ce48a34b478a2e12cc2254b11802232c2587c61f034d2afe512876b0eca2d0c30f8b46955f08a41074a238ed61da43b28ab915862afc55e8aaf0d5618746d04a1f8ed61da450f9165161e177c5884a21963e08dc8ad4a1f8ed61da45108a230bba287a56acabd0dfa2b8a524c7670eca2b545698a478df60e4251aca471492177451a4a618ed21d9451e8a6095b708d41074ab18e7218aa400c7690eca200456d86ab0d522ac256dc7650ed2200426e86ad15b52eb66d081c31a1929562ee8a5497572f2437e8bca97471abc3834a5b97c6296c2f18b7c97431d9c26e8b0b0df62c325cbc7010dfe00fa5c4cb63175a1bf45d54b858516069a5b1c7670eca2d045a386fb16892cfe39086d516bd2b361d88cbe94cf004c6884a6594ce1874532495794e2255c01a88ba9343187456e431b8382068a033c31900ba0c1c0ee83870b6216a418782950a6a26840338ab91682071c5034067870e16c42d48535063601748e783e7140e27ac0338aba93430e1c2d885a90a6a0c6c02e91cf0ece1d944fe81c707ce268456a8ad3159a1bf44974b2b8df629e2594cb391613183459e4afd875a0e32575d14119f12b661af832c955b06bc6134a83876e309a53aca750dfa2a82531c3b7185d1e1e3c38a258c46188406547878ed61e4c30e8abd12ce1c043c34a0799b614646d249fd99b60a2c6d249df8316341a4d2c06300ca26f24d0c76b0eca281c500861f137525ce28c838e92632e5c5c9860d150d24ae435876b0ece248e5c3861d150618345c448e1a4621dac3b38acf14022ec403088e1008601045c38611151d23760a680af04b603aa343c6870d2a173243bc1fd01492006559911315b11f6e31385df0d651ea607680cc8f430b04399478d885a46d23c2c4350aa216fa32cc7630cb11e0e21e80a48f031d9c13686910de51dbe0fe81b48dc717444fe469f84ca0722345c5a30b4e0f422ccc4ef0b0210bc2df45958b42482409d454b829a0a7c07a810a896f04dc28e92050f4110963368325014e123422f41c989e603ba01fc425039200fc01487670eca21dc18d85b10b520c3c1838007014e0a3c0a18b63143a0e7459f866f0e2a1c5c303853083931d9c3b2831b0b620c3c0e4811d13490e6e3378714839307241cd87670eca16dc2d884a3178a12dc05786e2896f1d9c3b2839b0b6e07242d884a3178a1da45f48315061e166463c442586320c3c21285bb03922bf20f7c5bb0b62) (q (ReplayFast.packedGroup 6 0x335492a81ab035a0f9492f8447089608cc11681d308ce11ac28487c71cb60f6c93e527f871a0f5493b5275842e082a920c5d902d146ae25a84a523a20f541c683ad076249d47a946b5844205a21f2cb1d035a06ac90583212462180c6688fe719aa490477091ab06aa199c322864103a61cdc1078e5b04fa4a041ed83e50d6a1b5c36c927ea5030e341d8860f0c223eec5d885d90e1217328d5c3d5080a10248d5838ca4ff1f1c28183b5071d49f61c68391076a0ebc28487c6a4f705f40bc8189049149e658e8faaa4ef180c8e8835509de199c26887510c8149d62ec8b06a4e70e44938c5151f5546ae6698cd7070e0eb41d88fbb0bb246ac1a1480b901647c43965231839a48c28d5c33f092a46aa937c3cb068549b61088162a4d7062c912526984220832933c4470416118c932c2110d41498e35885e70e6e192c307926199fa190292fc17d02f208a435c87370c92190c2189258a4bb1adc114817b02fe17ac2f3835b0c1e496e67e83548f731ae435b875d05921b7414687b70f721ef441485910e91496610191b8a4af0ec42378330a2271acc2f38737222549560d281a304ea06dc88b9253845205f2928c4b1096a3d828adc3b122b60cc2927cb1d072246de25291b6a2c314548b08354a49b0dc419e524b8a021c6a924c1d302f1491e1aa924586b60cb2921c40906a945060d1838d0c2e06dc8a0524188e2111a91fc1b7034548f6114923b834e48e60db817ca46f0d6c91ac3d506a944460d18617036e4442919c3ad08c60cf2918c18f02f148ae1d8838ca44b06dc0bc5223863e001a910c31f0cd625a290fc2852439482e30186ad864245ba32bc6ad0cad475e2368446a36b402c28a85d923ad209637c86b70d6208cc116882491bb19540d586168d5b237480188dd0d5a111c2318f330472082c35b82110da61b548da9046a3fb1fdc41748dd8d5a23748fe8ffb240b004479351fd8d5a2374301832122de47f41c683d5200a1b548f991ff86b60d528fec3ad0762111c23191e71ff1237637c84470896118c28085090a0647f4902838d11ba1b5423386b70d6208e4119875d0e923cac640882f07ae1fda46ec44b088e118c28091fd240a0e341ea85030a12180c90583d711ba3cd411c91fe91bb19ac2eb88dd243b08340d291f7842206a40b448dd8896140413a827704fa237438d871d047208b438f8737190a32048fb520b9e56408c11c866b041e482613a88dca40b0eb41d891e7201648060088f28a3fb118c301832122de47f41c683d523fe08e479a86d508da47cc794835b068147fe301820f0d7209d439b87190c821c7c3258612a3fb0eb41d891e71e5240548fdc23916dd47de30986b10caa1b6c3e351f38d62179439b864b0c81479e2ec83428d5b12d43568f32a36f0f548e846ad896a1ab4793515b88860e3a356c603096a12c425291e7041e069c35681b71e560c848ad916f07aa3cd48db838ca3cf180c25a84b104ea3cac190916f1e6a1b548f391b7875a0ec479485d906860cfc231835b236d479e1c78501088619fc341871f040e1c6439b86b2a3cb0ec419851e1835e0edc30c51d7871e11241d683b108c60d0c80551cf8daa46de33f860b0bc933fe8e88cfd87aa0e3232bd0010cae473c223844b0a1233fc67e86f9041e08cc11681a5041a06ac0d691b7226e1ac44188748a3a70d3c1c6835b075a0cfa32bd1cf0896140c2848501088e195c11c8f30a39f12d479851cd8cfa08328b7c66b22dd46ee1db838c8caf09dc13e8275207e180c67f8cfd0df2082c8db86b50e6e1d2438e8719105e20c4335871f2082084c23391370fee06ac32b8614a36f084423186d30cf641048dac66b0bae1a828d0c3b10659463639b86b0a3030f548bcc51507212c7628a844a91bb1ae422587370a021c72413c501228d206e2a885328f0f14043c344b7829612da407c2c9239918f618f863c8f7f1d7c3df480384c646823fdc14d22f11fe60a691808feb139446e47f3963a032a3e4c76923191ba63b086e88dcf1d84373410d829a0432085c14d0215043e0a6810e8e8f1d743a347498eba1d223a1c75d0e851d163ae8744811b0544046408f82a2023a372c7610dc902560a880948123054404840eb829e03aa073c14f01cd03a60a780e88e5b1d7c39647af8f921eba3cdc7c90f351fae3fc87ea8faf1fe43eb47cf8ff21f3a3cfc7f90f3d1f5640187d48fc3203c3f047dd901e1f723e5c80f0f951f9e40d87e68f73206c3dc4015904e00523f2c8270fc916863fd85a08fe31fd42d047ef8fe616823e2c7f10b411f0e3f785a085fb1f1417e47778f860bf200ac7770029146e3af85690df614fc28d51a3863e442209bc14b026d04e60a5813881270544049413b829604ea3c6c57b0f1946463b491908f431d9c3d0487782b221da3c1c1590f0507260ab81c8901b0544406454b8a82152a8cdc31f236d463e0aa91d6a2db0c7c8c7516b944a45aa08ec15502390cfe18f833e814b0564052411b82aa046a08cc1550231047e0aa811e874f0c8c1d3414382a6050a332c76b0cc9198e3b586628cc31dac330433d863e0cf21a1c31f06851176192845c88b70c9422d4459864a116287cc76321f10cee18f833a86af0c841ab435586420d5222fc32508bd1186192846087470c8c1d143ab86460eaa077c15701dd44b6336912c874b) (ReplayFast.packedGroup 6 0x328e65183daa71f353c9c4d3890cad4e361c6844707aa4e2e252917aa71307040db9383256e4de69bc92a8a7071a9c905938327024e241d8922b07aa0d541c7835b0a2a0cac2368e5ea713394c927c515249d4e1e25291d0a707482c301937f0bb20eb419f93850c8a102495c9382a70b1764333820303fe05929c1ce5b239e397a9c0c60308124b661aa92d923a14dfe2ec838d22820f540d483550c8a05949bec2030ccd4dee30181c1266e45046db819f22614de62ec92e0a5a70ec4969900aa6ef08740b353758336087e10f8b9ca6e714042245371887221da9b7c47723c94db62e9819d06f217f29b5c44726d30d6c2528356a6cf0e343078628a6cb0ec41a2864d2602179c1ad84e706aa0d941ea873f0c494d8e1ea862326c3474425286b8a6bf1b6c8ff85e4a6bb0d6c980424f86e2093c2278356a63b4c747cc535ba03a4d660088f2ea6af0ec499a535588c647929a9c67308be117425f8528a6a30fcc978534f814e3c0c1428ee2a69b1c7438982b50e694d2e15d8734a693099c379534786be46829a2c75304914d0e8e8835707aa0d6c1c6860f0bc94d065838371075a496a99fc0111ea14cf636a911382f205f40bf82292225093e1b8835507aa0e341d6833c8497093c180824aa67714048905339850a44aa99bc603035e0edc8a05335871e140422f846306614cce11c911ea66312248d6532f898a16fa243c0a7090e117a98cc5d5263147ce36a91f2a65b02b4075532b871e0eb41a153298026425a993c23d046e3cea992cf9b050a400a294c5230a5216fa991c0111ee94c868c28f90a63f1c6c39a82ff0eb14c761429000a637403c0e08e8ca63312241a153178ce6118298ac239041d4c4e3018b7ea4bb0d141d8930325ca497436d8364a6230844105530f87be0e32986c4310cc94c2e36a925ca607068c0d281b704ea05f411486b90e6e188c30f930307214c26969838ca60f06540bc53058c064882981c5010e2e1c7c30a53018c9a17a25bfc66b16fd45b61c0916ca5ff1d4420752fd8a2a112297dc46308914be61ad832aa5ef185c30981ad0e594bd63268627071e069c30987370a0209d438f8716a5e70dc48d652f186d60d52977c36f06a94bb630986270e331c7c39b87178e32171c38b52cf8386068c30792cf0c514bae3578626a5d317441b7835507aa4b841c652e7838e068a972c50907c60e421b2c64d0a921f340d581ad076a0d923e6c1c50e82189a2a4c64d034a068c30a8617058a06f42a482a106cb0ebc3e387f10dba1f341b285e4a5c712c425a8f2aa5c30eb458352df87be0d3a96ec38d0c42185a96dc37906a91e7e3cf82fca23700a491583d522354b6632484ef0ea2134296bc23b045e1f1a96ac37906ad4b4e1d686e28fab0fac3ea87f0a5a30dbc1ab52cf8712112a966c3ad08c60d0a965c5d122da0cfc27685570b7d4b2618f85d10b994b1e28a8f90a58b0dc41ab52c38a020e3a960d0d115b242d295fc71f0c254aee35b86b10eba0b3c8fe87489c1b0edc1d88e0d2136112c1c4834f06b60034748818b255b025c011515b8962456c84d5299875a0e248f3846308891ee61ed92b91a9e328c95d9299071e142428187b90bb24a3430b92ad0bba178495f47b98df219ac2ec87b8a57f0c7c2f5835b257b46ac1a052bb896212d47b152b98a2a0e3c22483ad08c6479a651cca3256f4abc58e8fbd256b0ec4959c38d25630f54950c35506b646823dcd2a10f714abe25284b523a20f541c683b11ea94ab646e91730346069430b8619036e0b1432982a102f205fc2f592ab8daa1b6c36e8d9b0f8d328e651929925530e34953c3d524cf0dc41aa47b991ba068c0d281b702fa08a435b86d324ce186415087b8a5330eb48d591e69947129c25a84a523a20f541c6927d06ae0d6c651527d8bb206a494c91f782fe0592651d173034606940db82c502f205fc2f585e90dba19541ea8f45194609dc93e4d4f87b6180c8fb8b1d24be06dc0e981a31a9e4a9436a92a11f9a003472f52a58d6e498c114817f02f54a860d485d7250d4a260d492889a9f180c92f81b7034e068c353925d0ec21b5436d86dd035a06ac91884412542353c1d8927e9a9f482c91884411a9e417493b827d07aa49f2950c1a9088217640b2817f24fe4a661d6860f067e0d6c2f451f7896212d494c92a122224a741c7851508860cc47da51118962180c2ec92a30daa473c1c7838d08860f5434191f72221473e2ec83ad23ce0cfc231835b239d4a8e7e6921f20d54a86918860324420f947a683b1071e14546618cc7252d4a7e0c58162a53b0ec47a6529b8daa1a0a94cc4b5094a482c1ab91d106b60f541c8838d08860ec48e783711ead4a5e8fc818b044605e40bd929585be0c721edc3db252a2c747f25295896a3dea949c18b02f54a462eb928fa5164a360d49286a51748fc942c18b02f149561d89150a357118c22350cf8bb2487a1edc3db24a24a141ed860324aa06a492f844703a64a24867838d076242640068e8ea19f433c23691ab2131433e86783e11d6d4a262ec928783160592942c3db0c06488494184b1163a3eec92a81a9088e2d742378ee0a50742647e49281876249ce28a838ea3570f847474cd58cd6180c38e871b0ea61cc418e43e5843e06245ce43db87b649cc1ea91d1094a49e21edd20b0c0646ac58e8cd11fce))) (q (ReplayFast.packedGroup 6 0x333439b8ca30d661b548568eb1219235261f0922a999b1c7438a85532695328e39b863f26c1209e8548d831b0a0ec418e838f0576492a340d0352072403c36a83b10d02209c1c747bb8bb2095496c83db04aa11a40d387bb194617640d481650c0648840c585d9035205940bf903520724e4436a838d24c60d1c2f54ca39f8e0a1483247bb8bb206a40b2920b03161eea611d30b0daa12949a14c219846308418e4825999e333418e47bba7224aa2234c25503450f6e12a8d4f104a0f6c3dd81a3035a06ac0d4816502d2003c0bf8173046e328c7aa83b124560cc4196838f08da1194234841b0a12366c6ce92d69947089482d92571e051eee41283db0346004c0d39381035a17042e192af163a4dfc1c7838d0a02142400587ba904b17641ed800f034606a40b2817f25d23d121edd31b07b51ee62e9927a8caf0adc6a49013260e05ec0f9826125290f6e32b87b907b6328c0d181a7035206ac9c0928722b617042e185d7241208a40bd817f104a0ec41af92c11a8f1b542f548259a8e352c85a905b1c1a1b54412838ea413170c2e092089a9f497c0098d4ea73719ac34c871a9a9f095498d8d4ea72f06a49c1c19d0ba6059292fc2552636497a7efc17f1fbd4c6e2e992d9834649de0d4819d02c9497e96c925f0c0609549cb92770346069c0d4827524fe0e3c2808515263605fc0b9800f046e3cf298dcfb502ca058c2e182110e361c7c7e6846d0d0949fe0d483b10c22183c84c909d0daa179c340926d82fe49b293bc25524be4b649cb86a70346069c0059383273607d493f86a707624c6c93b539b835a06a4301939b071a0e3c1ea85010a1214548e884a50f76170c0b247bb84ea1be438e871b0e6e1c7c35c8613047608dc20e828d07d61f5c3dd539b83520ec4308926d27364e7611b820aa737417482c93998daa1a029cbc5d7241649ec0bf81a302e606a411b8b5d1df6495c82952e9846e05ca96cd25f04aa4de4974838f0a2a4b640bf8173046e3e929cac6d524c54ba60d183ad23ce118c223927d24a14b662ec927ba3b6059292fc6a71a9e174c93d92e925b2497a94cc1af0345497e94c85d3256a497a974d27b0ba61a9c97492d9831a074496c817aa4f7174c98392e924f64a62974d2e91b0d4e4e1db83b11bf14e162368ef2a6b30edc1d88deaa5b3059c13082489fbf4c440b34d87a5723e4a6a7cd4f0cad0d4e27c80ee84ab09541a98fdf1b0d4b4e0ff86649fbf06dc7ef8013260e4d627efc1b7260e3f7c80e52a3a23a38527efd065095b450c7e34255836e361c983835304aa12b4009930700223cca256d195204109560db8d87260e0d4c7ef84ad002609523d6c46d1f390956258800d0c06176c0db87d507aa192439b86b90d620b2c12a9259076245040d584470396119423687ad233e1ba292ccff904723ca23ead22b240112b61a98d871fbe4cdc0db92a325964af41ea92590a2a2c741c784a7095a1f5295ed22b072214547da52a3836e4c1c0e09299a5a6445e1c785151f253f7e30185d3036e0c7c7ef84b123a60f5494c8645228206a40b285f525793f7e95c8603244206dc98385d31f2606fc0dc8cc519823e949518237041e082c13a819f04ee084c88b914105fa129c25683b5075e1fda6c3c353036e361c7ef9393266e4b64009928527094b660db8e15212e48ac1ea928525b14e4e87490c7268e42aa8b8d1710a394e16807934720694b6680e81c1223a3a6a7efc3531b0e3f7c1a992d89fbf176418f83531b0e06dc9c28fdf271f004c9ac4fe18e5614fc3e34fdf8c0645bc7ef91130daa3f8490f90809fbf3f7c90f907ca70b0c7c0db90c51f8e4e1480e914320c94e16301911322de1b5486452d9a18e00447bb4d879b0e4b649c084b1163a3f949a38fbca7033f2c940909aa5b3361c3dc8657002646560078f629b0f361c6a78657036e465496c47d5876a0ec41d78d351a721f5288dcddd22363ed28cac01323294dee7a1835f1e75465699b92ff24560f540079194a5ff003c7a652d99b0e353c32b81c100264b2e72a92811d11361e6a78d870cad4ade11e82371e85496688e8ddca32b44746e75111847a1ae26c3c5d9063e180c0db83871b0e44441ea8645270a0d0419f8557086e0f448dc8205224d444695c838d075a479c23184470c060c7c8b784b122223f226c3c5d90c0606dc1c38d87067e0eb41c6937b22820f541e481a90c8a49640b24d878c064e143228643085e4bfa1a9c1b706a64c1c95b92d91b0e362481b81c11d5e465497792d106de0fd420392caa5b34ba430181b725b2070495a86a727023a3296cd3070ba6403c1d8922b22820f540d4864506aa17d40b252b786a64b6495b538988620d5295bd2e9256d4dfe58e83b11f794b660db93070ba64ba493d81c125d24ad430186a725b24c6e1ea840907221454729527b8c061a9c92f922b07aa4b6292fcff9243e3e421a9d38906a64de48cad2b5215546368ca874886a706dc35386032416497c0b581c124f64e0498d8ead1d6248ac36a83d506a61924252918ca4f717649bf83ad067e4e1432284091d5a473c758525fa416180c93d938f076248ac1ea835523a21914324835b094a192c39b832b0d62497c3098677207149ee90586030d4e17649bf83ad067e4e14321875324f64e4681c91cf20694e3e80790a9267a42b29c4d38f2712) (q (ReplayFast.packedGroup 6 0x1f5e2b381a30c32185c29f81e7083a147432c8b130fd11b8e1d683b10dc63ef232bc5d31a9a404c0c681650cae059a127c5d3064a4bbc968836f0b020d0419f844f090610b41e891a3082508ee3eb823b0132093c0d381b71c1a4a146814e0da62a3834557caaf02f938368988f32849f0ec41c78501013208bc339824f1c1a08f40d4833108c6117c9a78477031642342eb81649c1b093c04c9325001e3d12127d22b07620f5404c8285065a0d6c1af83551f9508ee04c823b034a06a4127905b013217640b2818b1a073d14611c00f2005093e0d381b7049e3ef48a1820f24a6404a127c1a503521764934816884771f5c04c8c2320b61f5c2ec8d0304764a3411ece0d034508ee2ec80990476068c0d4816502fe4c947a2823d02e508ee1c6838f0ace140446e8275013208bc0cf82c522e6186430b871f0a7e0a8432987170e6e42b49928f450476093c83450ad8ce6117c98b8489094a4aac3584d038fae026411783ad239e479c244908c984702641428fbd050a026411785d918460e341c785671a0638340d181a902d2084410582391e3d38361c7850104ea1a9c0db819f02f205f430c81890e3e1c5c17182489a07237413e8277050a09d42208d030352067c0b2817f1b374ba47cd4d038a021be48b986190e3e14fc38b851d0e6e1f943f588170e5a1b543598237045a340c17e4c23875a473c8f384891fd91f5e04c8fe50fae069c0db90852286083c929903e8faf0a1484247bb8bb206a40b48211075a18448f384630d0909562ec8673064a12241a0836d06d64644294869b08b21cbc9974099845e19cc1928603013206fe2e985cc813302641178255037e068c0d387d70c06068c0d3827518460c948b787bb076248ac1ea92470026359a611c1a90daa308c280838f0c1e18442f3926d27311f5e13a8603064a45bc3eb83b124560e3c1ea8501248e308c56c8d67a0d60a147e64d4b9f3a0a148024c238daa308a3ebc3250c0645bc13a82550f761b543eb8c230a020e441c793210c1e49fc95283470bc9308e339871d0e361cdc38f86b10cfe129423184588faf308c6ce41bf837e026411782550c0619cc0d181a7035609d46a783b124560e3c28085670e361c7c309841d0cb21ff43e9801300160faa0dfc099045e06fc1d8922b034e0e3c28083d50c060ec433982750e361c7c309864b0c8a1f5c1f0931d03a639fc1428e5a8faf0ec4301867304ea1c6c38f861903524c743eb8275064a180c8b786731a96333494f4d4b8c7e4a823ebd067050a3f220dfc22f04aa02646a581a6813308bc0df80988d0306a48fb43db8026414a0dfc3db037206fc0db8603064a45bc3eb83b1245645041c783d5035206b428085670c8a192c309875f0a7e366c1ea86450c9605fc34085e70bd21b7436d86d506be106c6b387c68faf0f6c0e081b70fad37860098e888faf0954192860322de19cc3eb8de10daa383439b93270d65383630186490c860f541fb839123721404181830b051e1c726f0cfbf228641723ebce772286394a3a8c0091e510f6e12a83db266e06dc30186730ea21f5c1d8922b22820e3c1ea81a90a02192432287530c96184c38f871b051e0c2c15782b32372058c21b843f02fe016c2f4835f21591f5e6f08e0d0fae3fe2856ce1b267a37b2706c17d222608a436a820f20b9378699091130daa1eee7df828520b91d4612a86030ce64a146ce83b1245645041c783d50352140488386490c8a47441aa86810ea212fc333843b02c60c2c18883170f7536767fc8f91230a1f5e92c820e813308bc04c860304aa06dc99b86730fae06a46a783b124560e3c1ea85010c9219143a9864b0c261c7c38d8d9b040646e421b843f051e0acc02d8e01228637826cdc6030ce61c7c38d81b70c921d4c0b182af051d353e7dd914320b11f5e12a86031a9d0266117860304aa06dc1ed87d7266e1a9c04c817902fa06246a7819f0452180c6cd922b07aa4d143244d9b841e41626a7c1a522820ec46a5d059104f0a147dd4099a022407c6f8922b07c20f547378645224e10fc04c91b88faf4a148089041076248ac1ea86490c8a47441aa87370c9612941ad86130d6219dc19547bb8b7e121c11346818c8a4df41aa43db8c060c948b742558c0619cc192917e847712e4888422f84aa0f6c117823b263643a2234c2b703e60c7211dc22f07b608ec81b800f1eed08ee11783db04aa068c0d3827503524a2485583b1071e14040c5816502c617042e185d704221c6c876871f273108be12a931b0d020f6c12a8469034606ac0d687bb02fe05cc0058013001e08ec1178f51076248ac1c7832d07aa159c1ad841b06aa0fac6ad8d5f0fae0bf23ddc3db08d21a0412a81a704ea068c0d4860302ca058c3dd85c30bae084499483b1071e140438d871f104e4e6400990c8904f004c86247bba41606a430186a702ca058c2e18ccd0e6e1d443dd922b07aa47441aa84ef09a11eee85490ad0daa4d0c25286b088d31eec0bf868107b609542348013001e05cc11b8f5f255249f483e47bb8bb205940d484688d03095498d87bb07b60954340817f0346062c4134ca3a56a42a2413d035201e0ec491583d5104e2b6480e48278c06482c8e89039094a4e52340c7bb07b609540d181a7035209d4301816502c6170c2eb82110d0248c40bc817b03a607441148261104e) (ReplayFast.packedGroup 6 0x309460e835f1831277e512876b0eca2a3c30f8a90931f004c4ef47d5850e083a3ddc6c904911ee631f875885ef05443f887ef240e1e2404982f701d51b8e2ad82b3023d129e15e81b48327064c0bd446583f2199212ac9fb01e2263a127c64d0c2d05ce127809902e609540e1822f07be3ed48a1905284ab402c1ef8255045d09f66208c430b7d05ce04c861b1c1a02640bb824f04aa069c13a81a3035219cc13e8d4f0c9a189c39b817302fe05940b185c10bae33320b9c1730d56179a13ec24f1b3909560e18d9c849f093c98d8099049e17640d181a902ca05fc12a8173256e49f497a4255849e02640d3817704fa4bd498e424f849e02640e185d904aa0f7c7c9921f1ff5095604c8177049e4c2412a43e38e6e189212ac1c7038606dc13e838d25ba0f541ef81af1cd244746f6424f870e05dc04c861b049e071c0e181b70bb21be4353827d071a4b741c783d507c60f643108623144a06a40d785010c2605940b4853f02fe09a42328255094e195c88e8df08caf1b542f344a78c261d7c82092f71a124c042f3882109ce1fda12ac25504460c140aa81530b5632cc147875910e911963538c391cde09542f386d51ce109f61d6931904fa06943dd927d208109f61d69319263a473c6a5417784fa05dc1b2c18d260e06dc3dc417784fa174c04c836502ee48ac1ea83df08ca070c96c4465a54240721b2c27d0ba64b640bb83b101320e3c28a922b07be070c9588f9282ef09f42e992d9013209f40bb861b03860d941ef900b24b24d8a1b2ce0d0faa402a13ec177013209f42538365076248ac1ef846525ea195a232d22b07be0f541d8823b036e4b740d7846525463a6a32bcca321890d96253809902ee09f48548d411a7e1934935862925ea0f541ef83e306ca4d7c84b44a7813205dc13e823b094e08ec854900f1d1a070c97a81a3075a0edc0d491231c15129e1d8922b07aa129c97a9035001e3dd2253c3b1036e070c96e8e6d035e44746f74465a6c606dc929427d82ee129c04c823b08ca06bc13e8657071a0e3c1ef851525964a0c88d81b725e9195e1d886e307624b941ef8389250634d469c8d9a84fb09f423280990cae4d9c1ea91d1094a2c7455792f51f552abe1d88fbb197232f492e4657836e05e40be817f04524d8c1c6860f07620e4431285150eba3eec65c936488cb026497281a322e64b741d884650dc60f7c1c492831a6a195c22546e3a57a0e4400885151e29119604c81a325ba0ec498184a523a20d5c1ea835b07221b8c28a8fba84fb026413e84650f5a069c9b3828507be4a0c7da83b125e91196557827d81324b9467681ab035a1eb40d3936704ea09f414283d507b247442528447089614ec280838925da4bd43b1861d1f76334435c8465045a1f1a676c0990346069498181b725ba0a14252817907620d5c0bf935d1f752abe04c81a326064b7425884b525391eb60db819f155d129e04c81770f5a129c67780990386068c9b383df0bae33b493f92f5250533be0e181a3035205940bf817319de0e3c97a927099df070c0d1860f25d64b3a676c1c303464d9c1ea91d1094a49e4225838925e9129e3d690c907be3e3c9728515163a0e3c25383b119da33bc1b290108f5b42b486483d507be423487485d70f5a49fc88b50e9835205940b4921f02fe08447cc820b041a19342f3819f0d56189a3d6c5d723a2129458e84470f5a3e42864d22b258e0e42856c1c3273a068c9748211035205fc0b1508da5ca068c8b992dd07620e2467690111b37112c25383649a570634983817b02ce0984691c2df0491347e89481649a2f161c2064c9f86b60d5a3e6cca1193e0c720bbc5d9013205dc93b85d9034606dc0e192dd260e0eb48f3833f08c60dbc9ad92e3088d05de04c81771a5617640d4816502fe06b40d58d171a4641f468f864d24fa179c3e68613071a0e3c36e86db0a7e0f8c1ec87c69a2f17640d4816502fe06b40d5831f25ca366c326930124fa179c3e6861306b60e341c787610dba1b6c29f834107be0f6423187c7271a345a6cdc31f1e8612d4223846306820d6c96f837120cd34ae0bb80990df206940d181c5037a4b742ec83ad067e0d6c8f38463076a45cc695907d1a3e19348e785e50c2a1b7415087fc9a57111c22484b507121b8c7a14177813217640bb81a9095605a40b28211041608dc11c818b1e611ff639691f12365152625a844682ef02640d192dd075a479c23181c3036e17641938b070a924d6c0c5817702ce1f4e11493108a9345cc97284470962129c25a925119221522371c64d0bca1aa43124657894e1522255c5d9035249f40b492f50422067c106423b87ce071c117d3670345026604c823b0ba649dc0d2409984ea1b8c11d85d30bb602641178d9b04f2195c005908d071a0e3c28085670a0a06740b281a9034645cc30c861703721c7c325841d0cb21c5c2fd87fd0e6e1b4c3e986b30d620fac69584ab25ad195e371822f0476174c04c8657076206740b281a9047a4c92846c3b120b538362e9819d06f24db40b2835503fe4c326cdc6e301323eb2117c23b013208bc1c3824f20d200447a247e982ce17dc35046e38476174c04c86e3034a069c90f81a9036e05a498382111f3608dc10447d7835e0692371c23b0ba6176c04c822f08821be414286e3071a0e3c3eb81a9033e05940bf818d1b35))))) (q (q (q (ReplayFast.packedGroup 6 0xf541c68b1b875a2c1c5174aab805206d2547c28f0e2d139e2d8830f0052047a104c7690eca0824273866f0d961d9c21085010e2e0c3c8c14a57838e2b3a46ed1a318a1139e10485db084e0d6c3b487650b7616c46c08aaf1ade0c7c8d68463067e0eb41e884e70ce21734364844f001a442c62e44e79ade363c1c68347088d09f656f8a5684131774065842706b6176c1048aaf1b5a46b436a86a908c636a456f84471b1d082621085010bba032c3b587670eca1c5c13a82090b8e172c335827d09ce35fc55591690c820eb467e44e78daa1aac1b0c20f1a5d09f66218d6884131d9c21085010eca1c5c13a85dd01961da4389860315561b54355827d1ad21a7410882091a3509f63018aab06c20d7c2ee86dd0b7616a42068767084214043b2871704ea139c1ad85db0b6e16c446e800d034a069c19f81af036e09f488e8a8e958f0d6c19f8c2491bb032c2b4875b0b7616c41d683d1158e2fcc6bc861311ba185c3a0853f05561f1a563c00d071a069c1ef81b7223a3142555c5bb0b5210342ee80cb084215a427384270ed61d9c3ad8bfb1afe35ac6d0913f06c22ec429f86290fee0b4c417874691df062c012444586320c1c0ec876b1aa2342c6cf83b103862b1a210c5dd0196139c213835b0ed61d9c3ad85bb0b6e16c42d48319062a0c3c18384450c2618541d68421067e2fc451781ab035e2aac1d883b518320e441ea85730b4226441aa8d3b22ba025413e809711dd2aae2ed835b075a0cfc3b5876717b2309469e8329177e0d5c252844d155635ca222c42706b6176c2dd85a9088a0eb4308833f145e2c6c5c991671a7a0ef460f835706aa12945558d730ce6077c2e68b8f0c061b542098d7d0052455488551678762068c1c889a3144a35325c9cc25076234ec1c889a307be353258dc7670eca17242e58b1a945f36041d88d56888b0e3c2138d810bba0d6c2dd85b1145e0f348d68463088a35f456f84491ae5111623187690eca19d436a86791afe19bc36484a5172611146b94b938ed60c54187844d0916089c5804a2f884e36042ee835b0bb61dac3b4876717260cfc6128d3d06ae12945558d730ce6077c226869b145e35fa555c7690ece1114854846322ce35f2213caab084e032c37d86f90b6216a418783070a6a0a545ed4ccb8e72367a5f8cbf107622fca566cacd199534e61488b5a97bf1dac3b385a901961da45f185b7171e1aa42688bce95571d9c3b584270df22aac5eec3bb16b52aae3b3876b084e1be45cb8bb917b1109e2138aab0bba193430687210c162f7437e86fb172a1be4187830705221be43b485bb0b6216a459d917f079a2b7c2974bdd8df216ec2d885a9061e0c1c43583cd172a2b7c148852f22e52e5652c8d9e8d631ce43584aab884e177437c835b0ed21d9c2dd85b10b522aac326860f173e0f348d68b950a5e2f742898b1f1b112e5623185bb0b621d9c3b48b9f079a2b7c33f8d9f163f1dac3b2838d071e0f545cb8b310c8d2aae3268619075a0ec419f8d4d14b334e44d1c76b0eca068c58f8390884f177437c835b0bb61da43b385bb0b620c3c1838427184a34f41e6835713462e7c1948bc314b22f745cb829116bd268e37c860b10d61bec5dc8b94884f2fcc2ee84270df20d6c3b487650eb616ec2d885a924a2183439287270e42182c9258d7d155621ac56f91ad07a235cc2978463006201445ef89a30a2e142c086844722ee136c3e252518bba1be41ad87690ece16c42d491ad08c619fc6be8adf0a5e2f745cb833f075a18640d481690422083468e524b8df61c846be8adf1ae64bec8d65209850e069a8fbc5b70b5219cc33784d098f71d9c3b28c7b0e25297e1ad87690ece296c2f085dd14bd45563b487670b6e16c434e869b22aa113c24d51cf8ed61da45ba8a37230b177c5b94b6b82ea1b2a52cc5b10b5211342974a5796d6363a517c6d51af923c651788f1172e2962517c76b0ed21d9c52b8b970df62d6c5af85df145d295e3b38bdb22fe177c52b86fd145145fe3b4876717ba1bf45a951738ed21d945ef8b9716c1456e18c830702f6076259ac5b70b521342599cb970ece1d9459a86fb16654506201800d189944a66c8835f1ac9449e3b5876506320c1c0ec81d7080619021cdc30f060e0e6a88dcd9917ea361467684470ed21d9425291a517cd0e6e147839aa22f1b543584bf58ce62fd2876c3fd21d9444e2258d84a2231dac3b283fb0c8143b66288009194d43a61d6832ca19305e468650ad8b6e16c42268498a15311b4222508d834e28941c84b63972e069a524c7390df216c42d48e6f15aa18745b18a4903be14ba56ac76b0ece2b52737ca250c3e2d0a6f8d1f10f89367658987969b37118c1974d4f8faa3472574d3690bd52b46574876b0ed21d945684d419936003c67c4d3f8c3a2b8a69ccb97034934d636a86b29a2334446d682371a6533b66c2846d1b252ae66768ab89a1334bc1428cde99db1dac3b28ced158533be3628a4493430de42fc47939b1a1ce46c747878ed628943c389a10f2533b630e8abc99a3366439c8d94997b16a41838143010532e60e381c31875019e0338c5c94cb1dac3b28a649947140413a871698871b546b54ae9944a1dac3b4876515c218745744c259aee35641af8d3c955f35bc6ab835f1b3129ae30e8ac694cb277c5328a6a951f0c6418a830f060e) (ReplayFast.packedGroup 6 0x268c00683d718b9268e3b2876b0c82180c32381b703a60f5c533498f87ba108421385bb0b520f542078afd125700a418f85b1061e0d0c04b8055000e030408e48dd88420f7413e84270b7616a44c783ad11ba0f5420780291256025c6b780570352296246ec76b0eca190430188dd1add263e13e84270ed61d944c786410c062c7c6b7498f99fa109a495c76b0eca24aa1eec27d0842109c1ee83d5071a1dac3b283b711ba30bc495c60322ba190a1eec76b0eca191c32081b70c060f7453188dda4fa29621eed299185e0f5e5b1838e84fb09f421385bb0b6216a420688dd07a20f5c51983b718390f5e18c830f036a0f5c1ef8af712550f5e18c830f036a1da43b3875b184e2a0c5fb838d035e21ac1eb83dd1516263c54448dd8b7616a4206827d08422374213498f8e421ca436a86df23fa1d0a46ec76b06320c1c4d183ad11ba30446b2898f188e07741f38a56931f0c641838029012e447402a81d90316292c8d148dd875a0c641838af7131e0f846288029012e447402a81d903162374525c167017e48b24c7c7690ece2d3c3058bb50bbe263c5254b4f8ed61da43b38765175e2ec436a87211b42369433786c9094a474a57bc76b0ece2bda519c76b0ece30446b28b9b170e1c8451292f517ad268e18c8307134635941c683e7188e44740ec928d1725268e18c8307261e0e341f08c51223a06dc0ec928d034509f6213827d146616ec213827d1ad21dac3b385a9075a0edc61489a3081a367c57bc64d07be2ec430889df2361268e6b487670eca186c0068c550052025c02b81a9172a06944d18ca31b5128ce6b4876b0eca0e341ea83df1b3e2c7c32086031b511086213827d0412176c3b587690b7616dc2d883cd070a10842528a331aa20ec45b2886b16ce19343548d9f1b4e33f48d74a338b7616c41e685b70bb60e145198b2d0ece1d948b38501034a09d45cb8717145d108610485bb0b620f342db85db070a09f4213842114660ec469d8af7165b1dac3b38b4e95ef459c1c4834e94671dac3b4876716ca2da45b38b430cf2177c53e8a3315ed10862db85bb0bb60e1418783071aa20ec4684828f165909f610485db0ed61d9c2dd85b70b6209f42108adf079a0e145a18b4f8c1e18445be4b438ed61d9c5b2860d16d110863b48209084e09f45a187650b6e16a48828209084e09f45a187690ece108434d449b8962111a210cb4308c6176c3b587670b7616dc2d48bb7081a1084255864d09362ec45b68611070a0ccc5c344ab9b122fa4223449b8b6e16c41ef8d1b095647b424d44218b6216a418783070a5e0a445a78c6d07be10825dbc76b0eca16c42d4830f060e2f3c1ea8647220e06dc301852f0522069c5db8b97163e45563078bda976f363c5db8446979f2d3c3018c7a969f16a42db84cd0ed61d9c187830705220e34307861107222f3c5ad8b97176d2d0e3b587670eca16dc2d4830f060e171c334866b0cda13341488b430c82190c1ea81b7071a0e440d3860f0c222e5c5db8bce968716c42d4852f0bb616ec2068c6d084219341ef92df16862eda210c5a90b6e1334210427d8ed61d942dd85b70b6216a4187830704fa171c334866b0cda13342978291034606dc321840d172610865f48b4f1b4909f621387690ece1a6c13e832515be17343b387650b7616a40d181a5036e09d4210840d0c122e4c38b8d4d08a24d5a210c76b0eca180c52c8647145e33f213ec7690ece1a6c231842704121dac3b2842114b2068c0d289a3036e09d428086470e2e0f546b7838d069e28bc13e8bb688431da43b3869b08c6109c10485bb0b5210345c98d89034a09d42108d4d1ab30ec419544218ed21d9c34d84630eca0c7c2e68609084211225c9c1a313bf0c6418781b713be06d4942911d197128ce0ad8a328d6f06dc0e186b695d71aa41a74ac79af2360430487390e4217346bf86691af9109e6ac8011193508263b587650b7616a40b684270412180c3218641036e0f54207920f22aa2baa104c16d06320c1c10485bb0b5210345c98ad103ba109c1ad85db0ed61da42d8917f184a356432691ad175e118c563834707a2111c5e691a3089e35ca8bfcad1036e1dac3b487670c9a2f8c97a861103452e4e2dd816d0b521034213835b0bb616c46b291291af2353419f83d1172602646d04b938ed21d9418c83070cde1b2c0068c51223a025c0ec81750045109e0b6842706b636048bf8b92a49715a495d4b938ed61d941c683d517ae191c0db839d034d05b61ad842702da2e4a8bfc3ad067e28ba864cd3302e70e74107416d86b605b43b587650c06190c1ab84a5220e0f540db817317e3455489e8d7282db05b4864835b06aa0f5491593411a9905b6104835b0c9a48d40b691b10bce06dc0bf817903861da43b28315060e2fc468650c986b608246bc92350c9a46c42f381b7038605fc35bc17919f105ce339917304120d6c864816d013235e20b6c64d246a0d5c8d885e7094a06dc0bf86b702f205b467c922b02e54326339917303be43243268da0a2e70c848be50c9864219cc0ef820906b6179c2e6817f0c06368491a91b1036e070c8645169959631428aec1b722ab1d9c3b281a719460e4289fc2390d6d44f63b38765034e310e651844a8843140438b420984121084213835b172614045f9c7670eca443c38b4bf18cde44f25c9cd8106aa)) (q (ReplayFast.packedGroup 6 0xee419c87670b7616dc2d885d90bae353424c83851b3e44a42368b768e77176c2e0876b0ece1d942dd85b70e7a190c57185d90e76184c1c2921716591cf62e091270e77176c2dd85b70bb20e140c58a5a8a870ce42e083b91b1244446b087650ed6450432043b9867224ac1dc8a3307720ce42a1864d0ba636122a1c92b07720ce437c892f0b8216c42d48319062a0c3c1838613075a06bc610802b0a660ea21dcc5d7125624bc51389a30c9a184c2e18a4b0eca1da436484a51712032c39e873b06721d9c3b4876b17c616dc2d885d909322efc0d581ad1a2a150c271875b08da0ee41948bf90f8e09742f44a4b944e24ac4d1864d01961ce419c876b0ece16dc2d885d70bb212648a48bbe944f24ac4d1864d01961ce43908a270bae369a513c64d01961bec51349a38ba6268a4fec03f0ed61d9c69f8ad2934724ac2e187690eca268c33a89570e72365436484a5171234a24d1c5d71b2524be49589fd134624ac19c89fd0196193401f87211496170c3b28769125e1b2425285cf171234ba525cd850b9e362a4fec339125627f42e98d850c9a1854519c7210bae362a4fec92f13fa24ac51386fb0c31289e2e187650ed244ec36449fd9256170c3b28769125e1b2425285c1075a2f5437c876706320c3c18383a900560a540da8a75172e2caa497c92b125e277c39c85d71b4e1c842e98d950c9a18524efc0cb0c1600fa497c92f0e72174c4d1c5d712ad263e10884630d49255e065803f0c9a31c2497c24f1b2a18642e787211b4d24ae19c85c30b821d9c3b2892b0e26255c4978dac92af170c3b287690d92129449583390eca1d9c2e185c10e26363c2ec85d71aae475c6d4492f9b1e1dac3b485b70b6217642eb85d31aae12646d48d9908da193436a8bbc92570ce42e185c10ece1d942d885a9061e0c1c8a585328f7717041cd451b87fa0e86016808486730ce428d8a33161e17045fa851b14660e845888307061e0a543dd812312561d9418c803f0c161834390886b14f60e4c0da80510bae21d466f43a1946617045fa83391256077c1fe83a1124f071c0d3451b8f760ce449585c117ea0c3c18382950a360e4c493892f12ae0a2c63f8011198d255e2e08bf5162224be2e08bf5060e0c3c14a80cb0672186c495831903be0ff40ee83a1038e2b5467d492781961dac3b487670b7616dc5ad8b591672184453b815d0bb2175c2e9816115e619e46d48d930e72289c6d381df0709146e2e08bf5060e0c3c14a80cb05aa1dac3b385b1124e146c053839d023a2d6c5a889810df603cc67349278b822fd4183830f052a032c19c861b12561dac18c81df07fa07741d081c715aa2af44978adc8a37170c23085c117ea0c1c187829508820e1c2db85a909aa1a9c1ce80cb0ed61d9c5ad851b16a11eee2d483070f76255c49381430b822fd43b58767142e0c3c183829519ce1bf44f649278f760ce430d892692af1eec19c861b0196249e2e989268f7717045fa87650b520c3c1838143052a1eec1ce89f28f7717045fa8307061e0a542d4814306721dac3b387bb12ae285c4f686fd1621255e30f8b8516211eee2e08bf5060e0c3c14a85a902860ce430d892b0632077c1fe81dd0742071c4dc828b19f50e8662e8c590e72032c01f864d0e42313c2e78c5486730ce452b892b0672299c1d083fd0806263a1d0c5d30bae17045fa8307061e0a5419c87690ece31745198c55010e1c845af433992ae24ac52583a10b820ce45fa84411466268c89389df02ba17142e187690eca0c54183800702f611543dd49df8b8a16c41878059226604724d1c307061e0a5402e85c10ed61d942dd8643234e277c6d249578b820ce45fa830f060e268c14a839d06320c3c2dd805d014a16c408f800906320c3c0da8c0b035e255a4d1c5c112562fd42db85a906320c3c1838295036a295c4d1840307f630dc6238c5d180a13541458c79035e29ca4d1c30f060e0a546d28da113fa268a52bc7690eca170c36582290b822fd41ce81df1256299c541898e9497170419c892b17ea170c3b487650b6e16a41878307075200040168461052a292c1fd84d50d960e741148af71571292e2d483070286329c66d8c51024a292a19cc5c117ea170c3b4876506721b2c114839d14ae2bde004820f1915295e4958a670672295c4c78ab98ed21d942e186cb045224ac541c403041e30fa19cca570b5224ac1c985c30b6e16c426a846108b2029c19c85d70945299e65384031865036e4f489d701b6242252bc92b0b8244448764a4b9b4a1d9c3b289fd13d627c451ac6fb13e524ae2e08bf5061e0c1c14a85d9125628ce2e08bf5073924ae519892b0b520c1c2e08143220e16ec2d8831903ba00b403f83a7012e0f4a519c5c1220e2fd42208ca71b4a263c4efc42113471da43b385d70ba6367c59f8d90931f00446b2492b957e2ae246ec02b078a0e9a19bc60f161109f630d85bb0b6216a41c3840d04fa0cdc1ef8c670bb232ac51943378c360e1c13e85bb0b52103432685db0ed61da43b38bb1175e19dc33c8ba515fe0cdc0af8a34884f1dac3b385bb0b520c64183841303ba19345d88acf15fa2e1c30889de884336840ef8d8887bb1cac3e343d78ed61d94213842104fa0f7446e898f0c82180c1eb83ad125632543b587650c8e0c6418381d7251a29621ebc7650ed619043018647036e) (q (ReplayFast.packedGroup 6 0x57419a831507762ee45f08247055628841c68b2114c507be0b0825d03160c6418381d9003632f42db85bb04ba05842f785d9070a47440af818b06320c1c0ec815d066a06ac2e285c30b821d9c3b285b1061e047c01781ef000e138c3898295140e1e1c52483391b01057e0b085b704ba17bc2dd85d903160c6418381d9003a006c1c2815f02ba175c19a81ab0b8617043b387650b6216a418a830f2246015c02d8413000204748e880cd093242b40ef8713049a0a545d0839d1596288a19cc76b0ece298c49142ab8ee2360212ec16102ba06ac12e8d7902c205fc2dd85b10b5217642eb85d318ce057c69e8d7d1aee193435b83bd183e17a461283552246104a12ec5d304b909f630e838c84bb175c0b081ab0b7616c42ec8c6702be09f46c88d931a8a0ec4155886b0d6e09741dc427d82c2057c2dd81ab0b62319c0ae85d9088a09f46a683b10d6e0aa42ee833885531da43b38b9f0c1a2a2213ec44502c2057c2dd81ab0b62319c0ae85d90b8a1dac3b487670b6e16a418c8315061e0c1c326827d06aa104c35b83b1076e0aa460c8b0517c600a433d800700b22efc06084a28d6f1dac3b4876717362e6433c8af8888b16ec0d585b118ce17640b08d9f0c9a062c2224335835616ec2d8833507990ee61dc8cd08a871d943b385c10b861c5413a87130a024232271c1ab0b6216a422a853086bb467c3f741e988da0cba0b0c1ab0ba6175c2ec816103d235dc326835d072735dc6be8d3d0ed61da43b385bb0b6e16c45f18a5b0daa0e146bf81df1ae612642368bbe86bb06ac2ec8d3d0b7616c463385d71afa174c6bb864d06ba170c2e087670eca18443908d810e2a09d435b81a086bb1dac3b4835d173228fc33b85e3065507a62dd81ab0b62319c2e985d70bb205842e185c10ed61da43b3876503d2364c6a283b110d60aac12e8d950e72366438983b917362e641c986a9215a2e421dcc7650ece170c2e087130a0218741c542ab8356174c906838c84bb170c3b287690d9212942ec85d31a8a175c0ef8d8519da111a0f4c5d70bb206ac3b587690ece16c42d4864d03d20ec46a8827d05522f8c36a8b8f03be09746a18d570a5e144c5ec42a9876217642eb8d510356170c2e087670eca18443908a2f0e2614048b3425d8eca1d9c2e085c30e2614043b486c903be12942258d4283d3193406585bb035616c463385d30bae17642e1876b0ed21d943ad85b706ba2e6451f825d0bc62d941c282a917f20ee45c684e30a8a07a46d386e50d92204c87b8b870ae60f643fb41e984ba1ce43a0824f055607a43fe43b99aa2118c19542a98ed61da45cc85b70b621b541c986770932077c1958d5282c306ac2e185c10ed21d9c3b285bb0b6235e41548d9102c2368436485d90bae319c6a68d9f07620d743908da50e261c548568275072618340d243938ed61da45cc867717190d763b587690ece2e6c52185df173d05862ec82a91b2206ac6bc876b0ed21d9c2dd85b11a9a0f341d885d71b3e1b545cf8a41173218342f08a890656058433e8afa86732d0c53e42a98ba235343b587690c020d6c0d591a11af106ae0d5854307720ce42e185c10ece1d942db85b10bb2175c2e9815d09320aa41ae87130f7614041c98d4d22ae367a1c9c5bb0b6e16a48888385099a0e4c5c18a388727446c6a242a98b820ee42a181ab0bb2175c2e9815d0b6216dc19c84990b861dac3b285bb0b520aa4888864108060e1439e84cd170628e464e8d6286bb16ec2db8da51aae36a46cc911108da0e1455791ce85531dac3b487671a9a367c6c8846d0e422efc5e185df14a106ae2ec85c1035644441dc85430552175c6a691d71b3d0aa61dc85c1035644442a183390b861da43b285b70b620c6418384a50d9236848e883fd18a207742ec85d70ba6353424c8d9f1b2211b436a928515962b5a0d5c3390b861cf45c185430356170c2e0876b0eca0ee46b28643036e1d9c0d382750e2a17642eb8d6f1a7635a45cb90a88357150c1dc85c30b821dac3b487650552190c0d586c9073612946968b891b4906ae1dc85c10ed61d941548643067206ac2a185b70b5213345f4835d152e182c54283930ba2173c6a691511b3d0e4e3b48a990ed62a5c6c88c610bba29fa1aec76b0b7616dc30685d90ba60e146a6912916f10aa60d585430672170c3b585bb0b6e16c439e923f055212c430685d90bae174c1c2849922922f9c90c8b72855348fc2d485b70672170c39e84cd0356150c3b585bb0b6206bc306861117220aa461583c50bae174c1c28d53093245246ca835f16e10aa60d5923f0c1a1dac2d485b70672170c2e091270e7a13343088b9101961d9c3b287f302ea0aa4320840307261c4c5e3800d0df63172154c3b90b7616dc55683c50ba60e145bd41ab87720ce42e0876b0eca06ac1ae82a90c850d763b3830f060e0d741cd8d2d052236941438a7886bb1d9c2db85a9099a2fa454d42a9a47e06ae1dc83390b821dac3b487670eca16ec2db85b10e7617642eb85d31a8a0e1424c8d9119da2ddc32181ab17862efc1ae91270cb2062c0b5880714a229bc154473d8ed21d942db85a922091cee2e0876b0eca176c39d873d0c82190c1ea85c1224e176c2a183390b7616dc2d885d90bae12641c2892b0316297a495c03f0b861da43b3876517022ddc57585df22922dac51d473d8a86) (ReplayFast.packedGroup 6 0x31223dfca2514d21e5a3ddc1ef0772108604c84208f2f1dac5128a6a8f2b1d9c09288e10c1a28123c3c319060e07742dd85a9082607bc61b8cdb07ce071c5f28a648efb03042d8830f023a1d9c3b285a9060e04c405387718a622a3a060c20903de057c2d885a9061e339c08e811f0a6a1dc402280510262029c54680c11b1e36a41a18515145e355c2368b8a8ee316c4187811f023a0824673922f0ece1dc43be8787026200a40238c5d024a26cc30789fa8f0f057c05f81688efb1dc42d885a90a6a0c3c08f811d0412339c91781ef0c1618343be8131014e2a340608d8f1b52145433b8a928efb00a40238c5d024a26b23b8c5b10b5214d4187811f023a0824673922f0ed61d9c3b88029008e31740928a1713f218444d84771841207bc3b587670ee22f640988515014e363a3b8c20903de1dac09880a7017e2a346c78da90a2a19e4580474184120ee40af8b1a8dc326b4069891c847b018c1c64133812e0082084c5bb0b6204241e84131a3520ee2087c09700a904268d183cc818716a418381090286030a084c5bb0b62150c1e683d10062032c01f860d04120ee4190815f0eca16dc18a80ef06e202ac8d6877d018e032408482ad0a9a043c3cc88210e5a19e49018a6c8213480c4af40c38b7616c42a183d10062032c01f860d04121d943ad823d0212030c48c8901123e052c156854d021a013c3cb879922ee220c903882103e210ac406872d026204cc17e86e10f89030e00480c289bb257c027889e8187042411e85bb0b62150c1e88031019600fc3068765018626d44a8804f055a153445b8135821a20349038796818713ac12f814f0b7616c42a183d10062032c01f875b01aa035c26e80c3009e1d040f8842b101a1dfc903919f026a1ae437241358e561ca43bb81350fe11d06275825f0b7616c42a183d1006200fc1dc876511ce227c67782ad0a9a043452287950d4e077c8cf86e50e8219dc22340c38b7616c42a183d10062032c01f860d04120ee419087650b6e257c54e82ad0a9a04343cb8799240e2084406872d118e19d433b867900862a545368007089e030c24e41098b7616c42a183cd064e0f4401880cb007e18341dc815f0ed21d9c3b2804700a201344da891f118e035406b810909ba2a745408cef06a20ccc34d8a9100fe2a54031867718a908f62dd85b10a860f4401880cb007e18341dc83210eca1d6c187823d023a011c8b2804d136a247c463800702960494093825f03e2203405f88cb14da0a9c17e423d8b7616c42a183cd019608241dc815f0ee22b7c3c3823d0daa19346d48d9f0ce645ca11ec787077207bc2dd85b10a860f3405980cb007e18344ef82091b321c44680823d03491e1e1dc81df088216ec2d88543079a02cc065820902be36b46ca86730c9a45cc2104771807e08242d885a90a621eec3b886770f0e07bc2dd85b10a860f341dc876522c214541998bba8f7707bc4ef83b90b6e16a435384d119fd1dc62d885a90a6200fc10481ef0eca1dc428a87879b1a1d043378d8e8ee3267c496825f09d61efa3a0c3b90b7616c42a183cd0166032c104815f1b1e36148b9873d8c9a362239dc51307151ade0af876b0ed226822a1c9df10d509763b5876704ba2a1c550860b153d09760d4876b0ece440c12e42098ed21dac0af82090bf20de41dc452f960e2e3a271cc750ece0c541878d2907ae364c1138721042e2c0a1c5c54307150f5e0af87690ece2a9a104c3d709c6057c10486f9077214bc1dd8371166514be2dd85b1079a0f5c2718b9702be082437c8767034a14bc0bf85e907760cda297c3d709c6140437c83bb11e1138e37c85b10b5214d40f7838f09c614bc0f745ef8722150e1ea913b23a114be222916704ea4552271c3b902be4b841c781ee888b0694308870487af2f2c1ea83d724ce0ee21ebc3d703de44946a243d783de146466b43b9a202057c1eb8a6123ea07bc0af876b0ed217e41ad8381234233c21c9c76b0ece2b4c1c6860b159d0ce665c916883df057c6a081ef07ae47d46bb41ef82be16ec2d885a9067207bc69e8371160e0d548d683d10826025c8d1877d004107be0f783931af907be19383391af207bc6bb864d0196057c10483210ed21d9c19784630d360ee43358ac687731d9c3b4876b0b7616c41e68b9b02be118c34d866d0cd22f7a1c9c327067235e40f78d770c9a057c1048675065e4c042f2867702fe0e4a19cc76b0eca0ce432186031b0235040be82291a9d0ce60af81b7077245cc19c43b983de06dc3b587650b8e19041ea83b91afe11143398d7317e212d464d44459aee1da43b3830f060e36042228d730cda35f468e82910daa1c841438b5e888b36046bb8d410b6216a4220852f034e09d40c588f0877306dc19a83399a3a48246c0433582be19bc8b941efa3ea35020d5cb5501e226720afc1ab03de057c3b285c10ed61d9c2e183350e2a360432181b72412347219ac7650b8209d43b5815f05572cc432141ef8bb207bc0d585c10eca1dac0af864107aa170c63d8a2f05561d9c4ef8a47066a2f643078a58866b06ac28c8acc855706ac5dc425d8ed61d9c49841ef8eca17043b5926102bd058618c8315061e0c1c1db83b11831057e0b0818b0356057c3888cf90a86341a0afc5c30eca1da412e85b70b7605842f785d9070a07bc1a886c903560f540af818b060e)))) (q (q (ReplayFast.packedGroup 6 0xa1c69888190e7234a44ef92f90bf107be05984cc83bf030c5e8820d1a6105ce0618da723c62f420b6c7690eca1b2c114816d23c60d820b6c7690eca1b2c1838315048a1da40af87670d36118c3b286cb094a0c3c18382910186011c19185cd02da077c0b9839f0732150c73791f52226193456a817502ca06a40d080c3050e111c692417397b619348f691f509c636120b6c15f0b7616dc2d484cf225a2b7c34f91c7070a23ba090c0470c0a4442084c5e90d02185a061cb1101861adc6cc40c38186011c08486051b4a193406585c702be1da43b38d33024236b436a86ab1b524c4434e40c3808e04243028da50c9a030a090cd330212171c3b487650d9608a40b94109808e057c8888da50c9a04240ef8d8f07ae05b410881210bce05fc0b3416d9a6605861ce820c82630ff41d541219b521dac3b385b70b6219e433d86150c262efc93e8498821334cc02391111b4a19340658dad0212048435486ab02c204c46c74161808e0c8c0af91ea82631da43b38447131e082a090c047222236943268319060e17941ad835521920ff41148d1103ba05f2084cdad061e0c1c148804722223694326876b0ed236a436a839d16b1030e2f2835b06aa48d41fe91b1038e3172043c3ab23a201c6280913a808f08240238cb100e2011c0f78131010e329c061812102120aa461940c3808e021c65383b903de0c6418383b70762302c64780290166030c61981dd19420f9c32688e08243011c0388131010e329c0f785bb0b520c641838121005230cc20981dd07ce071c56241218b520c1c0a185b1061e047c0b04071808e07bc1dc8315060e1c441c98c8723a205b41ea8cad049205f40db822f0131011e3b48767008e01c4210845117a604841c981308243011c22887690ece48bc50d83b9084201c45e98319061e04843b58be30c1e2aa40da815f23ee45cc183802900820cd40ee88f318a201845734451884201c40f7812107620eb402383b90642057c3b5876906320c3c3058611179a2a948fb81b522e617345838d4d066a0e4c88544278aee0b548e544218e8204821d7c2d50e9101c609089df00e21abc35380470ed21d9c18a8307075e182c1248b26875f04844ef80710d5e1a9c023876b0ed20c541838249164501c62528121075a08241dc815f00e212a41d781df0a5d0ebe6c7816d1b1901c610484a508420ee48e8812113be15bc0f783b5076e0ebc02387690ece1d6c2dd85a90fee1fc441792070e861d1c30d82ef05aa0b4c209805d012201c43058ae700e623ca038c76b0ed2285403888ec88432ff40b68bfa8777362425a8da082db1da43b291a4824304840f7816d07190e4e3b387650b6216a418783070ee211545f943358c36011c2dd85a906320c1c20981dd15a10aa61f38afc82db16ec2d883cd254e0ee2090c3b902be2c1c023876b0ed22e64090854303de05b413e81ef0772353404c83351aa505b6023876b0ed22e640908543077207bc0af8255248a17e45b3816d010e364212ac61d2455048602385bb0b6204841e682550ed61da45cc82a90412355c3b38b9f0a860ee45fe8319061e06d401883bb16760a84164839306f236621c9c7690b7616c41e6876b1732150c10481ef0eb6193432a8653072620b44189207226e025446c801b0032290412d892887271d242b9922a84ab08241dc815f0ed61da42fc8b6702da3662090c3b903de496c1b883b8818716ec2d491a3010e104a033c4770661011e06183b903de057c3b487670b7616a418a8307008e019c0908421026209540ef80a70ce609240438bf30e22114422a869b23a20f542098393084e05f21c9c315061e089c1838249063234345108ceb1a1631943548392882f06dc20b425581860954210442780e62bf402a44218412339c21082091b1e07bc1dc84e7094a109a273cb1d03dd109e8c091d0884308241dc81df1b5a1aac10490c88727085c576425d931627dc0788b368243011c917825d00ce04c40908255861e16c43b387650b520c1c3b841218ce62fcc18c830f036a057c3b48767062a029c228869b0241019e023922f00ce09740b0c319061e06d42dd85b107a21d9c3b2910f0e2e14041c981610ed61d9c2108b290ed61d9c12a860d13f203c44c6442194e2256407889ac872707bc3b6838e82c316ec2d883d1077207bc0af8b0702c109761048c2f03de298c2d885a90a6a339c2dd83d106320c3c18381b5052a09740d780c101ee29c2033c047041200a40338087197d030649a89af01ea26aa043c3b902be1d9c3b285b10b520c3c18391730ce61dc2033c02903de0ee403380c1010e1082060c0670b521d9c3b285b1061e0c1c220877080cf16ec2d484130412019c0f74087877216ec01485a908264744183815f0ed21d9c3b2830f0e22021c335869b151e16c42d4844d0a61021e0148319060e07742dd85a9082648bc06181ef010e0124060842711c2187c1c9442783de109c61d91f5189d03060f7876b144a0f9c30e8797186e26fc4b3838901e24232043c319060e07742dd85a908260ee40f785b114ca03043df83e7079a313405981df010d030618c830703ba16ec2d4841303de2f948b586110719011e91780c30772057c2dd85b10b520c64187830701821df42738bf3231e011c0228531088219cc8b9841303ba1e1c8e8844d06861eec53287bf0f2a) (q (ReplayFast.packedGroup 6 0x1dac3b4912715c2030c5594215808e00fc303839b02c236848d882150e22343210ac3d50242011c01f8607073605846d080871ad60fa462c802d075605ec280817f08960d1c98041df836e077c0be821483bf06dc0be86d5036e0584023803f0672077c1fe8ad10e22341a0efc121008e00fc3038bf5073605842db85a9099a485425887f316de030e3268cb68167011c01f860717ea0e6c0b0815f0ed61da406181df21f617e41ad82331a0e28940598cf514a60d3a059c1610242011c01f8607067208541198d07144a00b405983fd24260eac58c8501215108ce388803e842b0584023803f0c0e0e6c5d641df8186011c01f86070736057c3b5876903be44646ca40c38242011c01f860717ea0e6c3b387650b6e16a48fa8d29010e13345f38c430185021e0b08121008e00fc3038319060e05f40ee802d07fa021a0efc047007e181c5fa839b02421d9c2db85a9224e200425284cd03be34a46808773088e4e7433e8ab483bf04840af876b0ed217ec059817f23ae34549748cf082c300fc8af80470806077c0b08c3e83bf011c01f8607222205840068d1a82c3011c01f87650c0e1dac32181b702420e6c0d39111050a44f467184b1198d048601f80470c0e2fd43b587651a4a048432181b7034e0a146674121808e00fc3038bf5024235842d485b707361334028866b1b1636341c98d850daa1dac3b48315060e362439e85e70bca2f340bf835b068e287c8d89225048d0486023803f0c0e2fd4028866b1b160e6c6c683931b0a1b540908d890e7a17941ad8355246a0ff48d881c71899030e3b48767041a111c33d8a3c80a3011c01f8607228900fe1ce81610b8e1dac3b282ab02c2030c3b487650eb60c641878307042a0aa4065803f066a19a4148805117ee368469685430c1a1c9c392828722622d8453d8d07036a013c8fa88d51b2207c4215820f03be1b6c36e82330a161f1a028c2a90196193419b805123d2030c8fa81c3050e33aa028c0c3042a0aa401f80cb066e1c94393860d0a860c3c18382910eca0c6453d8707036a013c0288517038e00c446a8135130d0cde154803f019618340d1433581860aa401f833701960cd430689570346070c8fa8d0a866b0aa401f872101850aa610a8161055219a406183350e4234bc37d86fd0ed21d9422584a5174d0d861d683d5074d0cd61ce8335061e0c1c0b082a905220854220804702be1dac3b4876706322d6c30f861d0c9a2b045a281d903ba0ff41b086c502ea2d342fd84ae86c31da43b285b70b5231aa19ac30f060e058415482910cd2085406187690ece367c6968721050e2d7c3b48765041e08a4367820d094a19ec22342a9855236841b086ab072a030c107833486c30e543b48767061e0c1c148836116bd0e5606182a91b4208545cb86fd229e085422087690ece2cd45e983bb194d0d86154821501861bec0ef42a98b62085422085a901860aa437d830f060e0a4419a828706c214cc5ed41a1850e06821b0c60d0c3e0682154c0c3066a0a1c187830705221dac3b3831916b6187c15481d9158108560b080c306c208543368671072a332c6d3439586c2058410a867101860cd4143830f060e0a443b587690ece1c845af8b5b072a0ee46d086d51b210ee63268cd0866b0cd46964395861e0c1c0b08215052219c41b0876b0ece0c6418a8b5b23ea07641238ac1161a187c65b421586c2030c0b0876b0ece0c6418783071b1208543348d8b05223494390828716b6187c39e8ac11b0a47d40ec436186c20e4e0af876b0ed244621b0c16101860d846c88d850cda255a1b0c0cb02c2030c39e866d007e032c32683378e42367a19ac7391a6108563c98d88842706ac50841df9b422e8c696417381e626120b6cac115861bec55d4161808e0c8c0af85cd02da011c30280c302e61c846cf8d2d0ed2057c3b3869d042205820b9c16d008e18140618d2d050e0c3c183829102e61c143b380c3050e29e43b48b5f0ed62d6c01f80470c0a2fdc0af875b0a0215a40ef8b3d0a7a108c19a88f10caa056c34e8af50342367c109821505a61b7c3e343358ece1dac5ad803f008e18145fb815f0ed236442fd91f502b628b4683869d15ea2b040dc8d9f04260854169917483bf0eb430c4173808e057c3b58767035205cc3028d2d050e2ab40ef8b5b066e0e549438767008e18145168ac1223a0ce20efc0470ed6183430880cb16721bec1cc8bda82e7011c191815f0b9905b6023832302be1734061816d172e011c187830702e61bec06585430c1a0e541488abf034105ce061816d172e186c0238319060e077c19a81d902e60e5456481a903410cd60ef80c302da2e5c3b58767066a0aa45ee4335818605b45cb815f0ed61da43b38765061e0c1c365822905222b045ad81750c9a17ec1078d28855300fc32691f519a1077e061803f02da2e5c3b58767061e0c1c30f8d3882e745ac4fe416d818605b41ce8baa82db0c3c18382910186057c3b487670eca05b436481730d3a08440ef8d3104130a1c10641df8eca1da4364861b008e0c8c0af8319062a0c1c40c87390a86077c12381d9162e07be1ca85cc83bf011c191815f0eca17341cc8b57050e47d4694416d82be1da43b3816d02e61a6c34e84630422030c10481ef050e077a0f7c5b70b5234c468a881915be07bc69442098186057c3b5876903be) (ReplayFast.packedGroup 6 0xbdc0788a0f142222bc4cb8a0c91ff05640a4815502ae25fc4ce899b113223fc4cc827b0506265e3af825f09d607c489b8961902a1c9639086e482db1be42d58305011e1d5435387570b660c34399815302aa176c0b6828904f60a0c3928961133603c4507496185ee1a9c0ac814902aa1d8412f84eb0dce202440888150f6a2c4c89b89a3042627dc07885750ae204a444c8993132e08fc0f2863f0d8e25824fbc61b02b2054c45787fd03ca283431a89bc9347186c0ac81530f3e03c445787fd083e283431989fe8f3f186c0ac815511321ff420f89990c66264a392c5b3061a1be4399815302aa1364392899c89b303c42a68a1085ef054c0aa8157122203c447f42138ec2097c275835d0dcd05b630d815902a605240aa815713d623445aa897f124a2d4c3af854d04be13ac373881110262c4c3fe8b510c662d042ba841f0fed023e2d9830d0df21ccc0ac8153029205542de831702ae21d43ae8213134627ac4688b5512fe24942bb854d0f3e13640f581f103da079453a8b51145205b496991b90be617d431b8b53165e2d04275842900c61fc417b920701fe023a26cc15512fe16cc18686f90e662d542a682ad02a627ac2bb82d502ae24940ac88d10eba05242de831709b244dc41888150e961a9c4fb8b512372176c4fd8b530be22cbc21484e90f8d27ee2d9830d0df21ccc5aa8157124a13ac39086e893ef052489b880702ae24940ac88d10b720c4c21587fd0f8e176c27586f516a513660a989eb0aee0b540ab892502b223443ae85b90626052412d825304be095c5148b0b16a62bc44ef8b51085627dc37a89670d4e1b045a4874b169613648fe49f78bb617dc32c8b2f100a13a43fb49df8b7a0c5c2f991b88f3f16cc18686f90e66054c0aa88750426268c4bf8b55055a27ac2bb82d502b223443ae85bd062e186c3328b510c3e07c4215879f02d926be3f8920701251e7e0ab892502b223440a989eb02920c5c18281d903ba017409d8b0b02ea28a412d87778126481c3bb413b81aa094c3cf813a8427054c0aa87010dfa084a4d1c15302aa1bec0b9c17313e1268666483b7181d02f605e80ee933f0004303852d084611642ab87b90165263e59291d087af15541eb498d829a05440a58885003224fa4c5c0130022320201dc14d02a200ea314c1c70c51261e3aa93130eb1259e13686930ded257e24784930165255e1ab842f23a124c61d4842d075524be2a883d0925b118c067492b878a0e92494c6072699248e1b691ac88d710b433982990ce64c5c235845e923f13248e849198c0a0eaa1a0c31f068103b6076801e92030dbc2e885fc91e716f42d983cd11e305640aa805491db1d3432048e782b2055c01048e182b2054c03f48d982b2054c463c3fd00fd220e3c487c090d70ab439648198b9e1bac2ff4073886601ca400c311061209840da81628ffb07c4215865889af097c27580e9244e024a269c4d70b4a134a3f9c06105a204ea3e4c31f064615741e647bf84be1b920a2c58b02891eee28b84488f7313d427683568f2f06c40d980868f2b00a40e7807d05c205f23c9c02d07fa0e9a36ec32106a21b7419f85570681191e8e886450c8e180c19b47878cce4e248dc47858c0a100c1d3477d8966111a3b9c167250e05ec16f8261007d1dc62ec81668edb1d9400f878311dd1dae2a987328ed34a7c3b3c26125251d96132817a8eb7175c52e407383ee01cc05247418b460f4a27bc4fb09ee0d0239ec7170e3a19ac39a47278c821c4632486df83f246e236ec0cb0b020d0427680b28db717648f383a9067e13d42bd854f085e02ca367c35523a214be2bc852e8d8b0ecc19646b784ca0912357c7210d091aae6f8872c8d53144c224469f83320592344c19902cd198639087028caf062c2df463183a605f2309c557016516fe0b282b702cd16ee15781688b6f1b2c36884f10ded16c62c387568b53161c3dc459986be0cba2a1c52d262d14be27781208a530f0c1b680b28a170b842c2814489ff0b842c4814489cf16242c5864889c707ec1588086899b11dc19744af82b2055c0c5801e895710ec33044a98b0a050224cc5c106e22c1c8d6835706aa0f2c216846b89da11a62c080b288a31d3436444238a5a0ea2210c029012e448c02a83d7857a04721ddc02d0c0e0ea21dcc6c126910e7627886f48737164c2cd859d0dfa0b243fe439584e21f2212cc2590cf21b9219bc583066d0e4e041834f8b0a0ce61708142866f0b8c3638754866b0afc399431d89fe03ba18cc6310cc90c568dc8665061f1ccc301830796fe1cd2155c4ff0ded0aa634482bb0b9a180c39942998aa2155c22f4297848205ea119cf4108da3cea01fc03f08d1085601f929683bf00fc66a4161807e4d4a0afc03f0a51048601f8784819700fc2cc40c3807e4712059c03f0b7d021e01f831c80a30a5c17f8298808f12c41a7403f807e0144335808702be1dac3b480472232364a023c03f0ece1d941878307151e0484023803f0c0e0e6c028866b02c2021c6cf864d019634bc6d38501089634245d44087810e011c01f860707362912043c1610ed61da405981df042a1b54043864d0cae2b840bf915a810f077c10a86d501860484023803f0c0e2fd41cd81610df216dc2d48bf7010e13342558a5508ce11ac3f991170896194c92540c382c2011c01f86070736))) (q (ReplayFast.packedGroup 6 0x1d1c41787f709b218d634887348b53054c0aa80f110a20c6443a8159115e10ac14f85b9062605243c086f52692136450887170bb619d46d5872d103e208458987f70e7e1ff218cc5b90b560c4c18286bf0dea261c9a4427f84fe0c622b9c313060a091a2a2c5bd062e18d4332431981b603c412e815902a622bc047814902aa0c342de85b3062e15140f281f1137a283418c86650a22186c31b863513ea27fc43a873d085215cc399874909b247f22a2c0db01e209740ac8153115e0a7c17b808f0b72052489b87c105fa208c3c488cb0a0e27d42d489cf0a8a283c1ca86750d221364391c72d1421151606d80f102a616a44e782f702b222bc0a4825d053e1f043c482fd1196141c4fa8511141a44dc411830d0b66151439a86990ae228222d4c14901b603c412e829f0f821e2499682f68ae302bc075454581b60a7c078808f02a6055426c8a110e5a19e430689cf02b60302288c5bd062e17d48dc4507885212ee075827b81fe025212ec1530ec61d8450689df141d036e17b815902a605240aa830d0b66055c4a48899058e036c4ce873504ba1a44347896d01a2265414d8257016213945f6829d12aa277c4cc81f104f50a760f6827b910603aa12ec5b3061a055406d899d0e661cd4335815312920b1c42282f70b7a0c5c4cd825f09d609748dc899904f61c2c14e829b12da1a5c2e6429d82aa056444c842b03e213ac12f87610cea052489b87bd05fa20543ce87ab11961efc14e815502b222640a98949025a024a14ec5ab060a1a9c3ac861b02aa056444c81f102a6252414e8965034616a40d7899300c6203214ec7f300c2003c0e5427b82aa056444c83170b7a036c4ce82f71336097c275825d237226640f887610b660c3439a867502a62524163808f029221d42bb8279226e20c440a87490c9a1ba212ec15513361d842d9830d0e661cd433a815312920b1c0ac8899108a05242de83170bb64c4c2e786e90cca20544cc81f1226e0a7414d895b12da08fe0ad85fa83d716ac182870b1766261a06dc15302aa2524163815911320bdc2de871f0542036c4cd825f09d608fc38b825d0bb609ec0f581e503e2256c4b289990c6a4b4a13dc71f0e2e13ac12f875f02aa056444c8153129216ac0a48305226e1ef440a87d9100e1eac37386a70eb2186c3cf9175133218cc31a899312ca15d403183eb0026072a12ec71f04be13ac11f87170ebe05540ac88990b5605242de8317060a46e44cc81f1085644dc17e88151196486c12e86e722ea1a9c30d875884bb1c7c38b8155062e16f48dc89990bba2624411881502b2226421584eb04be1d7c0a98949011e0524305825d04f61cb42d086770cf204b4094880d2272039a13dc4eb0b7216ac0aa85bd0b660c1439485450f7e265435383330eb20f341e9838500560fec48c423f8ebe05540ac889902a6252404785ab029216f418b8305047e1d5443a857704f6176c8dc899903e219348c6427b82a605544a485770ebe056444c814904f626640f8842b226e1f1c40a87290dd109ee0a98155129215dc3af8159113205242de83170cca186c3a4882b105e20c48cf91370dd2079439489650fee18dc20f8992847f1d7c0aa81591132023c0a981490b7a1a9c11f85db0dce202440a9193226e07ac0f281f112b625944cc92d30c6a186c3a28874847f1a9c047875f02aa056444c81490b7a0c5c8dc8d97133207c42ef860d226e25544ad881504b2056c4b640db85421d7c38f815302aa2524163815911320bdc04785b9062605242de831701b61c5c43a816d23721bd437b8d9713321a9c33a864d03e21d14414883123e244dc39682570a8a25b4349899482db05640ab88e70bee007a06fc9df0be2009a06dc71f0b7216ac189830501b61d643aa86f30c0619ac38d40db85421d7c0a9815512920b1c0ac889905ee023c0a485bd062e1a9c35f897101aa094c657874d0cca26640f882850f7a1ed411f408f8b560c1437c808f0eaa05b435f86bd01b60a2c0a981570b660c3437c873302b205240aa85bd062e27ac4688b5512fe24945a58b0b0ebe153415680df09be15c412982cd0e4232a437591b916a207c421587c681b71be42d583050eaa1a9c3ab85b3061a1ccc0a9814902ae141c28b851104f60bcc0b9875f0e4603cc39280db13d2137c3f787e109751c8e0a98155127a25bc4be80d504a6137c25d87e30f1e03a213dc15302aa1c8a0b6c08f0b660c3437c873302a605540b6827b0e4703dc07a86ff129d09ee37c85ab060a1d54353875702b2055447f827b0e461c94079888d0856107c4c0863312f11c8e17984eb04be16cc18686f90e6605cc3af85110a0e05640a481550b7a0c5c10987f70bb6204c8dc86e50e461f1c47d80f3111a07c44c048fb82b2054c45381f113d909ee2d9830d0df21ccc0b982f30b560c143ab87550d4e23ec13d48ff82a605544f780f3130505ce0a9815502e523ee0ac81550e4a03cc168888d12c610ac31a89808e4b05640a988a70856107c4f6863313c90bce0a9815502ae23ec079890884f70bb417985110a0e052427587f710261c920b6c6f90b560c1404787550d4e16cc186873302b2054c0a485bd062e055c0b691b911fe09ec4f588d116aa24945a98b510ebe0ab412f84eb03e225844c8878f226e04ac0938283901a03fc073427b82b2054c0a4827b0506) (q (ReplayFast.packedGroup 6 0x10ac07387330e6a1cf433a860701e223fc347869112f625ac068853b09ca02c43e28c6f2332145423c40f18b660c34073873300c61cf430385c10e6a19d40ac815501b603cc44680df130210ac0a988750eba15ac17985bd04be13ac094812b0bba25d4078815501b603cc06f89810ad6054c03188750eba0564446842b05e613ac04781490fee20bc5878104825705246ba86e90a0a0d72094c6d302b205544468981085605242de85b30bb617e437488130fee03c629e853b12ee44544bd40e781e205640aa80db01e6223406f8981085607c40a9806310ea1d74073856b05e6023c0a481730e2e14fc6d1864d1b2e05b447f825f09d61f1c3fb872b10261ba2078c15902aa036c079888d01be260421581f102a6018c43a875d01ce15ac179808f0b720c4c0a4830d0b66186c3a4882d105e2c4c32c85db024e1ccc0b9853f0fee13ac47f80f10ded049e18685b30c061cf2078c675105247c4417814902aa14fc39687f7054e13944b5869312f5037e0a9815500c621d43ae80e702b2036c07988430ad60bcc04785bd062e055c33291b90c36176c080874902e620ac41788310a7e467c07880df11fd03c60ac8155111a052412f84eb0dd21fdc395841f226e25e40f2863712c5018e073815902aa036c079888d108615ac04785b90626054c0a485bd062e018c4c0866523721514319862d0202258c4bc8083024e05cc0f28061083e316c3af874d2626315c3798c5311fe1b5c36c83dc80c7055406d80f310860bcc04785b90b560c4c182806301e204a447f831912de0354657874d04fd04a60ac815501e622344b1842b0ec615ac179814909d604a43e1879d01a61fca094c155061a16cc29f898502561cca078c0db01e6055407385ab060a03c2031c0e701b603cc2d58155060a018c078c7590eae1a9c07888ff025214fc4c2812b8e16049a094c0db05e613ac12f815902aa03cc446842b03e21d8c073856b02920c342d982130f8e1fdc2ef881312a61b9433a873502e64754153815b12d503c62d583050eb205640aa80f3111a10ac0f88763108615ac179831302920c342d9831706320a744b7897d01aa094c26f8ca50c9a1f34375873519523f840b9406382b20554079888d08561d8c421856b05e6052431d863f12f2018c09380f111fe0c6414e896f12fa035426f859481e313ac078412782aa210c18685b30a7e14ec4c2897b020f1a1c39a40f182b20554446842b03e21d8c0a489ae81cf05640aa80db01e6223442182f302a60bbc16a812b024e0b44166887512c625bc2a28319130223fc21584d681b7054c0aa80db13d6039c5a880f105aa0b4443a8545157503c60aa80db12fe054c4f588650b7a0c5c0738b510cca46e408081ab055a153430d8157124a03c45a984eb04be09740ac88d1011e052408388750aee1d2441788310fee44dc20f81e5168218dc55d41078b7a0c5c332815911a2054c4f581490a8a18cc55d8b4103ca15d420f87c6820b15dc1d7410390161ba2080c30d0b660c3a073c15701b624940788b5309d6097c12e815512fe0564468815313d605240f8842b0206039c08081052451040e0ab892502b223440a989eb0256049c26b40e7825210ac0f887c705fa040c08388cb2436203409280e6825307c4097812d02520bf4465921b050503c612e80db10ca055c492815512fe0564468815313d6023c2dc831302920c342d982a501e2096c129825714522c2c57889df06322d4443a842b0aee0bb439a86f3072a06ac3538b2f0a9a13a421342ed82ae24940aa897f02a627ac0a486750d261a445a481ab0a8e1394355425d81b621940a989eb011e055418685bd0b660c5c3b1875d0ebe2ffc5a8887503561c2c18391b881e3036c17b82a501e2055c492815512fe054c4f5808f0b720c4c0a482fd23661f0490d91f10f460bb451487f51692097437b85db03090bb606d82f7054a03c40ac88d1011e277c176842b16a10bde432815313d6055416a82cd10ea0c6458542a582aa036c4bf815313d60c342d982a5055a2bc431a81aa85db055c492815512fe0564468815313d616e40a482fd2366486c8f8827b165e0e5412e8b490a8e139405787c70252039a13dd21b119613a4283425d8cea1a3c0d5854d0e5903c60ac88d103da07c451489df16a1036e047815902a605240aa82f701b603c414f8851115e09742c6859b0b26139426f84e909d6282450589f5141e09ec14e887505da136489b81ed03e226a42888a0c89b316e40a9825b04ae26a44e7869307290bb62dc831302a620c441187470d4e1bcc33a868f0e450a762dc85ab06260c1435e827f8dea261c379427b82a621440aa82c30592276418c887484bb054c06d80f102b222bc428829f05ee023c0a4815504ba26a40f6825b04fe21d41768a0d0ec610ac13d82c313b20c6450785df053a02543bf87a308e90a7612d81ed01fe03ac3c5841908e909ee12d81ed05fa0a74465827a85db05640a988af029216f418b86650c6615144ff8083137a107c4d282c517d61dda13fc2f704b605640a980f1115e07b414f81490b7a0c5c3ae82c9053a44dc17e80ff1062232c04a858f08561d24506861b0cc909760a980db01e20564457885105ee023c0a48155061a16cc12e827f05da094c12f825713b2283c4e789df141a10ac18c88750b521a9c3608a0b0ade) (ReplayFast.packedGroup 6 0x182c4a0810507a103c60aa81531082055c47b84df09d6251c14e894c81d7037c0aa80db00c603dc0ac815301ea2214048894b085607c43b1884102ae23dc04781490cea03ac4a7853f05421cb441087f709ca137c2758945128e2534349829d127221d412b839a81d7037c0aa80db00c603dc0ac815301ea2214048894b085607c43b1884102ae23dc0a4830d0b661ccc33580eb0d221a6434b894d128a173412f84eb0a761c2c3fb8875059209e417e40eb8b660c3439980df02aa036c03180f702b2054c07a88850122252c0f8876302ae23dc04781490b7a0c5c18289390536095c07588750e7a0b2430382fd226e232c41887490c3e24dc0ee805d101a00c41e881b5128200dc06040eb82aa054c49c85b3061a1ccc3358159110a10ac420815711ee16ac0a483050eb21c2c35385cd0d0e1a344a280d1129a14ec05882130c9a31da06fc0db00c603dc0aa815301ea21040ab88f70b560c342d983050aca15a4287850d0ace251c43a894301be1d643ab86c70d8604b449d86070b9a1c6c39a86950d2e251449c80d10162081c63440df82aa036c03180f501ee054c420830d0b66037c150829b129e24e439a80e78d2e0aa206fc06301b603dc07a815302aa15a443a8567128618fc49b82c50c36055c47b88410aca251c14e894d04be05644428091129610ac0f8808f029245d42ee893f06a206ac19b8d6d02fa004c687409181b6018c07a80f702a605542de83170cca02442b4856710ea18cc4a1409181b6018c07b80f501be02440a98155108216f418b8665237204044a782a10a7e1d7c2ed815902ae023c0a487f70b421fbc41087a70f1e1f2c39680e7127e0da419380eb129a277c01340eb8cea054c0ab815511ee16e42d9825f0cee03ac430894481cf054c0aa85bd062e46e42ed8159110a039c288894d126607b423a40df82a6055c0aa88f709d213ac49f80e712990246031815301b603dc07a8155108216f418b8665237204044a782a10ebe186c0ac888502ae23dc04781490b1e107c2148943127e04a431b80e710ea24dc4a682c903ca097c8c6406381b6023c0ac81530292055418685bd0b660c5c1798063109624f4453812f01be23fc12f80910b1e10ac20f89ed13ca19940948637062a186c43a89b902e60b4c0f282ad2319024606d82f301be23fc275825f025e054c0aa8063127a15040ac88a7011e05242de8317012221d42b487f70b4220bc07886650c361d24177816c81e3036c17980df11fe13ac0a4815302aa018c49e8541025e024443a856904f5024606d82f301be23fc275825f025e054c0aa8063127a15040ac88a7029216f418b80f10b420244332825a812304bc06d82f301be23fc275815302aa018c49e8541029203c42d0878f13221fdc409825f02b2229c42585bd062e09744f2827f237215142ed810113721ba40b981e500ca19dc283809113ce04ac4f0427f82a6018c09780db05e6037c47f84eb02aa24f42a0814901e209ee2d0825f02b2096c453425d825e036c17980df11fe13ac0a9815500c624f42a0814901e2168412f8159114e04a412dc8fb02db1e3c4c884ba81e3036c06f88ff02a60554031893d0a82212c179808f0b560c342d983050aca143c286856713d2279409489ed01e205b431c825b03561ccc3aa8d9702e6183436185df018217340ae89a683571d340d5425b82a60d441fd89e10bba35d20d5c5b90b5613520b6c4eb02a6055449e884b0b560c342d983050eb21d5c35386c3025a181c38d85cd0e6a1a5c33a8695138e1efc4f380ad23dd04b62d585bd081a13246b840f180c6054c06d856713ca04a447d856513d20bcc06f88ff09d6097c0ac88a702aa24f442585ab061a16f42d983050bb603c43ac87570d4e1b0c373881304f627841a88d170c0e040e5d987350e3503c62ed806311f6054c4f680db05e6037c47f84eb04be055449e854102b2229c425808f0c3604043fe8173100a0ab446581030cee19e4305860d13ce271c4f180f1018104a62de83170c66199206fc12f02a6018c42580db02aa04a409680df0aca15a44f4829d10e904be0a980631096023c0aa830d0b7a16cc18b87630eba1d7c5ff89ed10ea27c48dc81eb0e6904b60a9806302aa24f442580db05e616e418984e509be13a44f389e913c20a7443a80e711f604ac09686f50dee259c360868f138e275c0b982a7015a095c16787fa825b039c47d815313da04a40ac88a7062e0c142ed85f7134e096c04a877f11961e8c40281830cb205ac30d861f03b226e2095c15302b2229c0aa893d0b7a16cc01880351456278a073c5bd062e039a094c15302b2229c2de8317085610a44f689e101cf17c48dc40df81b6054c0aa8063127a15040ac88a705e605242de83170fee1f142d088210f4e45dc4c8878f01be27b48dc89df0be2269c4f081ed04b6141a06fc0db02a60554031893d0a82056445382f3011e16e4189830d0b7a16cc32581f101be19d439a86f702e6176c305860d13c6030407389e701e2271c12b8ae50a0e00c451589e081e3054c0ac88a701e20416018809481e316f42d983d30ba6056c19985fc81cf054c33e89c702b6269c12d818481bf054c0aa893d061a16cc43589f10e6a1a3c34889e7138e095c2b8406381b60bcc0ac81530292055418685b302ae03cc2b5888d00c621d43ae80df1302)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16ac2de840d0162063448040b19992095465d409599b233240a98a130127187c30e822e8107018c0a985ab060a339404180930eae025437f86fd1425025651a89ea8127054c0318ce501061c8466e85ab060a024c05889eb109626e437d809513e502c62d58153060a1bfc37e8851137a284c04ac7550c761d6a049c15300c63394041872119ba16ac0ac8305012a1bfc37e8851115e284c03c8755012627fa04ac15300c63394041872119ba16ac0ac830513d6212c45386fb00f227cc4f28755012718e43ad408382a6018c67285b3061a1ccc032809117de28444f885410e020a7c50e80830502054c0ac88b503e2052417e8799021a00cc01a86188107055c0a9891710aa094c12f89dd0632286a03cc1b702b2054c1ea809480cb018c0a98159061a16f42d9831700ca1ccc67280790cca020c50889f1116a1c0450e85450c66036c04a89c281070c5c2de81530b660c34032873300c6339403c91b90cca16ac182872119ba024c4f5884b0df6020c4f940938b56054c18286ff0dfa214450980838eaa18b45d9407993da283437f8a1680cb054c031806500f2024c2a28a010c7e020a049c07900ca054c04989bb025226fa049c07900ca0244031815302aa0c342d981570126180c05880db1226214c50b80df0e69036e0a985bd062e46e4319884d02022812058c6030e9a054c5f785b9062605640a4830d02ae1c7c2a682ad0e3619ac3798cdd01b618cc4f2890d1156280c16281e504be19e417e80b11395036e156854d062605640a98149061a055c48989ed1162285416281e504be19e417e89d101631e6406d409380f20194031808387c6336203cc06500c6054c2d58159061a16f42d98317024e1cf4332860713da28042098079137e01f40cf8029036a26c203cccc902b2055403c838d075a01544d040658122018c0a9830d0b7a16cc18b830507aa024c03281270e7a199466c8607141a28643118cc9137e0e240ee80b113f101961ea815902a616f418b80e70cca46e42a28083186a03ac45a8065138503ae0ac8153061a16cc39a80eb00ca20d408040eb90924c4a073c3d502b2054c4588a170e16039c4df809581060252073c5b3061a054c50b873510a6055c489873702aa06dc3138cd901bf039c34389d101a202b4631409387aa018c0a985ab0b7a16cc18b83050e3e1c5c049866519b21d64506866f0e36181c664838907ce27e461a80b187a200a447040938e3e1c5c1ea806302a616e418981590e9a180c670871b0cd632d43798093186a020c2a281d3196615cc11b89da8127054c0318cdd01222fbc0ac80b10126229c4f680650a8a26e2058c15902a622bc50685451349024e156854d0626054c0a4830d02ae159c04980b1083e03ac2a28905138213ac33c87c501be26da075c2ad0a9a0c4c0a98149061a055c4898a1509d619e43e289d101bf45dc06dc2270156042a058c15902a6228c2a288b081270ab4189815902a605241868157058a0194459887b04be19e445282270156152c3cc81bb05f90246031815302aa05642de8317127a252442088850122252c33291b90202253c37f8ce50e2e151431980b08123054c0aa8949127a018c2d585bd0b660c140488cd90126253c37f860b0c1a33944a089350e2e1d64337871b0c0e33241e88049071a0f541f388e1186903060db807c8127054c0aa8063012233643268cd310820c342d987330e6a07ac4a8873d0c3e1874303822f199102460aa815300c60244049894e816324dc0418943012b019461a40938b660c3439986030e6a05540a9884102ae23dc07386871272251406880b118c50246325815302aa252449e80630b720c4c38f86ff0c1a339449a87170e9a180c38d8ce10b8619ac3798cdd129a19e436a8939011f08fc66940638b720c4c0ac81530292055418685b302ae023c06d806301ee03d447b88850122252c3b181f10856037c075861b012621d409382c90e661d244a78829105a464c29f82a123e22c4c3e1872d0cb213ac33a85db0dee2532049c0eb0c36037c0aa80db00c603dc0ac815301ea2214048894b08561d8c4208149061a16cc07880930ffa20143fb853f0a76253c4a287330e6a1c2c343409381b6018c07b80f501e203ac06f815502b2054c4428091129610ac3b1808f0b720c4c0a4830d0b66176c04986a70e9a1ccc4a7853f054218343e287ef018247c48cf872d0cea1bdc4a685df04b224cc0ad89388127176c078815502b2054c442842b03e21d8c420815711ee16e42d58313061a16cc18287550dea180c4a6825f0bba24fc04a80930a7e14ec4a781071289024e078815502b2054c442842b03e21d8c0a487f1240e0024049409582aa05640a9888502ae23dc0a485bd0b6603a43c58789240e1fbc04a853d0a7600c44a08a2b128903ae06f815501b6018c07b815902a603d44428091129610ac0f887631082055c47b808f0b720c4c18685bd0b6603ac39a894f0a7e0a8408288750e2e0b246d1860b0c3a19344a089431b2e04ac27284df09d213ac4a28947127e253419986f30bda1aec0f783cc8257054c0ab815511ee16e40a487c30f8e464c129825f0e8e24ec4a686a7269104160aa80db00c603dc0a980f50b660c3439a894f0a7e037c0ac88850122252c21581f10ec616ac0a485bd060a1d643ab80f10cde1c6c3f88607240e) (ReplayFast.packedGroup 6 0x23a406b8cd90eb2193404a8cd281af181c02f81591072018c189830d0b660c5c182874d07f6338466181ab22de239439a84b10e3619cc41240c18116018c1c78cc88163017c0318159061a16f42d98317024e1cf4475866519b2181c05888e88117022c0d240b184fa3322045c0650ad61be403c803100be018c0aa85b90b560c4c0ac830502ae0b1c04588790a820a7c08687910f3a1edc3f28139026e0a3428f851d01ce110466c81270e9a338426882491241022e032856b0df201e4186803100be018c2d9808b1992181c39e80b10a820a7c086851f0fca1e42058c2c70ad61be4189815902aa0c14058851f0fda1dd409b80d701aa225c44586c7049102c629f861881170c3418b805f00c6055418981590b7a16cc1828387079a024c058808b0a7e14ec281889d112a20942448734816309dc65a408b81260194163856b0df201e402f806302aa0c4c0ac8305011612dc28e80d701aa1fb43f5889711161dd4417824902721a9c36380e70e861372045c065058e017c031815517de16ac0ac81490b7a0c5c182844101161e74058866519b2226c073827d0c9e194409d889f0f86222c3ac84df0d8e225a058c063015f186c056c0b1024d022e02f806302aa01942dc85ab02b204e409b80e701ae3364045889681270194163856b0df201e4018805f00c616e42d5831302b20c142a0829f021a1e443ce87e5027204dc28e80e701ae03542208cd9024e1d3426882491191018603c803100be018c0aa80650b7216ac0ac815700b621f445d88c3110e0eb4163856b00c2150414f810d0df21e443ce87e5027204dc28f851d01ce035c2208cd91182022e093874d09a101e602f806302b20c342de85b3062e303c0da81af00f20f444d088bc80f30554031805f062e0c340da8c0f035e056445d88c300c21be4443829f0a8201942b5815710fa0c4c1c386070a3e1fb43cd810b015602b405788b9117e4e6c113406182b20c342d9873319ca1bfc462405f80c6019403c80611992022c016805e81170eb418685b3060a0ea41d286070c0a1ccc67285b111e205640aa830d062e303c0da8035035e1de44ad86fb12b901861d6815902aa0e1c4d0805b035201540148c3500c2068a03cc15500c601940ac8079035206bc607809300a501e603180650b7a16cc03c808b19920f4411e80f11869022e031806500be022c0d1405f80be30d2045c02d02b2054c06040898a7e1bfc28f407980c605540328bef02920c3418b815701b6303c0da8959123a2a1c53885410ad60b1c14f80791992037c37c83bb0a3e30d43f687e70112022c3cd91370f8a039408540df861a16cc3998ce50dfe2a2a03cc38d00f2068a06dc8f1012700a40158c35047a3322048c159061a16cc37c86ff0e66236a047c5cf0dd617ea041c513071d01960418093011e019438585b3061a1cd4191916e80cb018c03280830126023c66480910c3602c63a6809919c10246384870b0b660c3439a864b0b5605640aa85bd060a33643ac864d19a6173c37585f9016202440d481af181e45bc3e4805a816333241d892c91975024666c8cc90b7a039c0758c3500522384479836f1a2d023e048808f053e024c041806500c616ac18280b119b21d64337871b0c0e332406d80df0c16039c61a80eb01e300a467e88e081d7054c18685bd0b660c5c1e881b51359039e1f3838c81bf16ac0ac8153061a16f418b8a11116a26cc2a081b5006204d402e83e70826281206dc29f02b2054c18b83050c1a067c0d78a11116a270c2a0813500ba0772058c091011e0a7c0498737010601940a9806317de16e4189814902ae186c3a6860319c21c6c2e186730cd61bcc66e80b119a61b5432a8653141e24542a086b3222e0b0c129856509be1f1a058ccdd053e192c0ac815302ae176c2fd85f901b602c4507891513a622cc2a080ad0ffa367408540db996a08440c6939d196502c60ac815302ae02c450888b5122e27543fe80ad100a1e642a540b18b72054c2d9860b0cf219dc4e491891399023e049808300ca192c0a980630b720c4c058874d0c06338406d89f10e3618342e1866b13561bcc66e89ef0cf21b5404789c681b7036c04180b10c06024c3a6815302b2229c42580650122018c2dc8313061a16cc39a810119a61bd44f785dd13c2039c607803501be278a073c5b902b205542de802b028e0eac1fd838481bf16f42d9803124420f4a06dc0830162054c031830d0b66332406d873501ce037c4f140e78c060ec49108cba81bf180c2de85b324420f3206dc06302a6332404180b10c06024c3a6806502b2229c215809113d615040ab890917de16e41898149061a16f42d98317060a27c438d82ad0c1619cc33589e3104a1bcc1e8850913de00c4275919c816302440a989eb0a820564453884b0126020c03280630b5616f42d9830519b21d643268cd3012a181c3858cc913e20ab430589e3071a0f441f3803102690256337830d0b66040a049c08300ca018c0a9830d0b66049c39e8cd90c0e024c4f9861f016226e2049c15300c60194041812719b21934669830d0b661cf4303809102b20c5c182829f012a150404988b701b6077402e8135006200cc0da89b481b7054c4e281c3260e32ca049ccc901263362058ccd919920c5c18281dd0162238401489a104f902c618b830503b233643268cd30c96)) (q (ReplayFast.packedGroup 6 0x139223ac4f509f204ca0f4c4bb03d2029c23a80111e2a4ce476444758976175c23a41e9897607a499f44bb801a144405384bb002600447938e3d012e062c0bd801f04ca10aa288c4bb03d200447a044bb801a144428f852906be029c2e08ad9065e00441d6847709760aa2294c0a70ba6004476793391e39147e28880a7001a175c28e85c115b200441d684bb1c9114762eb85d300223df2288c1e90a220a1418a938e8a23004478d450f80223d1a286c0111e691416282929f0442021a24fc0091ea10f8e1d583e3093d142600680131ccd12de28091470d090f8e1ea83e289473f0c142906083df100c0f741e983d2176425b80111eaa3c5479d8285034e069487e84a2896f17640f485c1000200340088e3f080612da251c7ad1e51114604b801e83d700040f541e9800217040f483ab001a004422885d709463922029c09700a5105e0c5924883d30034008841706be07a41ea85d71c92100c7c191b1260206dc0bf81790a0f004c79a441780020f5400680110bae174c78e8f7d1c8e11b420184011ef61eec22384491f0212c428082071efe1cdc3a7862b0286105a282c199043a058a27dc285034913de2e0872688a311b422844e9a48a0082272c0111e7512ee04b8001012212ec21044df88de0cba26ec09702660396072802289b3168c2d7840c89af10ac00f44a38002128a25dc55500a912de1d584a3812e11ac2bf807e88d7000423544a18b821d343888136893f170c2e083a90e260eb495f447980223d5223ac0111ead09de2e0827688d7025c88e807f08d30b940a14451800217040f7443389662c72161c47125f907c600081f084e709cc161442b81de13f401144298b4616b4267442789924b520fcd2db032a05e40bd80f703f1108e015821301660fb41d3441f83fe081402b43ef87f2084a1eec37900490f0613686f6877705540ac805287731d9c04343b581fa03e21d7c4ed09450b3e2e182ce81c30a14070820e8737090c0e8817c872b39f42368e8286eb16b426a42d785ce1b2a131c2d7010d084e1e0826283db07b4109435d8b860d721b4c37706ad0d7625f87b908b90cd610b831d8472082a18cc285062b48f4107430f87624c3a183c3b112e50bf61d5893108d10bde2d185a509450bce3a6871285df0a1c72642ed8afe050216ac19502f507e61a881f906a2180421886370cc90b4e25f837506ad07e60fc860085a30a1410642cf8e9a1b2a166c3ad26e60242164c37306a90b1e25f8356858b153c2ab83a88587095c73442ab87f64742154c0a71c4d0a9e01583ef07820e9a152c5c5000d0a06592828085431b3c1d5429d8a5a04ac23583aa8537003c71e428d8a9e02ca141ce71001e3922140cc9f065d09fe735800f1c8509f625085ad093d09ee289912484f30fec96d4277956e0ea2139c01304b5081e01585c30b82081c1d44263878e02ca12ec53300bd096e0088e3a84b30a241064257801e390212ac00f1c89094e1fd823f86aa47441d3823d8a5e0eaa109ce3308ee3ac2103c3c7125107c62e081ea83df4dcc1d541ed88da11bc71b41eb88920cc428083ad0751079e2b4880e83bf062c3b641bb8bb21b720d6c36b0a5106ae36d83a682e7017c0ef40db885a036a056c1e7015905b61318800828b180c8c3413b8a9a21aa05ec4f9017904e62ea8497235904de30188ec826b00b4463412f805624aa096c26501dd04ae3038422825319bc2284127805a2362083c2e90289041627d8394820709cc1554101863e13da07bc4f1077103d6139831c81e3157419a40eb8bb20cfa073c5610f41039613780ee81bf10cc05240db8b5e16d4217833f067a175424e40d78a72168c29b40b183e6075a057c26b0192089a056c6210cb102560fa82df02ea075a049c6730b99024601583a88117004466140798ce21324230406588062462031c7390d71018614381a480bf05540ac830d0b66018c02f807900c206a402d80b10b7a055403c815900c206a403180530056332401485ab011602bc0aa806100f2056403181ad0062017c032815711be233c44988810ad60b1c2a0809081170554031807900c206a40ac8053005230d40158cc907ce02b466c406180f2017c031815900c20eb4478802b0052332461a83b119761764045809501b6237c1f08b071985022e03083ad061a0c5c031807911e200ac66483b11976479c2ec800300be16ac18981590b660c141c480930df2144c399882501ae12243ab875519ba022c39085cd0c72238a049c06302aa01e403083ad11e200ac6648389076a00c402f806502b2055c67280db1126220404988ce81b7018c0308079075a23c40158cc9005216ac2de80af815e104a049c2c70ad60a7c048c10d0f221e74069813680c301e402f806302aa05640ab8061119a21fc46b809111e22244672802b01263322030c30d00be018c0ac85b300c202c63998ce5012a02c406bc0d70dfe1bec46a40d791a61c0447a40b1818202540318ce50b660c34399805f0b560c143ab8755011602c2060c5bd0b660c8c18f83cc81170564334808a8163017c03181590162022e66e87210116234a058c313061a16f42d98317060a175c2e6860519920f34289882509121a6c14e8458812b018c672805f02b22344045c2871969018603080790092022c05880c100be056441c80630b560c1430383ab0252) (q (ReplayFast.packedGroup 6 0x242eb860d047e41c418c859b08ee036211fc0ed0012174c2e080010d76197c6258ead1d5e08fc1ea926b23611af635e90288def03b40f486f720391bee8ed929e8def03b40f4906503d20c647e346f5a46e4c02375ce2d0d763bf2374c3d52455101e04b8795080e05d4011801f06ee04b2203c0970002447403e840702851b961d992b28dbb02cc0af848508b11b6e2e781f88db3003c7ff43f5880e0fd405946d78996101c8e84473a3a2255c2e186d686c70d8c239832e8daf0fe44cf46cf8012393a35ec6bb001239b2307c59b0d7639640538e288c1b436c35d8eb087c70ecc19843958aa614c215fc4cb080a474206cc217016a036410542b5877a06bc12741ef857e1c52076c5d301da175c1ca860d03de170c36b860f0a920ad41f1855520f239ec35e86ce856b174c07685d7072a183436b81ef0c1e152492a8fa720f20ad483a81c7088e46dc8d842b58bae174c3dd8449056a41ea36bc0ed0bae0e54236860e8d9f41d43268447094a17961ab85e523a10e560f786bb0bae03b422085c1000200241ca832a8d7b2c941ac46bb8b82000433b432b888e1124252850106ae0ea41ad83ad06550f8e8f28fa683df07a40768fa50bae41ac2aa846d20c6174c07681e920ce170400080091cf207bc834864d08921eec28083e320dd07be2e0800103dd1ae622081768d6718ac26e42a18b82000467482a11cc914fe0bf853f02f11aae0078f8e8d330024732442380123a021f7c3ef0a561494211469597aa0ea22d4c00f1dc907e60fc92d48987003c7fe40ed8986495c26183b10d321a5434c84c3076216a422091e508da1aac2eb80091cbe003c7ce8651250a03b40db92991bc51aae2eb83b1001207b40078ef3250a0c541c981b7050e3c3497a8f0e8d33130c1d892730986175c0f486968b53174c93992550b510e4e1ac840903a618c4924839300360d5234bd2551f991a5628a838a8d1b0a1487e465588da0a02261c68d0caa11b414081e90d2a3f121f7c3ab07de0ea21b4c4c306d1199e2e985c100020fec129865f06aa0c1418b81270cce075c322469581c2111a347c2df03ad141636a84b5227d03b6257818b250a05ec16f868f03ba141404b80ed0f2d1a3e0c581b103ee4a7c05d801e8d1b19540f8c46d03e119e60048e5c8cc7002472d46558bae19547ec828515b60c5481746558bae174c22085c10002195433186790d1a19dc34782850d27069c87e81c71ce11a3e72f800b1f391a368238235223e3fb233cc5c100020fec12983ab074e47441aa83170b5616e440d8667026e1342331c6550bae170400086630cef049c150466380120c6472f465f800212bc12946558bae07a46b3865515b6408a32ac5d703d2194e6b3831489bf11bc9b584de8ca300041ac81d30c6210241a780848c9f002474c463f8b16050a31dc0091d4d18d6007902a8c67002472b462d801238c22f2c35b07aa179431286d30e6e1b22167c4c306ad0a863c983fd054107a616780110bb207a2315c5ad0b6a0f3421042b58a020ad2310d057014e3be2307d077076249cc7d7460da10e41cc2aa8faa8957198c25582050406008a2fbc2670ded07a679d85f703d218342aa82cf26de1472306c2cf1e2517de0f483b1059e3d1c2e78ad91e8514767a080a71d8d07a616781e91e7d0b3e2ec85f70a3a00442f58f152672163215ac74d0b86170438e8713056a1cd414791830b5a0c0437b82ce8bef17642fb45f9826e128432f86668bef17dc00885950a3a3c522fbc5d903d214740088f4e8bd73d440538ec88bd33cbc0538ec48bbf3dd40538ece8b6339c42ea8e668b333b5c0538f968a3b16c4142851d06be166427d820d035208440b1817f0bd217ac307867b0655166628e801103d24d1c2b7c5d71edd14762d882850ade44ac28e456f802216c42b781e90bf215542e99323002616622b7c5b103d2177c940856e8b6300440f485b10bee11dc305d1e51e3117e62e98f6c8bef00442f8c5d71e4116c600881e90b423c649a385b08bdb1eac0e545df8ba6175c87045b1a4aa174c2d4c5d71fcd168676180a71e35166e76f80a71fa5165628a8391069a2c722c9c00f205d15be2eb85d31e16029c2ca455588da4bf2272c0111e5913360078eea8977004478c41e983d212ec2ec84e4897707a425d8013002216342ec859926723c520f4c4cd03d2174c2b744cd8bae174c25d81e9002600442aa835f0b2613342ccc0a71d860c6476245938a2237522aacf3106323c7225dc5930022004c0f484bb0b3217642aa45938976164c00885d30a223dd22ccc5d91c1516562eb85d321d5164e0f484bb002237422c7c589028515a619883ad025512ee2ec84bb0ad213922c6c5d90bae3d5a2bbc74d0e3915d62ec8df88ae717647df4571835e44322b4c4bb002215a425d81e90adf00446e5832726f615ae1de832c8ad3173c0f8856588da3d1a28fc46d0ef90b6e16d81428977176425d851f002217640098555a53206dc9428f288a3f07a40088dcc8977175c25d8011035e0ef48a8851e8a9711bc2a3c32f0696111a25dc5d90bae174c00884ba8a8b0a143eb4541877a0cc229fc1b7236114f628b8289175514e600f8783004914de0068e3e8a531764747451f89f63c8225dc1e90a3e373425d8dd48a3f00446e94511877a2b6225dc46d0b3107a62ec81e90976) (ReplayFast.packedGroup 6 0x1c241b186d90a39101e203800f256a3daa203d2b5205109de042862d04ee029c05a84070d063b62203c69d080e029c18c8f02880f1a1420342778e12029c05a8005000209dc38083fb0c0a24648e884530b9909de05a80a7000a024c37e864d04ee16a42f48ec70ca63b4a2d4c64d04ee02d4053800501261bf42d4817f26020d6c1aa83d50c4a1ce40078ef48b5302d40b3821104b216a2316c0850dee1c0c3858651014e4ad476680a7256a18b2385c0a7016a1a0c7814703816a193413b818b02ce05ec0bc87671a451bde05380b5000a1bdc1d887030e13168400785988e070e341c783d50a321bf4339917d0e0219348ff810885bb0b743ac47019da2003c77846fd9dee003c76a46f7899a3b3234ec001095e094a333c0b50316059c0b2817b02f2199c3b382df0d391bae0058e448c8f10240e986470c611ba611181688d7b062c359c16702ca16fc0bd81790ece07cc0da82df11e61e5a34ecd21007d179e0bf86d30bcd1a6e351869b04da0e721f7c60707dd1a4e73680091e5d095600582548cf3003c7b54085810a18ce05580a88be3003c7cd4423801e4122042c085000218cc2118fad196a17c4129c60504a517c695a8fa6884718cc04280b5000a17c404984230c0a3d14848828b001e06949469002884702d400285cd08ae47441fd83fd08463d122f8c5f10c6702143198363000a02d404986930b9a181478f8ff1050e4c547f784c923a20ff433c469388ae19c433691d107f63c7c7f783351fd90e7e00280b50ce213242e6835723a20d6c1cf8d9b08b118ce3198363010a4ad47eb8f191fb608e493a8fd924161f547ee463386c61a4c3198f188d2713242cd463389920d8c0428fd706b218ca342c0b50d07062c333c1670fa605ea06cc3b101b1194e1449130865f003c803432b8e3e0cba042c64d016a001400082770656194c04984071e263ec47d987390012189c3128e51036e070c1ea80851f1e47441a7817c880f001405a80930c9a09dc33384070d063d2a203c64d04ee001405a80930cce002400784070d071ce41458625034a1c0c1ea8611248d101e74384072011199e8498f49001e2e1493590068ca70cac2f8c0b5256a3cfc2f2c0091cf6003c7fe8407a50e195c20391bf25090cae32680b5000a0cac04985e506c6194c98a82390be249d433682871fe9194e79287d50e7208a411b862724723c422f8c64d016a17941b1861b047249d4105821102d2059c0d4817f0c2a4c0400785e70e3e0d6c36983550d3a0ff437b8f9c8bcb0014049864d04ee176c90f8f231fee00243ea82871cc208d4895820d07fa3e7c7f9821106aa47441f2866d089e4644350456584721f52049c60701250cae3268277065615941b185e5045208e411b92931e21179632680b524ea082c108816902ce06a40bf824f0c2a179c1d8871f0da61a747ec4565816a001432682770656173430d86090c9a02ac19383631fb60ec411d92f50c2e0cb473087ad038606bc1ad86b31be90d8e05a921e865f0844351432b8ce6115c336835723a20d6c1ea832d065e18941d8847721ca1ce487342778ce213242f242158c9a2d740d4861683e30f940f840d98156036467f41f1a50e4a140f9821481b3132405440b583d2036405a827706563c5c2eb8f650aaa07c47ae432b9ebe029c76542a98016395213bc1e901b202d478b80b501b207a435e8f3c84bf002c73c410d80163a7a071c00b1d3102d608680b501b2038c28e85d71e8e155405a80d901c614742eb85650b8200041958f3e81c7038c086c0b501b23c4a071c0b501b2038c2e98f4281c7137c05a80d9021a11dc13b80b501b21aec3338f4504be39140e380e32361097e06c825f1c7a0a7e0e38b8484ef479479f425f81b2000413b8f4a821b175c7a340b581b20aa405a85a10bae195479040b5855203642e98f1d0be2085c23b912b016e02d41b183310d061a1414f854d04be0ef40748b150219183e264835685534ad406c86530d760aa42eb86670caa0a147c183190d250aa635e86530d76036415482850cce249c30746bd8cbe175c142912b01b20c6479a465f850a083c0b881a68ca7036414281a7041e06dc114817102fa3cb2307cf77014e3b42154c2a91c8903b60058ea881b3003c06c40e3a46e0cba06cc1e901b2029c07180ed0d7a3ba22cdc6e923a104161ab81050d99038e0f485d70c1e038c2cd902281c7183c2eb80e301b20ec467f84c926de352c80293152099183e07685d703d2166c6b3831520d5166e9b780e28ad315046fd4407814e062c203817a81db4ad4071c0d9014e002407180ed03d2166c77440ed814e03b40f486bd014e183c18c86ea81c703640f485d701c615a48118ffb26723e4a2b4c65f0bae07a4000856920d63e9423b9285036e09dc5c2906e84ef14b413b45698bae07a432981e9000211dc18c912b050e15a47e8465f83d20a867e2831920c5038e2eb800901b2038c32f82a10d76393c99c8e708cbf3e547fe9339205d038e2eb85c10002038c32f86770def029c0c5928502f60b7c0ee830b062207cc113816281c7175c05380e320ee39ec23b818b02f6101c2a08dfc81c7175c07183191fb1038e23b8217016a0cbc071835b11dd1af676e83191df518360e391b08b3738ac35d8eea81b31bdc95a80d8847f06a427d40d98dee03b435e86f701da)))) (q (q (ReplayFast.packedGroup 6 0x2d40079281251e406a0f5c0110716037404280b5000a07ac23691c120d507ae00280b501ba461c2a4808525fa07ac860463b801239a21c5c085001e18ec1c59333204918ee06e80b5000a461a06ec0dd0c76195c792466982ce05a40c487968c7718ec06e86571e260a1c3ea8229002648ec7884657802218ee04280dd1e2e141e05a800f251e3e4a06ec63b01ba3d2c18c8507010a03747b4863b80220374042906f001e0c648134507802218ec06ec0dd0a0e2d1c1c586528a0f0c6406e8507002219a41448517016a2e8c32b8f368a0f145c8ab85068cd3004c06e450781ba0044283466783521ec206ec0850cce037479e46578cd2195c2244667810a0c6432f860b1e55198e0078f3c8caf118c195c20d06561c12329c0131e4d18ee0098f388c6b16bc2104313800a0c4a317c3f923a118b6303916e8c5314c402f418d831a0592312c12501f5182e0708bc48be34a3c78844bd8fbe12f2149c3191e59097618285b3061a0a4c12e45e98a2a40ca2f2c2870629177e07784508987130c79f44cd801639ea22bc3fd270d11561458bd081bb145c1458bc501ba03ea213d36900c5101e1fe91d084f3034462f4215801239ca084c0091e6903d60058e2c81b31b4c9324085816a021406c821504f20e2c07a8109243e1a6211ec6070755042690f8f2681eb02d42208279071608f400083fd06aa474425280f50c0e0de42038109243e4002084c64d0211101e5e2904a847b0014000823c84f3137c1c58f11016a09e436783fd23a21294223800107fa0d548e880f50b8e02d4231846d1f3a3b5c11287e91f3109e60008005088208f47cd864d02120f541fe86291c9d04261aa91d106b6129408482790895085604280d9016a137c203928f016a4a0405d83b1084e0ec48f2846d1f3a3b5c10a8f98884f3e6c8f2846d1f3a482c39d8fa0880f02d494780b51f2a487c7fe438b816a4a3a189c603238103660428441016a05ac06c800f06260e2c0028001047a3c7a1eec46f131d0c4e05a800507160c4c1ee85cd0c0e3c4c0e1840687bb02d478981c307ba19bc203c00b05de069a1eec00b034606a40b48211273a392a1c5c313016a487c0058e3c862700041fe835523a20d6c252844b0a0243a41d242798a020eb41d2423d87f6181412991d10b9a0c1418b85ab0b72049c0eb84d10d8619220f8c607230d03d609383fd047a1e4a06cc00f01b2021478c83b101ea11b479081f10716144c79241f1876202d49058f1f03864bd405d8f1c81eb003c30580d9801e021494080b5243e3cfa042c0f501b202140f880b5017507c605a81f081eb0c4c1cf840706260364042800f0bbe09e47bb868d0a3902ee0ce8379017603d41ee440782d6036420340bb833a470c05d83dc8773002c752431381b218ca0f8cd83077240d207ac0f50bfd036606c80a7010a02d40f8842708aa3b0c7638ecf0626197c2f44455816a07c42138e0d08a90c4e0c6863502f6059c0b285bf060a16f4189822725a6023c124445581b2021405380b518e6003c77783b98cae4a140c5928702f6059c0f982df07710e7e00785a083e302d406c80a7010a07c47678e0d000a115496a41f183e202d406c80a7010a0004193839f1c1a189426680b5000a18b21cfcf090012003c71a86511ddd07c630d80d9014e02140f88e0d1e0107c695a81f1016a03640538c6f0c6a13320f8c0b501b2029c042800f0d063bba06cc085016a07c406c8427073e3f942f88f1e873f02d404281f101b2109c1cf8e0d1ef5109e00283fb0c0a109c8e8439f81b202140f8839f1c1a42121cfce0d016a001404990f30512003c18a903e81b302d40428001064e03641cf8f131f561894355439f816a02140f880d9000a0004193839f1e323c7c78e862507623c4467f8457099217347918603046e113e3ea8f24873f02d40f880d9000a0004193839f0bca18bc312863b0472003c93a8f9d0cda113a31dc0b5001e194a317c0b50be3336431a85f08bcb02d404280d900020c9c00786bd1f310e7e04284c925aa166c7ea40d983e2021405a800501b20e7c79f8f450c5a3d0a1cfc0d9010a02d4002839f1c1a18b42f2439fa56a41ca06cc085016a000419380d9073e189495a865f1e59109e22b85cc873f4ad47b640d981b20e7c7069333084d18b62cd845588ae113e2e692db0c5e4db2213c327000202d43128009001e39cc20492da873f109c06cc1f1010a02d40028001064e03641cf8239089e014400786bd049640ac822859b0a320a2422a8b0a889f19cc2e686030132437a1cfd0f10012003c75c86512085036626480d923a2437c204863a83e3113c0f8861b010a18b430d80851c1a0e7a330c2871f41194e67086351f3d0e7e00280b501263c747f5839f0aca3fa21cfc4c923a20ff433141f1889e186c04280b5000a024c1b1839f03e238347a141f18c36383484590890e720a2c007866103e118d6983818d0ee5114e983818d036e49ea227c61b08a60214227862d9c1a3eaa227c61b08a6021431683b11c1a02d478e8cff094a115c264844f1fd208e489f927504161b4c9328fe68c5b02d400083271faa3c6400786251f29114e04292b508a6186c706907288a74ad430d84531c1a3db2312c18d0d6516a63b3803e88a7186c70683190c6907c68008d2703e2421a13bc2e30489021604282770cce) (q (ReplayFast.packedGroup 6 0x7dc0ee40b985c6099440288070f9e29bc1b38183068e05ac4a386c7049902462f0859f0b3a0bec30e8659100a1f3c1a483668113022427f804b007605340a8814b110a263400b80a3014224cc04885db0bc246e44a54091829a00ec0a5804b02a2221400b89330142263404880b9029a052c499859f0b3a0bec17c81830f4e1f3c1a583668123022402582650076167c2ce82fb05f205340a48151029602fc00b80a3014201144c68933128e030c2798581016603140c187a70f9e0d9c1a2840f082a133c2908605078e0242062c14d029602e60b5868f02de24da044c04b007605340a8814b017202fc0228019131a0d54044814d029600ec02283491285030e2ed85e3129a1b041ce40bf910a142c44b40b9894a4744025803b029a052c022898d12860d1c044cc4500123242025c03b029e05340a588f705c204fc0a6814f02a200ec43c809702da05340a7803b029623dc170815110f201bc044403b809600ec17081430b46047c15c82bd0612044a044c24503161c5a026c06f0e2d012e01d82e1028600ec025804d04ca0b840a485a50b1204b40628111027e021c884911d0b8a07cc0b4404d85c202e409685a50285012e01d82e10096025c00f81430b12200c88e404b80760116170813e807705440a5804500760134044804b017e025c45082bd0dc502fe01d804d01121c44025c14b01721c2c10c82bd00961dba044c04d007601140a78151029620ec43d89030096027415e91650232463c08f890b015624442ad856102da001c4878917018602fc4848089120d013601d8045029e05440a581a9009a0ae408a883b10f6025c8978118822b0ae406286d90232157c891404d807601140a781510296013404b887b00fa086413280b9100610aa026c03b009a045408d80b904ce08660a8814b106a001a08ac04d056604541338218856716b4096804c84cf06a423d404d807601140a8814b029e21ec04e87031212067c48282df00e6013418481a902274a7c122404d8296053c486815110f60524026918f023e021c48583a51222156c2b0826707121a943808d7a807701140a7814902a2052c00080290076044c43d809d00d624140cf89090566098c36e4113807606a4022802905ea005c08981190572058a089c03b05ea005c0d4811285eb00ec0d48045005205440a5821905660ae4453819f1146200c0b1421982a2052c08f855f0ac222a430888b480770114014814f02a2052c01d887b11420af48b28219115100ee0228029013a129c022806d013e00b4014814f0296240c00c803b0abe046c1e780c70c7900ee0a58045005a00a44d6803b05e9165e2ec816485eb301c1db8c968077004401d835518350116392804505ea005c08985968e17211c00345978e4a1b8c15c85968dc70994385811c8b2f011439282f508f7005c0b142f582a2052c17a8703114d0bd6022815102962284392819f1146025401184fd025a044e0628162808b1c94132815102960af48b286e31152086402282f50b5a044c07742f582a2052c41a811d0172001a10cc151029604648c7811f0156031406388af0ac2229445688b50112460c45340898cfa16742cb82f905ea164437f872d102e20743f287b30fba086423d82850652303436280888e4b053c0a8814b10f61c94371c2bd00961b8c2d7811e8e4b05440a5814f10f6052448187031212067c48282df03ee075c3b4808705724a7a371c04b10ed1b7608c86e30199013602686dc8e47158439a471782f20912102c43f04091c46132811b0e1716b407741fb83f6129a384c1fd02c91c0e15991828e03053c0a5918b120d18de24286ce84c7098413140c9819203ba2f4c5e90c6e145428b90a68c6f42c428c90a28bd33f0c7dc85131f6d0bf617e903d1f2e146481442fd85fa145c2898f9485fb17a47d042c5858a0bf2232c4310c6e119237ec6f7201e40542388ee68def1bdc9c28eec8def11dc23790388dbf01f42c7c58f01011b762af811e8db3031408e4205840a0292367c66d08bd0bf627682fc85e7180c17946b38d6646b235ec93123b20eaa359c3430a5e117a355c26d0bfd184e8d6833f09da184a34ec3c5067d1a661128b9c8ae719cc36e447388e6150a049c323012507c619181f0883b175c2b9429d8c0e0a720efc31103bd02b620e80ac8d0b175499842a78c0a0a9a341c00f0d9d038600880e08c8f0c84884463b812e00a41ac840900fe44742c28468842b00ac12940e1842a03821cac3950e29164e32392490407080c3c340e186324a0407091d70b26175c90f421586320852283c5c1251d0856283800f266619dc10a460b808e001a283c63b001e182c2e081eb0bae00242838e708c17003c19181f10cee00243058e748cef011c1b1463b8646011c90f800f0bae408c2368331077a37b4884863a886f04dc32484370dbd0e2e07e838a8caf0de42ff465388764b4a2f8c229223d141e07091d688a706740b3438b8422033a1b1c323242107ae0168676808f011c0f580b50be207ac023808501bb004c78b40478716141c05a80dd06c607ac02384531e850e2e1b181eb25023cfa06ec38b0a0d011e00280b501ba181c8c3836303d6011c7a44507810a07ac1b18f3c87170d8c0f58652808f0d7c000804686c30eac3878640808f2b641b0804683d700440428507002203740f58607010a) (ReplayFast.packedGroup 6 0x53e1bc8022829b3f8c1438fa88297181c0f54033806611720a4c42f087604da019c0330d65051e01985a8828700cc3094075806601d201dc033007504fe01982c4824f00cc35e41218066098a034c03300d1047e0198668823700cc2b9411980660fd2089c03307dd037e019847281a700cc14e40cb8066084a062c0330429030e0198252817f00cc4af40bd80661e5a05cc0330a5d02ce01981ba815b00cc24c409f806606b204ec033035500fe019803e811700cc0b040878066057a03dc033024101de01980ca80cb00cc059405f8066021a024c03323a215ec4ab845d06ba0a3201cc02d00c900ce01984af017d00de3398458806700cc0ac8157043500d61ef8bc8806700dc01980350b7a16cc02483d2806f027c01940358066030c04f403380ee017c04e805f0172017c03b815902aa055c03d805b0116305c0698033006e00d401c887c806f05640aa8157006623e401b88788117017c0ac815500b6037c60b405f80ee002405e807700be30d4093808a80bf017c05e8077015a00b40628c4b01c230f2056c07700be02f409581131896049c0564113817a01dc0708113024e30f2089c07701c2044c2598d18822702f402f86070d29037e06f8112806705540ab88fd02b2055c48e803310fd037e0ac815302aa037c4a080331151037e0ac815302aa00e401b8884817b02f403b800f095e33da05ec15902aa01ec02d8077001e02f460983b3035e037a05ec15902ae008495a80bc822b00b43c2411382b2054c0aa89ad126a00d445041118a02477206fc07702a6055c37040c380ee027405cc077024e004469b40ad8022357204ec0091881017e1868305052202e405680c3013a017c60780491975017e0ac815500be305c11f805a80bf017c0248c2c80bf017c0ac81550f6206a402d81a7036e140403b815902a61894601802d00f9030e05c8d13182a01260158048815b02e41868305052201dc0568009187a049c0088d18815b027405680c3197502b604e80df1aaa199c05640df813a030e018830d062e06d41de81af14e102b603b815302ae06bc10789ab01aa246a04ec285050e339203bc09d193201dc1d6815902aa01ec02d83b7181102760618077075a02746549319013a32a405680c38226302403b83bd191901de0618c3101be01dc64640c38222326409380c2822705640aa814700560124646411182224b0c02f4111861a0c14147409d813a084464482d118f902760888c31095e0272088c111191a04541988111191a0ef40894115822232340aa815708c611dc13c41139812044464680290091044608981111811044e018830d062e17640da8168822305540ac81470bb201ec0b440df82ae056410d800d1925030e2578c930026320a05fc0bf018503261d680ea809305640aa83bb00920152062c30d060a14b4147805e8183174c0c640bd8b7205642de8157017902b606092210c0e02b2060c5ab04b901ee257807b0182030e67980111905030603d80bf8026003c649407b81720c840ac8157015a19cc03d86030b9a057400f407b80f634140078ca4817316ac18685b3060a02fa056c5ab061a16cc18280b880f70c3418b807b155602b205fc2950a6a017a03dc09d062e0c1430d81d902b2054c03e807a817b007c0ca838481730a3c31440ad80f60276005809c813f16f42d983cc813b002464140918cde0bca03dcc31001e30e2024c04901820c9c2dc81590b7a055c03d8006811304944dc407b8042007c0ce8085070901de0ac815709d101d62488495016501ce2e9845280df155c24e40698ba601a2013c5d9032e1c24013404d809a03ba034d1c309c605a2026c4f309f21172025c4f9019101160ad815d0d4500ee27685590165005e025826500e60b84122804b00e60b8402282650076005c026403b809601cc1328151029a00ec170804500de01a400380bd112a01d42158717014e01ec1a781431126474444b857f1132110c1a68d5a80eb01cc170804500d205d42c7406982d6012c03982e1008a0174132803b0b3e0bec1788591029a054403a807700d2222438b8893069e050c44b801d0b16223c44f83470c460fac0e587af0fb101be419801700de05e2039c0450096099401d814d02a2052c442898d002e025c04e809f01120b7c0398943015a05ac9248249029a052c49980910cca252a048c6a7029a052c2ce82fb05f2178404881830ffe106487c88110c3a1b9c4a886bf129902b616f86b68113053401d814b0096054444280171266011404f809d131a02244a580ad01721a9c0bc824a817302e4415814b029a00ec025898d02a2221400b8933126e167c2ce82fb05f20bc42c880bf06ce05e44c540bf84ca1f44537818302d6070c3a5827712a102e60a5814d0076012c022898d02a2221404f8017126602244a5809d012202b62ed91b881231e8c05c4089829a052c49b8151110a167c2ce82fb05f2178404481830386196440287cf00260d9a044c5e110821e9c3d187cf0ffe0d9c05690f9068a250c30d861f00da254400382e30b0e1d5c68b81e903e21d62022c04b007605340a8814b01120114442898d002e0814499894b0bc202444a180df00e607f449b893501721e8c3ff90f9038e06bc60040b985f60be40c240918bc205440a5814d110a167c2ce82fb05f202444a882e3017202b487c89370c36))) (q (ReplayFast.packedGroup 6 0x163405a85eb083a0c642b645eb8b1a062c2c6817b045249d42b6458d8b1a02d42eb90150bd6403c053856d1f224ce431445eb816a16347c8858d016a153c0f4924f2015163633480b50cce17ac007858c8bd702d42f5823524ea083c31482850c4117ae78a82850bd51a3e0078f148cd319a400780b51e2919a62a780b503d2003c9278f4c8a9f15b433486bb016a153c7db46698cd215b233ed09d26723ed2334c1e9016a19a47da454f9e9e0c642a746699e9a003c18c900a8c43029c7dc45bd816a394c05a856d0bae3a4c14285bd225618a22dec0b50ada029c71f8e8d001e0c642de461380123cea29fc447094a0d5c8e8835b07aa14fc980459f835e167a2b6c0b50ada3e8a2efc36702f515b62ef80b503d2414c3108e770cd215b49278f4e8adb174c05a80010ada030c1ea8f55038e184a334c0b5001239da310c0b503d2414c35d924f20a9177e05a81e920a6188479d80ab0cce3fe40048e770d76062c94281b703464a640d485750ed218ac2ef4667816a19960078f3a8cb302d40f490528c7f006c04043958b8617041ca4629816a18fc3148ee68c7f02d431f83191db518fe05a8ef88c53003c7644627816a41644138626872b0afc3a6839502b1189e05a8f530c4e02d418a90588c4f003c808462580123d4a30fc0091d19187605a8fbd23623eea309c0b50c2646c47aa4613816a3d4a2f5cf3b225617aa2b6c3550b8200048e883ab01720e9a068d16501a107060e0856d1ccd07060e081c72025183e290806488ef1b545748b6e879f4b141b880db079e0d52156c67508ed02fe01580be844f0984113410b855a042a1cec371073915462e98d2a85f319cc17c40bb8ba602ea1f5c55107d5099e27a826686c318141b044f18d9a160c36544298da21b2c21480ff0b0a13c403245f1886219222edc74d0b6d15b60e18e908a9b0ae436c443d89de10f4032440b846e08e479943f780fe102c1fb44778a1611c423b9056897306bc8a94347848a1b3209dc56d068d042e09d854d021506ae0d584b9204a12cc81d44b9896a12e480e44db8026481225ec2d903ae0a3a1a3c4db068e106c25e87c287ef0fdc03242dd8b060b7201fc2d9007d17462a8857900c916f67278e651c76038473345b9801e3d7a1a0c37f068213e401045b38486090402f45ab8c0e14b41d145a9805a030a2cfc3b7049d16760e392088b3719c4230457f8b1615fc794458fa19e3c422c5c5d90b2d15fe2ce8f2d0afe162c795800d268e38ec7988029012e01cc0ce801f255a2f0413584fd01dd162e2ce8f2d0762163c788859b094a2c7479784c90b163cda2cec58f1e6600ac2bf80c5000e3cac023800d1e5e38ec01c84030a4e11aa2c7c57f0b1e3cb40158007016a165e7938591a43e3c422c7c58f1e624d1c795823b077638ea2c7c151061e3caa2c5c09912e63ce22bfc3251e5e0c7c79483231e5a4a047884577844a033a1ffc5a70c0a0ffa2b9c029012e1b7a234c5d9016a42aa1a6c3f907da01d41a6809f068503261ad80c8810301fc23480808ac300040a9c5d502a503f601e833101fa24b21ffc3ff0e4d153e007900c8a5f003c71f450b9dfe3c142368ef881ff169c2da84ce816f03fc10b80b6885f0efc03240bf8c0e237434e9159085e02fa27fc4890d9d13a61f692f081a700b406944e388c2117c260c4c5086f120c03243d78e4210da02bc05507ae015a257c0010b861174262845f06ba0e5c290836b00c9129e217843d00fd126638f86030cde1d3404887150a0209d48e68448880b19cc0b741fd805607f20c6c40503190e76962839d06a912562ab806488f716fc0da44738be205ea229c5c3047f05ec0b38179047e059221bc12513e11086339832522f9089e12482ff044d106674a8e8b0d723a321fac3e723610fce2da9196826300b40984397867a0e5c1aa43ef89920abe230845d23a2255c2bd854f0f720192089c02b02250486157812087d715ec2168064879f16040a141578ba24b548b68b0725b613b42ab858102ae01921e6c36f0c1d0f1e01580d287531764947430b8666108206dc0db25e102fe30380bf066614ac1d441d785fe0c2c0eb43bb810a191a1cec58106990dee338845f08ba1484260806480971dc4012804b06810d9e120824301790d3e3a68603086d0d3619f91ad085a01d2059c35506ae10b4059434b9f8a00ac6ee4317804a007c21e8384861b19141628640860b0a1c22242fb9ee213247ae40498b86012423042f98a5a117a174c2e90c7d0bd63a686030c850bce17f830b03b907ce8df81f305fe0772178c1f701490b8e2bd8412858b0b9c3aa42b386061d5214ec48323cd0a562e1845e85230e8c2e08342851b0fec978848308fa019426282aa84f313bc0324277850e4282133c55704cb10d403242638ce2131c230425d855e0b6402f4253841a112433e8704849b05e40bd87710b2e08fe16f8146843311f40324215835e4784109c6ff034907f630281cb878a02720ddc42f00c906b626591d083573cac79b84b11e5d06361f9806482172a8c0854185830a381c1428de6830b0a2c1438dd883070c2c188822682df029c245803282c3010400f415f800645f20aec64d0c4d056e0c7819100bd056633786030aed055e216837b067d05562c0833f085a050a0a9c66d091200ca0a8c3212706174c0ce80bb15de) (q (ReplayFast.packedGroup 6 0x3ae0429356816702cc0754139889a0ea47db840102723f640a88fc50a3e3c620a8c655080104e6948844c80c705e40bd81b704522ac48db806281a305fc0bc817b036e08a43ed401d844a2d7409c801d01a1036e1b8835701b6132c0a140d1892e03448f3414f833a4b6c0a8936d029e01b41024401880212ec7e243838706196c3004333876a4c6416383eb23a10a3626484c5097e17542448333051a0192200cfd3089a1004352928e880311342008fd51fa612942648f191fb63e9c11c929108b510c6218835488b72dbc7ec44018ba610049478f94889b10047ca43ef8ce20fba1bdc47f06f510f62918636859301940c682c8872f0f9c91541bba5e60dc400b8397235103961bf81ba8043039401041278ce60f4c1e8848908fa181c0938928887710b424a418f8142063c00f42798af209e221bc28722c510c625f8118885f10c43214401801e3c621fdc2850cc10fc628985191f5104fe338845f027e166a064c24f01924c021b9c37300c90fb6104905487471b242fb86d086f719c41bd852708bd015e015805686db0fc4200433b89164932062c33b01890dae2d185a509390cee23e836d030e0d7419d40c586d613a41d183f901890dae14885c1068611f4241835706d618bc03242198aae0862043c087006d0f5e23e830c81e303c439982bb24810ade15b8285051641ba15bcfa5050e3f420c1c183056e06d21dac4890cda11621d3c43507090d46276843685230a4426284bf028e0fb41a884c106790a4697884c5097e051c260830d05210e8e274830d07450dbe2de861c866f00b4040843d06a904ce27784ed02650cce2ea866d0d36157498c42c586e20aac9798187067a18f42e1829884cb17542449319056609948d6429589060a54159c48324dd0a361b5828d06750aae1b5833d051b10b49784203a69a0b7498f41ff876a033a0ddc37d00c9061e00b91ac8293051c24185ab03760cfa065c36f0d0902e605c80ca817f175405f4147878610ba01dc03b0e3503ce830873920b5032e26482dc818b0a7403240c386e204e2038c071017203141fd85a90556129493380c31e2a002472940c3978a3a5c0048f5a80e302e41fd80c30556181403883a281870fec07940b987f6030c1aa835b0c0a0e8c1d6832d0171030e06280c30172032c15585790a6616bc1fd8355005618140a3814903fe061c2e984f705661e1a0ffc5f50405061e0b285bf03fd05260a380c5018602e406582ab0af214cc2d783fb06aa00ac30285a9064605242e686c30c921c9c2fa83650cd205920a4c35506b6174c27b8337252615ac35e4147818a030c05c80cb05560fec01586050c8a19040db833725264a6435e40f3875a491a065c3fb0c0a47441aa84bf06b6051c18690e9074502e605c81870292032c1fd80f306aa051e2d380c507f6181421d86450c82474426482c481e70a341fd86051e2a03147ad81470b52116c1d186cf098a12fc254805107fe3d5c03287210abe15744f8898501e62d52186c5270c1d0a361fd85270a42019425f91d0830f0fec05c92671ea105261fd860506aa0aac262844d04ce0e8a05cc3330172032e14683fb06aa030c15584af030e0d0a05cc0c507f6181405c83a7074600ac293852106aa0aac27784c9029210ec18640b985560fec1aa84c5097e032c2d484a9018a051c21a80b904ce0f4c367855d07ae0ffe251828b050e3e8a1ebc3d70fae38421ebc3d70fae36e21ebc0510fae376c1eb8e0e86670fec2d4833306aa0aac30f8187830e027c2c183fe866703141fd86050b520e8c28083331f723a348588125051603ea199c3fb24cd052603283d30af20e8a062c0c5028f000406140c587f6031430283550746149429582ab09de01942d5814909a102c60a380b0818b0fec96d80c506aa0aac277843506e20ccc17c8741069e1342199c35506660d5421a855707a507fe8df81b503fe19120c3c3fb25dd047e0c381890bae047c111805e8d833d942368f5e80df46b4037833e8d7f4064289900e8d7b37440078dee8d7714645d546b78e720572359c0091b6d1a9600b80488d3b005c1b142a5802e0a92333c0170ccd1a56012801f00d607dc3c1466983ae46fa333c4c9009119662368546851f0b64179828e8ca30c848e4426984d20972027c04f26e118a627784ce8a9f153c74d462782b605e2310c5d723d5187619191de8c27448402a45ef8b8617049a643cf873a0f3a2b8c3b70ae117ae1ad83d522f516f600b83c5160d10062008064835b0b3c00b800106aa06b404f806523360e9200bc5d9002d0b1e1b682c68b1b0a2c5d5456d86e2490a20ec2170839153e0048f5e89e7003c7b041c988d20722099c5ad09e604cc31e4109821239c2167c36d059d14fe7ff800f1e8112de14d8e64828312a40a0858923a111a6137876488cf39ec0048f3e883b082c11483d982fa05ec0db817f0dea46c2160c44724660e3210dc5c30b8212dc22441e789e6086a05ac2c10e45005e00b85bd016a184c05a80170b7a079c00b85bd001202d40f4c3191e29079e3a88017001616f200bc1e9002e02d42c6865906323ed200bc58d0db61634328854f016a17ac31480a7002e11a49278fbc802f189c2f586290ada153c2c68651016a4a140c581b702f608a400b83190c423c5420e861d0a7e0574107850507b217bc23381e68bd7) (ReplayFast.packedGroup 6 0xd7483d816106650d76830845520a90cce3728e06853f0a7c167c017251d0a7e339832101be00ec0e4d109055e0724942818b0d2a001a036c35500da0082148c2af098a12fc21e83730861037e33980c58076029c22c82af086212fc26283728077031406f855701be031425b803b0cce487a01dc03b01be03142ab403b818a037c25b80c501be00ec72591431c7500ee06f80c5007601c41ae40df87d60b8a062c0c501be00240058f10818b037c00480c5007601c4005848681bf002406280df007601c47928f130b3a3c7a06fc0c5001200ec03880df1e8a0a7c7a540df818a002401d8071050a249c06f427f86663e8a062c03b018a024c01d807108821802062c03b0c0e1ab201dc2910076031475582cf052200ec06283cd1d550316148803b018a09fa148c009052200ec21f82cf1ee110fe00482910076002c7968365049a02cc1468f6d02fe0d6c6a38f6e8523002c148803b08ee00ec1f5843e88ef40342579030852300ec23b80c58d4e0b8a04fc291018a0d5c8e883f9013d138e0938542890f3ce414f8f3288ef0024796443f80123dc21e6c3cd07dd101633885cc85bb003c7ad40df8bca3e1a03cc52d0c0e19cc22083210f4a199c00b80df05f20b743438078879b0214745435d850a4c542d48e7286673efc8fd8fba859f19c42648321079a0ccc1f78017059e255c8e885cd09c60e8a171c16105c50bde77093011dc50586947818b250a0a940bd82df04921da4234816085c7062c0ef92851a4605ea0bec5d9080900ee01d817d029e4ad471f40498842005c02441fb819e059c0fd8168843b08748e1403b801600ea0bec00f007505e6311870681a3017c0e68626811705f40bc822902fe11da01dc50b07d6142c06880bb0076022c73f92b51cee0934059839702fe0d6c9808e8081174a4401d838701160bdc95a82e3049a02cc0bf835b2602026475e42e385c6129474a8e3f23f63a4a17bc03b0c3602640c584731cc1022e01d867308823ae47238eb70472082c93a808b1d1e14a421f408b810a0abc252913f0cf6479201dc3a90b0e00ec1d482f700124ad47aa9285036e0fd201dc6730c06108400b86a506ba131416483150b5e148c13a803b01150bde17b83270012198217bc2f70c36002404c8f7e8627108418986a506ba10f4243458780121a0a1cbc42126a2005c35283c301150bde3128009072d0b8e33991d112ae0abc20982e3014e0bdc01b40d18a160fac06844e38b0e18e420943eb8cce4a3a068c50b017619a435986bd01a20a3495a8e7681a31af47428e871d06034495a8e811cee4d4416383450be24b141b885c3002e0d541e184e307d60cf2068c6d50e721ac406884a5193e351a35ed2910bca3afc7608e4d047247ec23b820b094a05fc10886a502cd1ace334850b01763aec2f28e7e8cd3142c004866907521a0e95a8f3a8cd3142c95a80090bca0ea47ad466187523d4a32bc18b00c50e5e1cb8f7a8a17142c95a814f1ccd142e00492b51e52053e2ec81548093116402491a8817702ec190814f000d01e60388078829311f40a444c1864e142a024c0010091064e0c986f082bf029c0af43c388fa1302099c5b5026503c62ae80f0803b007434c429d87860a72310c3250c410d7600b835c84d307d413444558a3211520c9c6f32692064a31ac3a70c6a0e122d3c51509bb169c2244313802e0c4a23ac47509b9023e40c8653011d142e28582ad08de4202328c0130915190e83286471bfd19066fe864720c512ce0078f5085bb1c4c16e871a85f70d6417d8f6a896312c42598f588c7b003c7b346378026198a317c00f1e7d187e0099062887f3ab42028e3484e309c43654055887e01520f7c6030cde1d340f781588c1f003473e45f19cf2055473b457d801e3d0a2a9c6030e9a17c417a40498ce60122245c00f1eb9057e245857c8093057c1ae867302be0124243c4c50591116633984868757160432841598e9a19bc3018159073b1c542a98734858b0b1409440db873a036a093c6730a5a181c000801702560eac09383c308b201dc8d64601802e01e22fbc0130b7117d600b80928ba3051c29583aa8aaf1a0c71c43778d66372a14dc00b053501ee1bb807a863706bc18d4443a2863a520ffc463088607fa250c2a7094113fe08a8403069d0d460058db6824f19cc1df85570a5a0d44000812686a314b427f854306a216ae2c189288b533a143468ebc8a5f002c2974203802e442205cc2371d4101e617c85430ce614b43038079098a080c2ac871b01721c4a12bc00b04ad169e231932a8ad715ac72c457d8556022a2b5d1091bbd11962f28f248197032c14643799e463c745b78f2083f30f9c2084195832a4c1c0fc837925b6173c23285fc890f148c243455f832a195a299d2b51f71149e042866d26ad147e95a8f9082a305447c844f7863e175452e42c1a58a0dc4252835507aa0b02265c57d07450cee19d8e62893b003c005849c8977394c8848dda895f02141f7433ba212379a162c6d30cfd0a5604192cd0d51019619d848b014e055496282ab058a0d7426285d1052a0192251c46325350556962837102aa0d52146c28d0665084e1098618893b38e48848dc6892f004c7e8449587664cd223fce5522123772218c43106ad116e7c980111e21113633993568803002c7304205a4aa3e720a8d2b50271))))) (q (q (q (ReplayFast.packedGroup 6 0x3e442eb8204808700ec00a8532807700ec02180150166176406d40b386e200541ab83550b0204cc2684043807602cc1b8801506420f3c1ab8355002e1294003802f235616041b882ab067a104c1e5804303ce063201dc0d70076130c059803b01ae41540238345250a06dc06c92990c81036606b803b08cd035e32f80d70166038401d829281af00ec18c900c81972b6c7b540b3807600548388015063240a400a86788077053c9278015016600ec29f8015068a4a3c9428017036e4a6432140b3a49e02ca062d20902e21f52059d2b5002a0c64259900e813f0da415f82c9002a4a3c942818b2462175c0bd85b3005e09041b38117253e097411082bb072a09f426b80d70086158a036c6551c9100ee95a924f002a127c7464015802a132496a80150ce20c8401d86670b9a132420383590c1200541f5803b123e0da408c86710cce0fbc05380010992255c36b80870236156c21d83a3021e1d3c036818307821a7c1a3406d8d12059c122810480cb1464145914c80c7003c7b940498472082c06c913e802b02ec00a80710092018c79f8f4900ca3d2c0388f3f1e2601b41838f3a80cb186c04c406380c60054038804900ca01b40078ff91f1e3ff4183900880cb0cbc007860300760d64252924306b61024800831323e64012024c0150092027c03280c500760d64252807108820d1405982fb1f1a3c8c7c482890d750316007806480db15b401d40658092027c00a807100c60fec0328f111e5a3cd435d8f3880cb01c401d835901be3e7c82890310a3201949a883c300da479a032c0712062019480b409f80c600540248071013e032c01d8441068a003c06282fb1eb23e341838f22818b08dc8a1844e813f032c01d8071013e3ca495a8f2c813f01c406f8f9f202e4144818851900cb47740624049802a018c032809f00760d64252800f01663c8c7c4933900923b4a059c23722620a141bc409f8076180c1ac84a524860d6c204809f1e6e3cc48f98f34813f00ec1cb809f1f3e02cc80b40c58c7637d204fc07106b2129430d809f013240aa04fc239041e2dbc1428f9c80cb0c4c00ac06500c6340c032801500c60a3404f80c51e923d0c7a385d922a606a4920821109464bca062c063002a0194007809f813e4de47fe4065802a019407580c5219e3fba062c00f018903ae00a806500f2003c3468f2280f317640e182370221019600a806300ca163a036c3ad12e5019600a806300ca037c036406580ca01b68678f9e80cb032c01d814b00ca08e4999820b1f3a085c76b401580c600540368f271e763d1478990fd05163d2c339817501d63cfa036c01500da018c611406d801e018c00a803b1f1e401c7fc900100da401436a80792012115435884571ff901e60ba8ffd00f24dbc772407982ea3ff4339803b014e191c24a8de880db00540318ff900da149c7fe401580c601e400a8f331f0a03168a18f1e802b01e403180151e46197c79b401580c6005411b80c52286070c1bc84a50d4a04467ef92e8818b070c2eb91530d024ba200ac03b00ba0d147888c81190a0a140d3820f09f607140de822d041a0a8c00a87bc80f3018c03c84230816003c88f8f9a80f301e403180c5001e054401d904d1f3e057c99c8ef5014e0d8a062c00f022219cc8268f9f2672031477a4111801e08e40ba8673007611040bc933304163e7409c8f99042e47ec2cc84a50c8e11840888dd682f34ccc7c84175807600b41fe852d047901e6031807902a201b4007815fa0a23e7c8188289241214640bc839082a3003c06fc23926661f547d0407980f2003c1489016816700ec1908085221215146fa4079801e01e2045c19702c901e6036933302a101b6336803b005a0ff40f584070b82131419b8521090a0e942ae869a80c701b403182d300f2064c36d855e80f3018c01d85cf0abe4c1c16a86ef0165018e031803b0b2601e401683fd03d6101c1aa85c10b8e129426283370a420e9414c82670aba1a6c04290b71eaa022c82d40798076164c031807920ea4ad482d408ba16647ec85a40798076164c031807906323c7a03cc03b0b26018c03c808b21c63fbc85b90f508e62f2428c83d523ba47441aa8e23098a00a431f408b8076164c0318079011502ce0e78248811708e499987d51fe101e601d859300f20c647f740798632026409c406380c601b604f806d0075018e031808b1e26018c03c808b08c9018e0458079032a02cc7d98fb11f56018c1ec817f0452109c98040b380f2022c01d82c7016617947fb40b3827200ec190931507fe021488486e5030901e60458551016601e40af828d1e423c4c78e841d1d8501e6059861b011601e409c92b51e2902ce045855101be057c0ba824d01663eac0bf935c82eb0a3430d824d016605fc1ad82f702ea4c047f4417584724c0493a8fe681bf022c06f861b00f200ec19081391f46021488486e51bb1037e04580df00760c847e08085221237940abc1af2515037e2a8867302ae05d406f808500760c840e4417584723efc13f9275094a3b6c05382ae82af08e4105821123f1022e199829f06ba055c14683191e923d0c7a3808b07b205d4126435d86660a7c18c86831e7d0a46339803b010a0a42199c03b058f141c0f5429f80760a7c036c2c700ca0dc40aa806d05490a7e14f831920f2417c0b086e51c090a7e32b829f2666) (ReplayFast.packedGroup 6 0xf1c00a80d70026002c2a08dba81af00e404880a701a6005412980d68323458c0c840918122004c01c8253014e05640bc844d0072029c00a832504a6002c0c8d1091d11056600a85d302f21134704933702b105e60078178821b029c24685768123024421080388123004c01c80150cc6024401c8015014e0c94005921f048a3f247e5859f08fd02460488039014e0054339810d26ae418a086c015243e04320bcc0151eb904361178fca812300e400a810c8073024401c80ab02f20636007800b0a3a0d8c73e4179812200e4009811380764192048c113012200e40238179008e002c09dc03b01c601c46db84b91d01044e08980910072004c9408fa4826f003474041138226024402383630072187a089c0390545035e0058de0816b4154038905a812300e4129866480db39dc18d8574807300e4021803900da024406b80b5010a191c30e83b881af024401c80d7010a038e30e803a81af01b401c825321460da4089409180da00e404880b5010a05e4048806d00163acc8a18e58816b094c85791431f710246036803904a602d4042825506c6024471084b921b102d68518e0b0c0e07ac06b409588da475c252922b0bd63562048c66f0642180c9218409028a06fc2fc406d8072024404a800f010a0d8c036800b1c96450c71c406d801e02141b1860706421d6c005806c812b0244303803903d6094c2974091807600e2034c0bd02c9015604a803f8cde176a01cc0130072175c14c4039802600e402a8069007e12b4865403f807e08dc8a1913104ea3f247e6846d0daa455c69a867f0a021c6201fc047007e024430e90c081234a047e7406984a6425c84c909d213e14147a640558026038c01c813b0c061d3427f81fb031a00a403490b9076244941c6850107aa02441a781370e4e02d402a4069808e081c034418d831a42e499b8e14831b06440c693371c3507ee01c84ff04a6425499b8e0900d21714101418d88da07ea09dc01301c6094c09d92ff0cee16e209dc18d0072004c071810d0276431c85c8271218904ee08680470276081e2e2910882770434353800f243e04ea0c6c2530026038c0c682070cee0a52103d09b097238220c6c2530072004c14a800f02b2064410383b3031a0cc2103ce1704e238620c8d0bf0266384a09dc2451f96070c09d4159a132425484d859f1c1101a63a6866f00d209d40c840e3802600e4129816b01c60c8c15d874d028a0a4c0ac802b054e081c25082f504d246e215dc01300163a743468e548527002c74f8e9b1d1204cc6dd42718762070c97a42698f1a107a0acc1d7097a05620cdc74d0cde154c32483f3081e16041d14191841a083c108822902ce09c42db4115873a1c7201fd0d51c3a04cc86540398072067434c40398336174c12982bb0c060a3401f8323005a045420180390b9a149438783610c92197432d81d507a6017c05e86b4807f0aec009803f0322094c15d8013007e186c1348293046e082c10880728527430486a85551f9d09a684a8099213d00fe2e9866f0e9a01a413a8293007e0bd48c186cb0be6347a034c74d0cde180c66681ef02d100fe0cd85d305b201a4134803f02c90aee0099195045f4e5c8a9413b998a3f34660846d23ae455c1178d590a0604ea086c25325fd038e12980e3002604340058e9b24aa3a22071c01301c50abe2fd86530bfd0aae97a822f07121372129c14f0026094c33142a98076418a151c01304bd0a7e248892284a7053c12941cb8056072a14cc00f243e3c5a14ad0c7097238520e5c60703950a4e17f822100d10a4690f82a8851b004c12b427f8026099e01d848a84bb004c70f4245848a418a129c5d901bb003c90f80dc80f3398403c8e5c809706741c0804a849b003c7bc4245a43e04e211ed08120e23ea414583f1175508b600990c28447004c85f421d8bb20a520afc5d702bd043e014810e835b13a40d64069833601a206dc01501b5066e0cd821c840b118c0e942018a26094a0fdc4470932129416241e7864a19b44b441cf864a0514301852d05f2073c3438090839f1d3433981cf08bd074e14280f9071608320a4c4830a5a138c2d58148839f02442ac85ee839317542449158838b021430e41bd80e200ea0d3c23b2135065e73e80471ced06560048dba81fb0ecc07e419388ea124c1854191a17205dc865418d8d823d320c1c1d30c62100c30283a109ce0ce20bcc363007500962348767032200943d484f5062d05d604b84d682e341f482b85111bfd057e11186a282ab17d406941518d3a055209fc3fd07b904ce2368540823706bc9734119835e018208bc5d50cda05ba088c7210c29042e1f4860c820b181401582a7027e0dec18640eb88da0f8a021c3870085038694c8dfe8077010c01d8138807b042c01e4043829e010a061c6eb046a002c3ea8eb481670dc4061848f004210e4052831104020d4c518404381661b9402140df844a07ea021c3210166021401d849d00850366062800b1d2d035e18d8e8c8167010c01d868e8087010c01d851e813f144c8ee4043a51e00ec021851f0076027c95a8393002e017436d83211f7612ec2cf8fbc813f4ad401d86db1ca63eec1529285013e06dc1fa8fbc8087010c05992b5002e191c06b40b3a56a005c323803b250a06dc94c8dda8087010c01d82e30165035e9ac8015202e05dc35f838e8167)) (q (ReplayFast.packedGroup 6 0xff47b181c303423da204dc01300ce01e406580150136072c33e409b8196019c03c8013002a026c84e82772255026e00a80390522015e02b915880cf004c05580670136032c19381c502f1019e04d80cb0072019c26080130ad2021400580f986c604ea033c09b002a004c6fd906b077a019a04dc0cb0072026c07c905d20ae0ab4223800b094a39dc20383da81f3032c07c802b013600e41e2915903fa0274052855b00b206a400980ad02fd03e604d80cb070e03e46fc81af0026454c05a905281f300e406580270371026e00a80f907b6032c00a803922b20a8c02bc47d053a0f141b6812f07ae026c02b40f9802a0f6c06580f9002a004c6fd82b70fad032e13f81430072056406585c5002e176401d910903f6004c0df80170b8a064484b909d1e0e09d413b821708e2086a0fdc039001607ea065c03b01ba032a100cf6303860aaa029c02900a5032e0ac80390076004c83580cb1df505660a18039064a005410080172212056419280172212176400a803903f60034835905326de3bea100c0ab002a03720fdce771c5a4dbc741417fa2a641a20a1c03b0371044e0ce85d302ea044a064c17f019103fe07f8629028507ae166833082030e648cd80a5867e46f41a1406f82020f02013c5d909d20dc40a892f300de0d0427c80270149035e1db80d68123024413141ad8bb206b20dfc00b1d3e3a649b78e2e81170a2c28c844512e5017e02f80bd011506e603c863682f3414c832804700160d8c73c4131833a11ec9c1407b8c0e0ff409887930a0214ac03d938b089505261a191ad06fe051a089c19d270601cc2df80d90ede09ac21540c5833a023e047938280f301e4062803b002e01c42e081eb002a176401c800b022606bc6de8db909be36ba089d15309f6044a062c0790bae005c01c80c506c60562062c0790bb200e4062814882b3004c0058e551c5e4ce474f41498cbe004c09c8fb51dba495c7e340c5818a176400b85c3002605e40ac8e1f092a428203cc14901ba00ec06d815100e206e40058237223e01e20dcc401050a002c3eb8dbe835b06749c183810b7e1dbc011418d9f9e05147e5414d8026003c01c8eca829303740a68149007200ec0f880150016063422180a906c506360a58e52829b052400780c51eb5052606e803b010a01c41b1800b243e36cc25c811386c63972086c00f018a3da207ec211041103e609381530ce6049c0a482f88197419483182c31f49030e1fe81ad06c5018630280c2807300e4009825300c2005497f4039807202ac03040b9802a0a8a031c0b9041500e603080a7002a0c9401c80cb2212018a076d3471c8d032e01c80cb01da170c03080a7002a004c0bc83b1092a387c4b98ddc81db004c03080eb802a0a6206cc1650b7e1dbc00f40cb807201840538363002a018e00982b715b6018a061c325080902ae00a8636808b12345ae8699084a04343368045057a1daa048c5a50af2132a030c0910406024403080ab031a032c0308091007202141b180c281a7487c1cf40cb8bee024604882530cca0244030803904a6036434e8095801e487c78a409180c20244023836305350246023806106c600e4041c00f00c7002c0628e4c80c3018401c809516ba06a4129806320e2415c84183b104264492031c061007202545ae85d70352487c0a681a480c300e404a8b5d00c606a4129800b00c202440d283ff07624a040418fb28123094c82a82071cf5018601c8b5d0352175c1298091008e018490f80e3092d02465ae81a90bae018490f8fc280c7024403182530196034c6ff9057076625cc7d440d3812a2d740d48061019700e4126809180c602545ae81a90122144c0658061007647740098dfa8197024404a8b5d0352094c030803b07b5024604a806300720244023803b04ba2d740d4822501f90246009809080c702545ae81a90226018a04ac03901a603ac04a80cb002e171401880ab01da08f400b85c5050e10dc3ea92090ad608c411581b90a3203e43fc870481db420c7f1828522c6442475a40cba0e2437414380ca812b03ac06980ed037e005c2e28031007209ec04a92811fe902562aa833b012a35247e841bf81da00e4075801704a617a41ff81a5071e184438290610bd23f0c102844881db00e407580ed21ce41dc3ea82350add03b601c80eb01a603b400b846d03f61eec09c40ed8072094c82a90a5037e429a075c0ed01d608f410040ed84020a1c90e40eb81d6080413d80eb01a6085407683bb04450856075820101a606fc26682078776187a100c2010072420c90f8fe2840303ac031803924aa003c7c541fb81c608b2031c03900c506fe29e8138836708840d9816881d703ac0df820304a600e4289808303f60802101c25309650806182905c83f70ffc5d541bf8072094c16e40eb84a600e485380eb02d206a4089c7b1027103ae10883ec81af08541c740d381ae004c069803b20d5034e00980d701a6044c15480eb007637ea06bc0d30072004c0df80d7018a43ba06bc03903f6035c1d98083007200ec86b41fb807642fa0dfc0d3002606fc01c80c5007643320dfc03908da099c07586a90076387a06bc0c51c49034e129801301a600ec82940d38026094c069803b2139034e12980d30076425a069c091050e0804129803b2129024612980390076428201cc039014e024417c846301a6) (q (ReplayFast.packedGroup 6 0x44c2da840c80bf017c07c805f012e014c07a85cb0642000c19181d505ce018c03f86d1033a136403b92ac814b10bc207405f813600e403a857e80a7171401c832501360c7c05280bd00be047402981690442075c13e86fd10b6218c0cf885881330c9418f85cb0b920c8c38e809910ca21bc434886706520ffa04cc71d05f9014e2e280bd00be014c0b4407f812e1714001911d00fe026417281b300bd04762e280bd0b76017a046c3250642134c0d5883710be079404682cb0bda1dea04cc09b0006025c88e807f05ca02640ec411580224072089c097064a026c2e5832100061724191911d00fa13642c484cf01f20ba416d85310356043638e82fd10e50406080901b07ce4082080c3e907c240b207cc3250b960c8400180970ae601f407a82e90851014e15c805281eb000c16f82e100f9032e807901d06be40d204dc5c5251d01d6004800f004d00ae0c585df253d009e0158e67004e39ac1d8838d065a0f541ad834906aa39a2015c02704b603e47344027804e393c0158db5035e13ec732402781ea399c04d832704b639a403a836f004e032c2d88072804f0dbc33a802680eb499c07c84e907f201d40dd40f99cd6026c1608e6c81eb0c8c04d860b1cd903ce01c809b063203b40578e871cf60a2c079802b0fae36da079c01301a6026a076c0af01da022c74340ed80720c6404d40cb8506397c18c8e8280cf4c64033830d098e0ed204dc015013502be01c801501364a3c2ec8017015e0f1c06585d9002e02bc1e385d3002238fc00880ed1c85032e33980151d124d5c74c40afa50a175c00b85c10ce6032c17981f301e607740ad81f7054a4a7c00f80af05f200ba079c2e705b20452065c18b002e48c433981df0a72032c02640eb802e175c05640e58316059a034c26b04de059a02ac365073601a40cd81cd01ca062402a40e586ca0e6c0348297007f1d34337803f017a058c0908ccc80d3175c1f2811f00d10376008902280f7004403d40838076020a027c04f09ad034e152928e81974a3c94281d10bae062c0bd80d104424a7c15881ef0491031600a8082817f016481340b9801a096a059cf2b00763cac05980711e6602e479c81cb0296372408d8e3a81673cac05f80c501663cd2062cf291e5a00547978047026618746e440bf870e00ec79540b99e560a1c01d87d706de3722059c5d70b2d02b62968673002a118417c84ed09aa168c2d540ab80f2026e12d8e6880f3003403c40638b960c0416f82e505ce018c03f85b70da21bb41d54099862207d40ba4095802a010c814408389ca406a03dce6900f30024795405980223ce202bc00d204500e604a80bb00b20c8c02b862d0072020c03d403980ae016401c807907fa025c052911d05ca04d203cc07900f715f404d8637002a01ec0058197027501ee31b801500720164038809b070e02641dd905f016a415c0e1815d00f603ca052c06d0bae02f4374805e8137016401c809b00260dbc833409b807201641b7805900ae175c01c915908c6072404c80bf03fa026c0e1801320da1adc837409ba11e41fc24d90688133016401c8057012a02642eb80db0c3a0214297409980560ff404b86d70101025631b807980ae175c06e403980b206e40388095007201e46e184b91e05025603c80590372025404c800b0136021407c409b80b20e1c25c80b48133016400a8df91bfe04fc1a8409580ae175c02c8073960e4bcc0a880b280b300ec0a6803b00b1018e16f82d680b3194402b809500b24dd431b8039002601cc06282110016044c0314059812a015c02c866b0c06175c21081b926ea18dc0099383033a01cc0d481b1017a1d4c27d81a504ea05cc38a872f0d2217fc1c18279025205dc7e74095802602540dc80390042095a04ac0950372016400980990b7213cc02b85d7001e080204ac05700b206e40098039012a095a04cc16b00ae02642eb8489235a4c641e48561056619ac036837f01ca021c2c08583098e1a6c2c2824b0e62188402f870d05d643fc0ed40998c36026402b860309ee18f204ac097068200a42eb80952632122415982650792021c2c283f680b3004c086801320de026c832851300ae175c26e925700b1026e00981b900ae00e412f806d02ea0674336906f0bae00a404b802103263e9498c82b30a3203c4309815f0239008604b862b0c6a008204ac0290152488a036c199043d012e0ce807307021aac0254067877e08640a440598086414a01bc015235a0d0c3458435125e0f441ba803680af032c02b801700b2187403c405980ae005c065861d00ae005c065836300b200e403384c10026002c09d856880cf015c00b80cb06c602e202cc5d900d9015e0658067012a01e402b809b0c39015e009809500f2019c0658057007200ac0078ec9078a072c02c409b808e034a02bc039001e487c0058e2900ae3b2204ac06700723c1404a8ef900263bec00a80851dfe04cc6e1864701e9025603380390196004c77d80711e06070c94c836f1b85019e065806700f2025400980390016029430380eb001e487c04d81ed03d63962052c00b001e0294724821705de0832052d21f001e026e1dd8f16812b032c04d806700f2072c04a409b8196019c03c8013013602540158039078a01668ac81fd013a02941b581010b5e156c0978059035202b40fe800f015502b605684148157) (ReplayFast.packedGroup 6 0x74335901880970294167804900c601d4010850500ae001400b803b0b7a01ca024c017251e012400280a5009601d402380172022036c821404980920014052804b00ea011c1679011208a00ec000c00500ea110400b80010c0e02a404e829f069a1742024c2cf014a012c03a8021096a2f147cc4005809602940538005059e407a00ec02100ea12d40318017088e118c024400580d2018c03a8021003a141411c84b501aa00140538017227e111c10586d308c6084405f80c921a101a600e80d5010a001405380630042434c05f82110639007604280a5014e005c00e928f204d007600280a5014e005c00e928f2041007605280a7002e00749479024803b018c06a80bf0422082c114864d0cde031c33780a5014e012c03a8441002e07c4049808300de007403440c780ea035422080c70bce024a06ac0a5014e01d4023801701a74a3c80540c98cd61a82042c2cf0109022e03180fd017d0216052808b010a015a05fc017017d022e03a8441014e0294023900b003a02a2002c0a5014e0b3c0029027014e029403a80472016018c10e808303fa04646f64005814e029403a8047059e402c0318021002e00140a2930500ae14148124085814a029c03a80630a7a3e4a025c04b004200441b280a500ea011c05d900a80c701d42208063002e0294947808a80c7029c052808507523fec04185bd00e237a480181af02a2018a042c017251e02940218ffa80eb008400780750042004404240c7802e08fa042c015010a0b3c7fd40959f9e0cd47e64085859e005400b921f1f2501d601082cf014a031c0428095201e054403a40c7859e029408a8020817f05a40b381a9019102ce90f8fc68127005c04940a780220082052c00f0041024e27880ff0d9902360a5808d2031013e7d2927320c5008605f803900420b3c7944021812600840278f188127008404980391e220d949a38f1c812702cc78b8021814a02fc79d80470162024c0068e3d0042105c7a24021817e3cec02380b101260d940278f3f001a38f47a080a7002a0f7c1c683b30042372a05fc0bf0752024a05fc039014a0ea478840b3809e00ea04fc0b31e4d024e01c8f26809f0b3c01c858b017e027c00b804f018e024c79240c7808e18cc2d0404f813e3c4c01c8f11002e0a1c027409f813e0b3c05f80470162030e01c80b2817f0b3c01c8f2881633d0400a8f3c813f004c04f80a51e4d027e00b800106ca027c02380a51e823d0c56c9287075a06a409587b11e95029600b921e813f005c90f8f3a81334804021900a811b3fe402180830a2e0a2407d812300e22e140db851b0381011637c808d2046011480e8097a50246d2046c5190b19022e7ff80471ff1021e76280870dca3702043c0850c8e01d203fc01100fd0206099805680ff00e47624067802a017e01c83a91ff5013e106821101c9006e045909080334c6400d80190ac200541d6803901a6017c4b9845a80374c6400c86f9003619b42ea84890d0a13bc0a384c701e245b434d401b8baa12241da834300ce12242ea866d076a140400c8561009e006c0698082803704e400d862e809f12242ea834326760ed200cc0190ac2034a00cc039003200de00a80be8033175408b9319003200dc943818b07ca013a01bc039003202bc00a8078803312242ea91ad06fa0dfc0438561002a006426a80370b0a160487f40678732079a01bc1530baa1224093803680370a24195401982a6061c1bf85d506fa019c2b08015063e051404384c7081a11ac040801900360362018cf97006225ca03ec0391ff501de301864480d33ba492b8d872015015e02b90470a1a408c038808300d24ad480a40698a1a408c02b904706e2490c084405780d2015c03b808300fa009c0e39015002a40e4023861d253237ca03ed015002a19dc81c4077808601a202bcf3500ae143481185d900ee020c0a5807480ef005481c86b900f9015e02b806d2071015e02b8027209e01dc041807f202a011c04f84111be60f7c323902280ff01dc041821d209d01de03b8057004e3cd403f80c301b901fe33b901480ef41348278f350aca401202bc057209e01fc03b9015008e4b9c0d7861d1be501de827804b00ee01fe0fc808280fb036c8264077a082071c8d892e707d201dc1b7902280af40e400a805680ef06bc6f9406d802a01a6286902280c74b9c013405f8baa139480d801501b64bcc814903108c61524796404b8bb2012a001c00322110176001800680a7014c5278a4d0bba28da029c053177a17845ba40538bc64612018c3b12051000e2e2831f064a026c01c8003060209440cc806926ee1a7c036868908a209f437e826d0162216c41e885710e2078c27581810f4e486c03a80e8800700e4192809b06421724191805300be134c0d58003004e00c408382e500ba07842c480a480bb0c842e4832310da19240804031864a026c01c857f0006009c190805f09a606ac4278125063e0c8c7c881391a923e4a001c321064a026c01c805f0356134c02985cb0b920c8c01881d505ce0b6403f80030af60432001c321064a026c01c805f0356134c2bf809700a603d442f803105ca213c06a883f03aa01fc19184d905b20b9c001840d0b6a129c21680ef021e031c29880988063025c02980f500ba0c84192809b0072017c0d584d300060c8c018911d00fa217409e808d0c36)))) (q (q (ReplayFast.packedGroup 6 0x454470d9355000100be0058033007200bc099928f00ad00ce00c83b7035e002c33a802f24ae4a0406b803d0c3100be01c80d28043118c000400b8032001402f85d9016600e495c83a91f25002600280090006153a004c019005e0ea4004803324ae42741618fb4801300cc0058009006a00fc0108f06807f00847da851525fa118c0464021a502008201ad0530762013a010c6971f6900262ec80090b4e3e92004c0210bb20c7c0048033043a4ae47e68e551fa23f2411d818d0a0a3c5a019c5d7251e00be0028039203a002c04180971f250026005803906ca002200dc18b0d31006601c800b0542020a00ad29304524a140db80188017002c00a800500c64a3c2eb9285252606dc11480191bf6414c832813320d500561d4800b80f2002a009c5d7000100260028f93203a025c0414005800a0024063400f850e0a2c7c740098072003c00180051bd2016403e4005802619c49498241003601340028009005e0d9c0608091048600541d4928f0316018c18b818f0b8200fc019401b80264a4c120824300120014015822101a1002600284170012016400880648013003c004401382c20092002c0450036003c009803505aa016400240138026011201ac035033a006a01ac0350036011401c85d3064a059c0b285bf04c2012c0478247060601840da404b806a092c00d85d3006a059c022800f007201b40b28211064a19c402c8de91f1e0abc07b8073010a118c35780370a5a0124006807b01d90116022803586ca006e00d8035001e019a01ac01b001e00d4192807b001302b42208009016100d6007801b002a414c6fd9069056a419a00dc055006a006c02583a9001e39dc0859058806b01541d4801b00960c9403d8035001e41646fc9061035e055482a9393049d00d600d804b00f2003c82a80351f45006e045806f001e04dc03c8fad20ea006c2b8817d1e05022e037808b001e380a045c021001e04da037c4790097003c025406180f602e2025c06100964214192807b1cfe018c11d907280c30164025800f1c01012e03080590096003c01c8de88097018402c806f268e03340258185062901be0068e031b6e01e41878dfc80cb003c6e5406180c2003403180f31cba0c3c09c4061864a01ea02cc15700ab003c26d404b82aa0352022c00f00f9001600680051bd100ce2d6853500b100be04580a4801f024c007402583164a140bd816d1a45006610582110df5003e0078079002a0064012819500c10096031800f801e00640178015004a0ea4704402580660c94007807b005e005494785d91d1200940d34033802a01841928032805f00bc00c8015001e0c646ee402f805e00640078061002a0c9403d818b06ca001c22984ab00de011485e8e9921760d2c0e3864d050a04944df828f13d9011600a832500f601140578e55060e3a8a022c00900c100ce03d864e805f003c1938325000e105c0178025801e062c0bd8229251e170420b80a500c200540128055056e083a012c18b02f64a141b28d230632009404a8edc8033055c007c015001e0c94005802d000d003e00a8093001e020c0258f93002a37b400c8673006e01940228ee8803300546f680190192402a00cc01500321764054803300ae3ba423180b68097018400a80030095003e007806081270044030c0610cda175c0678015018603147b18f5d0c0a0c942e64061802a030c06780c51ec63d7404980611ece02747b487d5041208dc10880e5013d024e0678015018603147b18f5d0072024c04f85e51ed1035600680ae8127024c07540cf818600540628f5d00f2018c720811b1b9d031606180c5019e003401c8e43004e38fc03183651b62144472340cf818a00e42ec800d251e009a062c0c300f204e414282d1042206940d48039253e0312061c0d5251e035406780c30ba64d1c1878f7b001a105c72340d5819e00e406180d50ba64d1c79840d580721642067c0cf0072163c79440cf875207a2061c0c3002a0c6478b40cd863204e2064c01501b1029601c80c9019a032420b80c9019e004400c80391e5219b400180a51b91033e06480390cda006400a80cf01aa402c00180d9814a37b206ac4170191033e0648039019b105c04140c98bae4a3c063c0150017002c139407d802a01f205fd06102224172056c0151cf101be25482ed00dd02a62ec816e814f018c6f740018002037a052c0010929027600080ac8123000404840938002073a046c00103a500960008024811700040824089800207fa042c0010b3500ce0008032809b0004026407b8002442203cc00106c5000e000800280eb0004066407380021172037c00108c101a600080ce800f00040034059800216b422f846109020eba01bc037003b40f400e808300b2409c2ca8fa080b30074034903c803b0164813800100e2412c00e8df706c6046c013401d80ba0072034c083249e3e82031c0010c39017600080e280970a3403d400b801601e2024c0390105011e0578418805306742e985fd0cba04c2010c001234500768138017801a00160028029004d001602e8001800a00ec0318001014a01d402382cf1f220a14002801d202e008400b807103e2023402880270382076c0a080888003005c00280db000a00ec00e80a5059e01240028071000241240459050803b0294167804900c601d4010850500ae08e4023804b0faa) (q (ReplayFast.packedGroup 5 0x1e40de928525260bcc0db91bf04524a7c108800504160382009c00d00ba0002006c00d000a0d94001801502e10036002800d002a39f2004c00f0026001400d80150042002482e8fa325fa08cc8bc8433163a0f549c380008043001400a90568027003c00480130042001499f4013801e00241c380130076062c04d8007250a4a4c0008241001a005426b806b1ced004e0078009002612c4010c0430001004e0078009070e004c01d800100120e1c04d802500f600340234013801e00241c3801300323d6a009c00f226a0026948801306ca415479d9059001202d4031864d1bf206bc97380bf029639da009c0131e9e006601d80088027004c03881830002002429b4013863204e47de80791ca6071c94c80631bb5003e0078013009200e40318deb035e068c03c81c10a120062009c0390132003e0078031000a00e400e8049005200b400980350042487a01ac607007207ac2a08dd6802700e4231846f08da015c2eb921f00c600e40098ed6805b012401c8029005a00862eb805708da1964010402d864600e40318007005a009c006800100e200d408d8d02806b00e46f4921f1bad00c6014803124ae00e4043807f000100c6002800f005200e400e925500ae2d740d48039034606dc94083b12456185c96e83d50c9601dc7cd4029806200e4041803b000a00e400080351bde0ecc362930f06b6032c0149036806b000400bc039002d00c6002803900f21a4a00cc0710001003e007800500723ffc00280390062012400c8eed0412085c02b85d70067487c7cb40198032001401c8fff050e118c37c8f9700a2487c12c85d30bae084402b806900ea1c8433d80e702062d7a00cc00500721504053400f8062012401c80190066000400787bb0efa3c42007c019007211b402b8b5d0352003c0d24033807201c403c802700660a1c104859d04223e6c3dd8089178900ce01c8079004e01c401a805708da1eec01e8063006500f601c807100f2009c040803596ba06a49738d02806700e46eb40198032001401c846f0dee175c01c8ee5243e3b5a018c00504f60e1c01c8030805f372c0998f4680430a0400040198502151c0004011801a0002005c0db000100260088001800a00240058019000241946fd9053005e495c09985411df60084835402f800200246fd80190b82170c01940018032002c0048039005e00042e085c3006600546f64033835e0edc06b87d7253246ec8f08617071e09d40db92dd07aa1c7c32585010c8a1c6c869402f800a00246af8d5b1c2a425c0d783b70a82449491581a5065a035c29d8567050a106c2709170800300640058009005e382492b83b11b8a) (ReplayFast.packedGroup 3 0x1e00780090026000c0038311061206d43b440078026003404d800703164a1403584d680270014006809b000e062c9488013250a4a4c11482df0482135c0fb81dd037a000400a80630056084410584c100521df430740158d2a0bc42da812c802700940029291001a0d9413e818b00ba000400988ef0046040c05180a12372005426080531e02152c83e40138136001c00980412526089c94f401383160d9400f84fd070a0e9c2d79285252611a416f80bd253e153402d400d802a004c00680210036006401740299c7a352479f4021801a062c02e869900021964287401380c601e40ab8376801b003400080130076))) (q (ReplayFast.packedGroup 2 0x874024400d800e0ea400b4003801a001c00181ac801b00e400383a9004e02ec0084005800a00e400383a9001a4d6a007c0070bb2002406d8039000e0ea403c80aa80130024000800d829e001a004c007075200e405c8005001200e41d4807900924ae410e8f9f02ee0072004c0050bb200e41d480331ffd) (q (ReplayFast.packedGroup 1 0xe00280070752003c02485950016000c00383a9001e012401c8f991bae167c7cd400d802200da005c0070bb20024006800a8023001c1d48005001e) (ReplayFast.packedGroup 0 0x70bb2002406d8001000e0ea42ec803900120c7c00181450019)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38233 : (runProg 6 (evenMask 217) (s38233,get4 s38233 0) p38233).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1.H3 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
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
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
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
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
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
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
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
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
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
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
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
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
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
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 10] [15] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 12] [15] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6241 := (m.poolC false [10, 18] [15] 0 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6243 := (m.poolC false [10, 18] [63] 0 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6257 := (m.poolC false [10, 34] [15] 0 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6261 := (m.poolC false [10, 36] [15] 0 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6277 := (m.poolC false [10, 54] [15] 0 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6309 := (m.poolC false [12, 33] [15] 0 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6311 := (m.poolC false [12, 33] [63] 0 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6325 := (m.poolC false [12, 51] [15] 0 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6327 := (m.poolC false [12, 51] [63] 0 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 51] [63] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6437 := (m.poolC false [18, 57] [15] 0 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6505 := (m.poolC false [24, 40] [15] 0 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6507 := (m.poolC false [24, 40] [63] 0 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6517 := (m.poolC false [24, 54] [15] 0 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 54] [15] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 54] [63] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 57] [15] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6617 := (m.poolC false [36, 57] [15] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6689 := (m.poolC false [54, 57] [15] 0 0 (by decide))
  have Z6691 := (m.poolC false [54, 57] [63] 0 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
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
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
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
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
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
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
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
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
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
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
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
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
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
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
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
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h21 h50 h51 h54 h57 h66 h68 h75 h77 h82 h85 h89 h115 h118
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u4 := (R u68 Z141 68)
  have u18 := (R u82 Z883 82)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u54 (R u49 (R u21 Z2688 21) 49) 54)
  have u81 := (R u113 (R u82 (R u65 Z866 65) 82) 113)
  have u177 := (R (R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53) u57 57)
  have u193 := (R u177 Z3765 177)
  have u195 := (R u177 Z3767 177)
  have u197 := (R u177 Z3769 177)
  have u199 := (R u177 Z3771 177)
  have u200 := (R u199 Z3823 199)
  have u186 := (R Z3847 u200 200)
  have u198 := (R u197 Z3854 197)
  have u187 := (R Z3855 u200 200)
  have u194 := (R u193 Z3866 193)
  have u196 := (R u195 Z3868 195)
  have u189 := (R Z3869 u198 198)
  have u134 := (R Z3372 u194 194)
  have u138 := (R Z3412 u194 194)
  have u141 := (R Z3445 u198 198)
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
  have good : Claims4 f s38233 := ⟨⟨⟨⟨⟨⟨(R u65 Z28 65),Z3829,(R Z7582 u89 89),(R u65 Z28 65)⟩,⟨(R u96 Z1244 96),Z5288,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2018,Z6029,Z2018,Z2018⟩,⟨(R Z2679 u115 115),(R Z6986 u89 89),(R Z2679 u115 115),(R Z2679 u115 115)⟩⟩,⟨⟨(R Z349 u67 67),Z4743,(R Z7715 u89 89),(R Z349 u67 67)⟩,⟨(R u21 Z1481 21),Z5472,(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨Z2166,(R Z6241 u75 75),Z2166,Z2166⟩,⟨(R (R (R Z2968 u50 50) u57 57) u186 186),(R Z7124 u89 89),(R (R (R Z2968 u50 50) u57 57) u186 186),(R (R (R Z2968 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z677,Z4920,Z677,Z677⟩,⟨(R u96 Z1644 96),Z5643,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2295,Z6428,Z2295,Z2295⟩,⟨Z3121,(R Z7242 u89 89),Z3121,Z3121⟩⟩,⟨⟨(R (R Z1010 u4 4) u18 18),Z5144,(R (R Z1010 u4 4) u18 18),(R (R Z1010 u4 4) u18 18)⟩,⟨(R u68 Z1860 68),Z5786,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u112 Z2432 112),Z6628,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3395,(R Z7387 u75 75),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u68 (R (R Z189 u66 66) u67 67) 68),Z3878,Z7601,(R u68 (R (R Z189 u66 66) u67 67) 68)⟩,⟨(R u82 Z1350 82),Z5359,(R u82 Z1350 82),(R u82 Z1350 82)⟩,⟨(R u48 Z2041 48),Z6074,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2797,Z7009,Z2797,Z2797⟩⟩,⟨⟨(R u68 Z391 68),Z4769,Z7740,(R u68 Z391 68)⟩,⟨(R u32 Z1523 32),Z5501,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2187,(R Z6272 u75 75),Z2187,Z2187⟩,⟨Z2996,Z7143,Z2996,Z2996⟩⟩,⟨⟨Z723,Z4996,Z723,Z723⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5700,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2326,(R Z6506 u89 89),Z2326,Z2326⟩,⟨(R u54 Z3163 54),(R (R Z7304 u75 75) u77 77),(R u54 Z3163 54),(R u54 Z3163 54)⟩⟩,⟨⟨(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149),Z5189,(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149),(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149)⟩,⟨Z1912,Z5815,Z1912,Z1912⟩,⟨(R u48 Z2471 48),Z6696,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3467,(R Z7422 u77 77),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z276,Z4124,Z7620,Z276⟩,⟨Z1395,Z5387,Z1395,Z1395⟩,⟨Z2083,Z6130,Z2083,Z2083⟩,⟨(R Z2834 u115 115),(R Z7059 u75 75),(R Z2834 u115 115),(R Z2834 u115 115)⟩⟩,⟨⟨Z492,Z4807,Z7774,Z492⟩,⟨(R u96 Z1561 96),Z5540,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2218,(R Z6313 u77 77),Z2218,Z2218⟩,⟨Z3035,Z7172,Z3035,Z3035⟩⟩,⟨⟨(R (R Z772 u75 75) u77 77),Z5064,(R (R Z772 u75 75) u77 77),(R (R Z772 u75 75) u77 77)⟩,⟨(R Z1762 u66 66),Z5727,(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨(R u48 Z2352 48),Z6543,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3229,(R (R Z7346 u75 75) u89 89),Z3229,Z3229⟩⟩,⟨⟨(R u21 Z1160 21),Z5232,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z1954,Z5849,Z1954,Z1954⟩,⟨(R u113 Z2507 113),Z6904,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3616,(R Z7451 u77 77),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z308,Z4512,(R Z7696 u89 89),Z308⟩,⟨(R u96 Z1440 96),Z5416,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2135,(R Z6172 u75 75),Z2135,Z2135⟩,⟨(R Z2887 u118 118),(R Z7080 u77 77),(R Z2887 u118 118),(R Z2887 u118 118)⟩⟩,⟨⟨(R u3 Z532 3),Z4879,Z7805,(R u3 Z532 3)⟩,⟨(R u96 Z1604 96),Z5581,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2253 48),(R Z6342 u77 77),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3068,(R Z7196 u77 77),Z3068,Z3068⟩⟩,⟨⟨(R u82 Z927 82),Z5103,(R u82 Z927 82),(R u82 Z927 82)⟩,⟨Z1824,Z5751,Z1824,Z1824⟩,⟨(R u112 Z2390 112),Z6576,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7364 u75 75),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R Z1200 u85 85),Z5258,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z1990,Z5868,Z1990,Z1990⟩,⟨Z2647,(R Z6940 u77 77),Z2647,Z2647⟩,⟨Z3719,(R Z7471 u77 77),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z99 1) 3),Z3858,(R Z7587 u89 89),(R u3 (R u1 Z99 1) 3)⟩,⟨(R (R (R Z1275 u9 9) u17 17) u153 153),Z5293,(R (R (R Z1275 u9 9) u17 17) u153 153),(R (R (R Z1275 u9 9) u17 17) u153 153)⟩,⟨Z2022,(R Z6038 u75 75),Z2022,Z2022⟩,⟨(R (R Z2731 u85 85) u118 118),Z6992,(R (R Z2731 u85 85) u118 118),(R (R Z2731 u85 85) u118 118)⟩⟩,⟨⟨Z356,Z4754,(R Z7721 u89 89),Z356⟩,⟨Z1485,Z5478,Z1485,Z1485⟩,⟨Z2170,(R (R Z6250 u75 75) u89 89),Z2170,Z2170⟩,⟨Z2979,Z7128,Z2979,Z2979⟩⟩,⟨⟨Z690,Z4926,Z690,Z690⟩,⟨(R u96 Z1648 96),Z5652,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2306,Z6437,Z2306,Z2306⟩,⟨Z3132,Z7279,Z3132,Z3132⟩⟩,⟨⟨(R u82 Z1017 82),Z5152,(R u82 Z1017 82),(R u82 Z1017 82)⟩,⟨Z1873,Z5794,Z1873,Z1873⟩,⟨(R u112 Z2436 112),Z6640,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3434,(R Z7395 u75 75),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3882,Z7605,(R u65 Z221 65)⟩,⟨Z1360,Z5368,Z1360,Z1360⟩,⟨(R u48 Z2048 48),Z6092,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R (R (R Z2810 u51 51) u53 53) u183 183),(R Z7038 u77 77),(R (R (R Z2810 u51 51) u53 53) u183 183),(R (R (R Z2810 u51 51) u53 53) u183 183)⟩⟩,⟨⟨(R (R (R Z455 u75 75) u77 77) u89 89),Z4775,Z7748,(R (R (R Z455 u75 75) u77 77) u89 89)⟩,⟨(R u32 Z1533 32),Z5506,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2193,(R Z6282 u75 75),Z2193,Z2193⟩,⟨Z3005,Z7149,Z3005,Z3005⟩⟩,⟨⟨Z737,Z5026,Z737,Z737⟩,⟨Z1723,Z5706,Z1723,Z1723⟩,⟨Z2333,(R Z6512 u89 89),Z2333,Z2333⟩,⟨(R u54 Z3175 54),(R Z7322 u75 75),(R u54 Z3175 54),(R u54 Z3175 54)⟩⟩,⟨⟨Z1095,Z5203,Z1095,Z1095⟩,⟨Z1922,Z5827,Z1922,Z1922⟩,⟨(R u112 Z2475 112),Z6708,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3515,(R (R Z7437 u77 77) u89 89),Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z283,Z4200,Z7628,Z283⟩,⟨(R (R Z1409 u75 75) u89 89),Z5394,(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),Z6140,(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,⟨(R Z2839 u115 115),(R Z7065 u75 75),(R Z2839 u115 115),(R Z2839 u115 115)⟩⟩,⟨⟨Z501,Z4843,Z7779,Z501⟩,⟨(R u32 Z1576 32),Z5557,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2229,(R Z6318 u77 77),Z2229,Z2229⟩,⟨(R Z3046 u115 115),(R Z7178 u75 75),(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨Z777,Z5068,Z777,Z777⟩,⟨(R u3 Z1772 3),Z5733,(R u3 Z1772 3),(R u3 Z1772 3)⟩,⟨(R u48 Z2362 48),Z6554,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3235,(R (R Z7351 u75 75) u89 89),Z3235,Z3235⟩⟩,⟨⟨Z1167,Z5238,Z1167,Z1167⟩,⟨Z1963,Z5855,Z1963,Z1963⟩,⟨(R u113 Z2516 113),(R Z6919 u75 75),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3620,(R Z7455 u77 77),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z328,Z4604,(R Z7701 u89 89),Z328⟩,⟨(R u96 Z1450 96),Z5429,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2141,(R Z6190 u89 89),Z2141,Z2141⟩,⟨(R u113 Z2921 113),Z7098,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z590 u4 4),Z4894,Z7819,(R Z590 u4 4)⟩,⟨(R u96 Z1608 96),Z5585,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2260 48),(R Z6406 u89 89),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3078,Z7218,Z3078,Z3078⟩⟩,⟨⟨(R u82 (R (R Z934 u66 66) u81 81) 82),Z5114,(R u82 (R (R Z934 u66 66) u81 81) 82),(R u82 (R (R Z934 u66 66) u81 81) 82)⟩,⟨(R Z1844 u4 4),Z5759,(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨(R u48 Z2404 48),Z6592,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7369 u75 75),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R u32 Z1212 32),Z5262,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1996,Z5872,Z1996,Z1996⟩,⟨(R (R (R Z2651 u50 50) u51 51) u180 180),(R Z6960 u89 89),(R (R (R Z2651 u50 50) u51 51) u180 180),(R (R (R Z2651 u50 50) u51 51) u180 180)⟩,⟨Z3738,(R Z7477 u77 77),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z103 1) 3),Z3862,Z7591,(R u3 (R u1 Z103 1) 3)⟩,⟨Z1307,Z5305,Z1307,Z1307⟩,⟨Z2026,(R Z6044 u77 77),Z2026,Z2026⟩,⟨(R u54 Z2754 54),Z7000,(R u54 Z2754 54),(R u54 Z2754 54)⟩⟩,⟨⟨Z377,Z4759,(R Z7729 u89 89),Z377⟩,⟨(R (R Z1514 u85 85) u89 89),Z5487,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2177,(R Z6257 u75 75),Z2177,Z2177⟩,⟨Z2985,Z7133,Z2985,Z2985⟩⟩,⟨⟨Z714,Z4932,Z714,Z714⟩,⟨(R u96 Z1652 96),Z5669,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2311,Z6448,Z2311,Z2311⟩,⟨Z3150,(R (R Z7294 u75 75) u77 77),Z3150,Z3150⟩⟩,⟨⟨(R u68 Z1023 68),Z5164,(R u68 Z1023 68),(R u68 Z1023 68)⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),Z5803,(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u48 Z2460 48),Z6660,(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3451,(R Z7413 u77 77),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z247,Z3886,Z7610,Z247⟩,⟨Z1371,Z5372,Z1371,Z1371⟩,⟨(R u112 Z2064 112),(R Z6106 u75 75),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2817,Z7045,Z2817,Z2817⟩⟩,⟨⟨Z475,Z4780,Z7753,Z475⟩,⟨(R u96 Z1547 96),Z5526,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2203,(R Z6292 u75 75),Z2203,Z2203⟩,⟨(R (R (R Z3020 u51 51) u57 57) u187 187),Z7155,(R (R (R Z3020 u51 51) u57 57) u187 187),(R (R (R Z3020 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z741,Z5056,Z741,Z741⟩,⟨(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),Z5713,(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R Z2343 u77 77),(R Z6528 u89 89),(R Z2343 u77 77),(R Z2343 u77 77)⟩,⟨Z3191,(R Z7326 u75 75),Z3191,Z3191⟩⟩,⟨⟨(R u82 Z1133 82),Z5218,(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨(R u54 Z1930 54),Z5833,(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨(R u112 Z2479 112),(R Z6885 u75 75),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3564,(R (R Z7442 u77 77) u89 89),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z293,Z4236,Z7632,Z293⟩,⟨Z1413,Z5401,Z1413,Z1413⟩,⟨Z2116,Z6156,Z2116,Z2116⟩,⟨(R u54 Z2844 54),(R (R Z7071 u77 77) u89 89),(R u54 Z2844 54),(R u54 Z2844 54)⟩⟩,⟨⟨(R Z511 u66 66),Z4854,Z7791,(R Z511 u66 66)⟩,⟨(R u32 Z1580 32),Z5563,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R Z2238 u75 75),(R Z6325 u77 77),(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨(R Z3051 u115 115),(R Z7184 u75 75),(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5072,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1796,Z5743,Z1796,Z1796⟩,⟨(R u112 Z2376 112),Z6560,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3251,(R Z7355 u75 75),Z3251,Z3251⟩⟩,⟨⟨Z1192,Z5243,Z1192,Z1192⟩,⟨(R Z1974 u118 118),Z5859,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u113 Z2551 113),(R Z6925 u75 75),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3660,(R Z7460 u77 77),Z3660,Z3660⟩⟩⟩,⟨⟨⟨Z335,Z4664,(R Z7705 u89 89),Z335⟩,⟨(R u96 Z1457 96),Z5455,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2146,Z6208,Z2146,Z2146⟩,⟨(R u113 Z2933 113),Z7104,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z621,Z4900,Z7838,Z621⟩,⟨(R u32 Z1630 32),Z5603,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u112 Z2274 112),Z6412,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3099,Z7223,Z3099,Z3099⟩⟩,⟨⟨(R u3 Z953 3),Z5133,(R u3 Z953 3),(R u3 Z953 3)⟩,⟨(R u68 Z1848 68),Z5768,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u48 Z2408 48),Z6602,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3335,(R Z7375 u75 75),Z3335,Z3335⟩⟩,⟨⟨(R u32 Z1221 32),Z5266,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2007,Z5914,Z2007,Z2007⟩,⟨Z2671,Z6965,Z2671,Z2671⟩,⟨Z3759,(R Z7485 u77 77),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 Z185 68),Z3874,Z7596,(R u68 Z185 68)⟩,⟨Z1330,Z5309,Z1330,Z1330⟩,⟨(R u48 Z2032 48),Z6064,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R (R u54 (R (R Z2759 u50 50) u53 53) 54) u182 182),Z7005,(R (R u54 (R (R Z2759 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2759 u50 50) u53 53) 54) u182 182)⟩⟩,⟨⟨Z382,Z4763,Z7735,Z382⟩,⟨(R (R (R Z1518 u77 77) u85 85) u89 89),Z5496,(R (R (R Z1518 u77 77) u85 85) u89 89),(R (R (R Z1518 u77 77) u85 85) u89 89)⟩,⟨Z2183,(R Z6262 u75 75),Z2183,Z2183⟩,⟨Z2991,Z7137,Z2991,Z2991⟩⟩,⟨⟨(R Z718 u77 77),Z4936,(R Z718 u77 77),(R Z718 u77 77)⟩,⟨(R u96 Z1656 96),Z5684,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2315,(R Z6498 u89 89),Z2315,Z2315⟩,⟨Z3155,(R (R Z7299 u75 75) u77 77),Z3155,Z3155⟩⟩,⟨⟨(R u82 (R u68 Z1029 68) 82),Z5183,(R u82 (R u68 Z1029 68) 82),(R u82 (R u68 Z1029 68) 82)⟩,⟨Z1905,Z5811,Z1905,Z1905⟩,⟨(R u48 Z2465 48),Z6672,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3456,(R Z7417 u77 77),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z267,Z4032,Z7615,Z267⟩,⟨Z1376,Z5376,Z1376,Z1376⟩,⟨(R u112 Z2071 112),Z6118,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2827,(R (R Z7053 u75 75) u77 77),Z2827,Z2827⟩⟩,⟨⟨Z486,Z4800,Z7769,Z486⟩,⟨(R u96 Z1557 96),Z5534,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2209,(R Z6309 u77 77),Z2209,Z2209⟩,⟨(R (R (R Z3025 u51 51) u57 57) u187 187),Z7161,(R (R (R Z3025 u51 51) u57 57) u187 187),(R (R (R Z3025 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z748,Z5060,Z748,Z748⟩,⟨Z1755,Z5721,Z1755,Z1755⟩,⟨(R Z2347 u77 77),Z6535,(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨Z3222,(R Z7331 u75 75),Z3222,Z3222⟩⟩,⟨⟨(R u21 Z1149 21),Z5224,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u54 Z1936 54),Z5837,(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨(R u112 Z2483 112),Z6891,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3591,(R Z7446 u77 77),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4344,(R Z7691 u89 89),(R Z298 u66 66)⟩,⟨(R u32 Z1426 32),Z5411,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2130,Z6164,Z2130,Z2130⟩,⟨Z2865,(R Z7075 u77 77),Z2865,Z2865⟩⟩,⟨⟨(R u3 Z520 3),Z4873,Z7799,(R u3 Z520 3)⟩,⟨(R u96 Z1600 96),Z5574,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2243 48),(R Z6334 u77 77),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3056,(R (R Z7191 u77 77) u89 89),Z3056,Z3056⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5093,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R Z1817 u67 67) u115 115),Z5747,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u112 Z2386 112),Z6572,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3262,(R Z7360 u75 75),Z3262,Z3262⟩⟩,⟨⟨(R Z1196 u85 85),Z5253,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z1980,Z5864,Z1980,Z1980⟩,⟨(R u113 (R u82 Z2558 82) 113),(R (R Z6935 u77 77) u89 89),(R u113 (R u82 Z2558 82) 113),(R u113 (R u82 Z2558 82) 113)⟩,⟨Z3688,(R Z7465 u77 77),Z3688,Z3688⟩⟩⟩,⟨⟨⟨Z342,Z4733,(R Z7710 u89 89),Z342⟩,⟨(R u21 Z1474 21),Z5462,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨Z2159,Z6224,Z2159,Z2159⟩,⟨Z2959,(R Z7119 u89 89),Z2959,Z2959⟩⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u141 141),Z4906,(R (R (R Z643 u5 5) u9 9) u141 141),(R (R (R Z643 u5 5) u9 9) u141 141)⟩,⟨(R u32 Z1637 32),Z5621,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u112 Z2281 112),Z6420,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3105,(R Z7238 u89 89),Z3105,Z3105⟩⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5140,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R u68 Z1854 68),Z5775,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u112 Z2428 112),Z6616,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3341,(R Z7382 u75 75),Z3341,Z3341⟩⟩,⟨⟨(R u96 Z1236 96),Z5281,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2014,Z5942,Z2014,Z2014⟩,⟨(R Z2675 u115 115),(R Z6982 u89 89),(R Z2675 u115 115),(R Z2675 u115 115)⟩,⟨Z3763,(R Z7578 u89 89),Z3763,Z3763⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z3830,(R Z7584 u89 89),(R u65 Z30 65)⟩,⟨(R u96 Z1245 96),Z5289,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2019,Z6030,Z2019,Z2019⟩,⟨(R u113 Z2718 113),(R Z6988 u89 89),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z351 u67 67),Z4750,(R Z7717 u89 89),(R Z351 u67 67)⟩,⟨Z1482,Z5473,Z1482,Z1482⟩,⟨Z2167,(R Z6242 u75 75),Z2167,Z2167⟩,⟨(R (R (R Z2970 u50 50) u57 57) u186 186),(R Z7125 u89 89),(R (R (R Z2970 u50 50) u57 57) u186 186),(R (R (R Z2970 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z678,Z4922,Z678,Z678⟩,⟨(R u96 Z1645 96),Z5645,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2300,Z6433,Z2300,Z2300⟩,⟨(R (R (R Z3127 u53 53) u57 57) u189 189),(R Z7244 u89 89),(R (R (R Z3127 u53 53) u57 57) u189 189),(R (R (R Z3127 u53 53) u57 57) u189 189)⟩⟩,⟨⟨(R Z1014 u4 4),Z5145,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨(R u68 Z1863 68),Z5787,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u112 Z2433 112),Z6630,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3397,(R Z7392 u75 75),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u68 (R (R Z190 u66 66) u67 67) 68),Z3879,Z7602,(R u68 (R (R Z190 u66 66) u67 67) 68)⟩,⟨(R u82 Z1351 82),Z5360,(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨(R u48 Z2044 48),Z6076,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2807,Z7032,Z2807,Z2807⟩⟩,⟨⟨(R u68 Z392 68),Z4770,Z7741,(R u68 Z392 68)⟩,⟨(R u32 Z1530 32),Z5502,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2188,(R Z6277 u75 75),Z2188,Z2188⟩,⟨Z2997,Z7144,Z2997,Z2997⟩⟩,⟨⟨Z724,Z5001,Z724,Z724⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5702,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2327,(R Z6507 u89 89),Z2327,Z2327⟩,⟨Z3165,(R (R Z7305 u75 75) u77 77),Z3165,Z3165⟩⟩,⟨⟨(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),Z5191,(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨Z1918,Z5816,Z1918,Z1918⟩,⟨(R u112 Z2472 112),Z6698,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3510,(R (R Z7434 u77 77) u89 89),Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z277,Z4148,Z7621,Z277⟩,⟨Z1404,Z5388,Z1404,Z1404⟩,⟨Z2084,Z6132,Z2084,Z2084⟩,⟨(R Z2835 u115 115),(R Z7060 u75 75),(R Z2835 u115 115),(R Z2835 u115 115)⟩⟩,⟨⟨Z495,Z4808,Z7775,Z495⟩,⟨(R u32 Z1573 32),Z5541,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2223,(R Z6314 u77 77),Z2223,Z2223⟩,⟨Z3037,(R (R Z7173 u75 75) u77 77),Z3037,Z3037⟩⟩,⟨⟨(R (R Z773 u75 75) u77 77),Z5065,(R (R Z773 u75 75) u77 77),(R (R Z773 u75 75) u77 77)⟩,⟨(R Z1763 u66 66),Z5728,(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨(R u48 Z2359 48),Z6544,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3232,(R (R Z7347 u75 75) u89 89),Z3232,Z3232⟩⟩,⟨⟨(R u21 Z1161 21),Z5233,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨Z1955,Z5850,Z1955,Z1955⟩,⟨(R u113 Z2508 113),(R Z6906 u89 89),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3617,(R Z7452 u77 77),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z309,Z4528,(R Z7697 u89 89),Z309⟩,⟨(R u96 Z1444 96),Z5417,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2136,(R Z6174 u77 77),Z2136,Z2136⟩,⟨(R Z2888 u118 118),(R Z7081 u77 77),(R Z2888 u118 118),(R Z2888 u118 118)⟩⟩,⟨⟨Z565,Z4881,Z7813,Z565⟩,⟨(R u96 Z1605 96),Z5582,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2254 48),(R Z6344 u77 77),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3074,(R Z7198 u77 77),Z3074,Z3074⟩⟩,⟨⟨(R u82 (R (R Z930 u66 66) u81 81) 82),Z5104,(R u82 (R (R Z930 u66 66) u81 81) 82),(R u82 (R (R Z930 u66 66) u81 81) 82)⟩,⟨Z1832,Z5752,Z1832,Z1832⟩,⟨Z2399,Z6580,Z2399,Z2399⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7366 u75 75),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R u32 Z1206 32),Z5259,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1991,Z5869,Z1991,Z1991⟩,⟨Z2648,(R Z6943 u77 77),Z2648,Z2648⟩,⟨Z3724,(R Z7473 u77 77),Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z3859,Z7588,(R u3 (R u1 Z100 1) 3)⟩,⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),Z5298,(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2023,(R Z6040 u75 75),Z2023,Z2023⟩,⟨(R u54 Z2748 54),Z6994,(R u54 Z2748 54),(R u54 Z2748 54)⟩⟩,⟨⟨Z357,Z4756,(R Z7722 u89 89),Z357⟩,⟨(R u21 Z1486 21),Z5479,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨Z2171,(R (R Z6252 u75 75) u89 89),Z2171,Z2171⟩,⟨Z2982,Z7129,Z2982,Z2982⟩⟩,⟨⟨Z694,Z4928,Z694,Z694⟩,⟨(R u96 Z1649 96),Z5658,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2307,Z6440,Z2307,Z2307⟩,⟨Z3133,Z7280,Z3133,Z3133⟩⟩,⟨⟨(R u82 (R u68 Z1018 68) 82),Z5160,(R u82 (R u68 Z1018 68) 82),(R u82 (R u68 Z1018 68) 82)⟩,⟨(R (R (R Z1892 u33 33) u53 53) u165 165),Z5797,(R (R (R Z1892 u33 33) u53 53) u165 165),(R (R (R Z1892 u33 33) u53 53) u165 165)⟩,⟨(R u112 Z2437 112),Z6644,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3436,(R Z7396 u75 75),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3883,Z7606,(R u65 Z227 65)⟩,⟨Z1362,Z5369,Z1362,Z1362⟩,⟨(R u48 Z2050 48),Z6096,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R (R (R Z2813 u51 51) u53 53) u183 183),Z7040,(R (R (R Z2813 u51 51) u53 53) u183 183),(R (R (R Z2813 u51 51) u53 53) u183 183)⟩⟩,⟨⟨Z459,Z4776,Z7750,Z459⟩,⟨(R u32 Z1534 32),Z5507,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2197,(R Z6284 u75 75),Z2197,Z2197⟩,⟨Z3006,Z7150,Z3006,Z3006⟩⟩,⟨⟨Z738,Z5028,Z738,Z738⟩,⟨(R (R (R Z1733 u33 33) u50 50) u162 162),Z5707,(R (R (R Z1733 u33 33) u50 50) u162 162),(R (R (R Z1733 u33 33) u50 50) u162 162)⟩,⟨Z2335,(R Z6517 u89 89),Z2335,Z2335⟩,⟨(R u54 Z3176 54),(R Z7323 u75 75),(R u54 Z3176 54),(R u54 Z3176 54)⟩⟩,⟨⟨(R u54 (R u21 Z1099 21) 54),Z5211,(R u54 (R u21 Z1099 21) 54),(R u54 (R u21 Z1099 21) 54)⟩,⟨Z1923,Z5830,Z1923,Z1923⟩,⟨(R u112 Z2476 112),Z6710,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3536,(R (R Z7438 u77 77) u89 89),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z287,Z4212,Z7629,Z287⟩,⟨(R (R Z1410 u75 75) u89 89),Z5395,(R (R Z1410 u75 75) u89 89),(R (R Z1410 u75 75) u89 89)⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),Z6142,(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z2840,(R Z7066 u75 75),Z2840,Z2840⟩⟩,⟨⟨Z504,Z4848,Z7780,Z504⟩,⟨(R u32 Z1577 32),Z5558,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2232,(R Z6320 u77 77),Z2232,Z2232⟩,⟨(R Z3047 u115 115),(R Z7179 u75 75),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5069,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u3 Z1774 3),Z5738,(R u3 Z1774 3),(R u3 Z1774 3)⟩,⟨(R u48 Z2363 48),Z6555,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3236,(R (R Z7352 u75 75) u89 89),Z3236,Z3236⟩⟩,⟨⟨Z1173,Z5239,Z1173,Z1173⟩,⟨Z1968,Z5856,Z1968,Z1968⟩,⟨(R u113 Z2518 113),(R (R Z6921 u75 75) u89 89),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3654,(R Z7457 u77 77),Z3654,Z3654⟩⟩⟩,⟨⟨⟨Z329,Z4620,(R Z7702 u89 89),Z329⟩,⟨(R u96 Z1451 96),Z5430,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2142,Z6196,Z2142,Z2142⟩,⟨(R u113 Z2924 113),Z7099,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z591 u4 4),Z4897,Z7820,(R Z591 u4 4)⟩,⟨Z1624,Z5586,Z1624,Z1624⟩,⟨(R u48 Z2261 48),(R Z6408 u89 89),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3080,Z7219,Z3080,Z3080⟩⟩,⟨⟨Z936,Z5116,Z936,Z936⟩,⟨Z1845,Z5760,Z1845,Z1845⟩,⟨(R u48 Z2405 48),Z6596,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7370 u75 75),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u32 Z1215 32),Z5263,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2002,Z5883,Z2002,Z2002⟩,⟨(R (R (R Z2652 u50 50) u51 51) u180 180),Z6961,(R (R (R Z2652 u50 50) u51 51) u180 180),(R (R (R Z2652 u50 50) u51 51) u180 180)⟩,⟨Z3739,(R Z7478 u77 77),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z104 1) 3),Z3863,Z7593,(R u3 (R u1 Z104 1) 3)⟩,⟨Z1311,Z5306,Z1311,Z1311⟩,⟨Z2027,Z6050,Z2027,Z2027⟩,⟨(R (R u54 (R (R Z2755 u50 50) u53 53) 54) u182 182),Z7001,(R (R u54 (R (R Z2755 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2755 u50 50) u53 53) 54) u182 182)⟩⟩,⟨⟨(R Z378 u4 4),Z4760,(R Z7732 u89 89),(R Z378 u4 4)⟩,⟨(R (R Z1515 u77 77) u89 89),Z5489,(R (R Z1515 u77 77) u89 89),(R (R Z1515 u77 77) u89 89)⟩,⟨Z2179,(R Z6258 u75 75),Z2179,Z2179⟩,⟨Z2988,Z7134,Z2988,Z2988⟩⟩,⟨⟨Z715,Z4933,Z715,Z715⟩,⟨(R u96 Z1653 96),Z5671,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2312,(R Z6494 u89 89),Z2312,Z2312⟩,⟨Z3152,(R (R (R Z7296 u75 75) u77 77) u89 89),Z3152,Z3152⟩⟩,⟨⟨Z1024,Z5167,Z1024,Z1024⟩,⟨Z1899,Z5807,Z1899,Z1899⟩,⟨(R u48 Z2461 48),Z6664,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3452,(R Z7414 u77 77),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z261,Z3980,Z7611,Z261⟩,⟨Z1373,Z5373,Z1373,Z1373⟩,⟨(R u112 Z2065 112),(R Z6108 u75 75),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2821,Z7046,Z2821,Z2821⟩⟩,⟨⟨Z478,Z4781,Z7755,Z478⟩,⟨(R u96 Z1548 96),Z5529,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2204,(R Z6298 u77 77),Z2204,Z2204⟩,⟨(R (R (R Z3021 u51 51) u57 57) u187 187),Z7156,(R (R (R Z3021 u51 51) u57 57) u187 187),(R (R (R Z3021 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z742,Z5057,Z742,Z742⟩,⟨Z1749,Z5715,Z1749,Z1749⟩,⟨(R Z2344 u77 77),(R Z6532 u89 89),(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨(R Z3208 u118 118),(R Z7328 u75 75),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨(R u82 Z1138 82),Z5220,(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨Z1931,Z5834,Z1931,Z1931⟩,⟨(R u112 Z2480 112),(R Z6886 u77 77),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3566,(R (R Z7443 u77 77) u89 89),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4240,(R Z7688 u89 89),(R Z294 u66 66)⟩,⟨(R u32 Z1419 32),Z5404,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2121,Z6158,Z2121,Z2121⟩,⟨(R u54 Z2852 54),(R Z7072 u77 77),(R u54 Z2852 54),(R u54 Z2852 54)⟩⟩,⟨⟨(R u3 Z517 3),Z4857,Z7793,(R u3 Z517 3)⟩,⟨(R u32 Z1581 32),Z5564,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R Z2239 u75 75),(R Z6326 u77 77),(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨Z3052,(R Z7186 u75 75),Z3052,Z3052⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5077,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R Z1812 u115 115),Z5744,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u112 Z2377 112),Z6564,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3252,(R Z7356 u75 75),Z3252,Z3252⟩⟩,⟨⟨Z1193,Z5244,Z1193,Z1193⟩,⟨(R Z1976 u118 118),Z5860,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u113 (R u82 Z2552 82) 113),(R Z6926 u75 75),(R u113 (R u82 Z2552 82) 113),(R u113 (R u82 Z2552 82) 113)⟩,⟨Z3680,(R Z7461 u77 77),Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z336,Z4676,(R Z7706 u89 89),Z336⟩,⟨(R u96 Z1458 96),Z5458,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2151,Z6210,Z2151,Z2151⟩,⟨(R u113 Z2936 113),Z7105,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z622,Z4901,Z7839,Z622⟩,⟨(R u32 Z1631 32),Z5604,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u112 Z2275 112),Z6414,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3101,Z7224,Z3101,Z3101⟩⟩,⟨⟨(R (R (R Z958 u17 17) u51 51) u147 147),Z5137,(R (R (R Z958 u17 17) u51 51) u147 147),(R (R (R Z958 u17 17) u51 51) u147 147)⟩,⟨(R u68 Z1851 68),Z5770,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u48 Z2409 48),Z6604,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3337,(R Z7376 u75 75),Z3337,Z3337⟩⟩,⟨⟨(R u96 Z1229 96),Z5267,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2009,Z5922,Z2009,Z2009⟩,⟨Z2672,Z6968,Z2672,Z2672⟩,⟨Z3760,(R Z7486 u77 77),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 Z186 68),Z3875,Z7597,(R u68 Z186 68)⟩,⟨(R Z1333 u18 18),Z5310,(R Z1333 u18 18),(R Z1333 u18 18)⟩,⟨(R u48 Z2035 48),Z6065,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2787,Z7006,Z2787,Z2787⟩⟩,⟨⟨Z383,Z4764,Z7737,Z383⟩,⟨(R u32 Z1520 32),Z5497,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2184,(R Z6264 u75 75),Z2184,Z2184⟩,⟨Z2993,Z7138,Z2993,Z2993⟩⟩,⟨⟨(R Z719 u77 77),Z4955,(R Z719 u77 77),(R Z719 u77 77)⟩,⟨(R u96 Z1657 96),Z5692,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2316,(R Z6500 u89 89),Z2316,Z2316⟩,⟨Z3156,(R (R Z7300 u75 75) u77 77),Z3156,Z3156⟩⟩,⟨⟨(R u82 Z1030 82),Z5184,(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨Z1906,Z5812,Z1906,Z1906⟩,⟨(R u48 Z2466 48),Z6689,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3458,(R Z7419 u77 77),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R (R (R Z268 u2 2) u5 5) u134 134),Z4056,Z7616,(R (R (R Z268 u2 2) u5 5) u134 134)⟩,⟨Z1378,Z5380,Z1378,Z1378⟩,⟨(R u112 Z2073 112),Z6120,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2828,(R Z7055 u75 75),Z2828,Z2828⟩⟩,⟨⟨Z488,Z4802,Z7770,Z488⟩,⟨(R u96 Z1558 96),Z5537,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2212,(R Z6310 u77 77),Z2212,Z2212⟩,⟨Z3028,Z7162,Z3028,Z3028⟩⟩,⟨⟨Z749,Z5061,Z749,Z749⟩,⟨Z1759,Z5722,Z1759,Z1759⟩,⟨(R u48 Z2349 48),Z6536,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3225,(R (R Z7343 u75 75) u89 89),Z3225,Z3225⟩⟩,⟨⟨(R u21 Z1151 21),Z5227,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨Z1937,Z5846,Z1937,Z1937⟩,⟨(R u112 Z2484 112),Z6892,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3595,(R Z7447 u77 77),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4396,(R Z7693 u89 89),(R Z299 u66 66)⟩,⟨(R u32 Z1430 32),Z5413,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2131,Z6166,Z2131,Z2131⟩,⟨Z2872,(R Z7076 u77 77),Z2872,Z2872⟩⟩,⟨⟨Z522,Z4874,Z7800,Z522⟩,⟨(R u96 Z1601 96),Z5576,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2247 48),(R Z6336 u77 77),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3060,(R Z7192 u77 77),Z3060,Z3060⟩⟩,⟨⟨(R u82 Z920 82),Z5097,(R u82 Z920 82),(R u82 Z920 82)⟩,⟨Z1818,Z5748,Z1818,Z1818⟩,⟨(R u112 Z2387 112),Z6573,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3264,(R Z7361 u75 75),Z3264,Z3264⟩⟩,⟨⟨(R Z1197 u85 85),Z5254,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z1981,Z5865,Z1981,Z1981⟩,⟨Z2628,(R Z6936 u77 77),Z2628,Z2628⟩,⟨Z3708,(R Z7466 u77 77),Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z346,Z4734,(R Z7711 u89 89),Z346⟩,⟨Z1476,Z5463,Z1476,Z1476⟩,⟨Z2162,Z6228,Z2162,Z2162⟩,⟨Z2962,(R Z7120 u89 89),Z2962,Z2962⟩⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u141 141),Z4910,(R (R (R Z644 u5 5) u9 9) u141 141),(R (R (R Z644 u5 5) u9 9) u141 141)⟩,⟨(R u32 Z1639 32),Z5622,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u112 Z2285 112),Z6424,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3108,(R Z7239 u89 89),Z3108,Z3108⟩⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5141,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z1856,Z5776,Z1856,Z1856⟩,⟨(R u112 Z2429 112),Z6617,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3392,(R Z7384 u75 75),Z3392,Z3392⟩⟩,⟨⟨(R u96 Z1238 96),Z5283,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2015,Z5946,Z2015,Z2015⟩,⟨(R Z2676 u115 115),(R Z6983 u89 89),(R Z2676 u115 115),(R Z2676 u115 115)⟩,⟨Z3764,(R Z7579 u89 89),Z3764,Z3764⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z3831,(R Z7585 u89 89),(R u65 Z32 65)⟩,⟨(R u96 Z1247 96),Z5290,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2020,Z6032,Z2020,Z2020⟩,⟨(R u113 Z2719 113),(R Z6990 u89 89),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z352 u67 67),Z4751,(R Z7719 u89 89),(R Z352 u67 67)⟩,⟨(R u21 Z1483 21),Z5475,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨Z2168,(R Z6243 u75 75),Z2168,Z2168⟩,⟨(R (R (R Z2971 u50 50) u57 57) u186 186),(R Z7126 u89 89),(R (R (R Z2971 u50 50) u57 57) u186 186),(R (R (R Z2971 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z679,Z4923,Z679,Z679⟩,⟨(R u96 Z1646 96),Z5648,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2304,Z6434,Z2304,Z2304⟩,⟨(R (R (R Z3130 u53 53) u57 57) u189 189),(R Z7245 u89 89),(R (R (R Z3130 u53 53) u57 57) u189 189),(R (R (R Z3130 u53 53) u57 57) u189 189)⟩⟩,⟨⟨(R (R Z1015 u4 4) u18 18),Z5146,(R (R Z1015 u4 4) u18 18),(R (R Z1015 u4 4) u18 18)⟩,⟨Z1865,Z5788,Z1865,Z1865⟩,⟨(R u112 Z2434 112),Z6632,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3399,(R Z7393 u75 75),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u68 (R (R Z191 u66 66) u67 67) 68),Z3880,Z7603,(R u68 (R (R Z191 u66 66) u67 67) 68)⟩,⟨(R u82 Z1353 82),Z5362,(R u82 Z1353 82),(R u82 Z1353 82)⟩,⟨(R u48 Z2045 48),Z6080,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R (R (R Z2808 u51 51) u53 53) u183 183),Z7035,(R (R (R Z2808 u51 51) u53 53) u183 183),(R (R (R Z2808 u51 51) u53 53) u183 183)⟩⟩,⟨⟨Z403,Z4771,Z7745,Z403⟩,⟨(R u32 Z1531 32),Z5503,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2189,(R Z6278 u75 75),Z2189,Z2189⟩,⟨Z2998,Z7145,Z2998,Z2998⟩⟩,⟨⟨Z735,Z5007,Z735,Z735⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5704,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2329,(R Z6508 u89 89),Z2329,Z2329⟩,⟨(R u54 Z3166 54),(R (R Z7306 u75 75) u77 77),(R u54 Z3166 54),(R u54 Z3166 54)⟩⟩,⟨⟨(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149),Z5192,(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨Z1919,Z5819,Z1919,Z1919⟩,⟨(R u112 Z2473 112),Z6700,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3512,(R (R Z7435 u77 77) u89 89),Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z281,Z4172,Z7622,Z281⟩,⟨(R (R Z1407 u75 75) u89 89),Z5389,(R (R Z1407 u75 75) u89 89),(R (R Z1407 u75 75) u89 89)⟩,⟨(R (R (R Z2105 u9 9) u33 33) u169 169),Z6133,(R (R (R Z2105 u9 9) u33 33) u169 169),(R (R (R Z2105 u9 9) u33 33) u169 169)⟩,⟨(R Z2836 u115 115),(R Z7061 u75 75),(R Z2836 u115 115),(R Z2836 u115 115)⟩⟩,⟨⟨Z497,Z4811,Z7776,Z497⟩,⟨(R u32 Z1574 32),Z5551,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2226,(R Z6315 u77 77),Z2226,Z2226⟩,⟨Z3041,(R Z7175 u75 75),Z3041,Z3041⟩⟩,⟨⟨(R Z774 u77 77),Z5066,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨Z1765,Z5730,Z1765,Z1765⟩,⟨(R u48 Z2360 48),Z6548,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3233,(R (R Z7349 u75 75) u89 89),Z3233,Z3233⟩⟩,⟨⟨(R u21 Z1163 21),Z5234,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨Z1957,Z5852,Z1957,Z1957⟩,⟨(R u113 Z2509 113),Z6908,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3618,(R Z7453 u77 77),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z310,Z4536,(R Z7698 u89 89),Z310⟩,⟨(R u96 Z1445 96),Z5423,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2138,Z6182,Z2138,Z2138⟩,⟨(R Z2890 u118 118),(R Z7096 u89 89),(R Z2890 u118 118),(R Z2890 u118 118)⟩⟩,⟨⟨Z581,Z4889,Z7815,Z581⟩,⟨(R u96 Z1606 96),Z5583,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2255 48),(R Z6346 u77 77),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3075,(R Z7216 u89 89),Z3075,Z3075⟩⟩,⟨⟨(R u82 (R (R Z932 u66 66) u81 81) 82),Z5110,(R u82 (R (R Z932 u66 66) u81 81) 82),(R u82 (R (R Z932 u66 66) u81 81) 82)⟩,⟨(R Z1840 u4 4),Z5757,(R Z1840 u4 4),(R Z1840 u4 4)⟩,⟨(R u48 Z2402 48),Z6588,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7367 u75 75),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R u32 Z1209 32),Z5260,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1992,Z5870,Z1992,Z1992⟩,⟨(R (R (R Z2649 u50 50) u51 51) u180 180),(R Z6944 u77 77),(R (R (R Z2649 u50 50) u51 51) u180 180),(R (R (R Z2649 u50 50) u51 51) u180 180)⟩,⟨Z3733,(R Z7475 u77 77),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z3860,Z7589,(R u3 (R u1 Z101 1) 3)⟩,⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),Z5303,(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2024,(R Z6041 u77 77),Z2024,Z2024⟩,⟨(R u54 Z2749 54),Z6997,(R u54 Z2749 54),(R u54 Z2749 54)⟩⟩,⟨⟨(R Z374 u4 4),Z4757,(R Z7727 u89 89),(R Z374 u4 4)⟩,⟨Z1489,Z5480,Z1489,Z1489⟩,⟨Z2172,(R Z6254 u75 75),Z2172,Z2172⟩,⟨Z2983,Z7130,Z2983,Z2983⟩⟩,⟨⟨Z695,Z4929,Z695,Z695⟩,⟨(R u96 Z1650 96),Z5661,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2308,Z6444,Z2308,Z2308⟩,⟨Z3140,Z7287,Z3140,Z3140⟩⟩,⟨⟨(R u82 Z1019 82),Z5161,(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),Z5798,(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u48 Z2457 48),Z6648,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3437,(R Z7397 u75 75),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3884,Z7608,(R u65 Z233 65)⟩,⟨Z1364,Z5370,Z1364,Z1364⟩,⟨(R u112 Z2058 112),Z6098,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2815,(R Z7042 u89 89),Z2815,Z2815⟩⟩,⟨⟨Z471,Z4777,Z7751,Z471⟩,⟨(R u32 Z1535 32),Z5508,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2201,(R Z6288 u75 75),Z2201,Z2201⟩,⟨Z3009,Z7152,Z3009,Z3009⟩⟩,⟨⟨Z739,Z5050,Z739,Z739⟩,⟨(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),Z5708,(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162)⟩,⟨Z2338,(R Z6520 u89 89),Z2338,Z2338⟩,⟨Z3181,(R Z7324 u75 75),Z3181,Z3181⟩⟩,⟨⟨(R u54 (R u21 Z1104 21) 54),Z5213,(R u54 (R u21 Z1104 21) 54),(R u54 (R u21 Z1104 21) 54)⟩,⟨Z1924,Z5831,Z1924,Z1924⟩,⟨(R u112 Z2477 112),Z6712,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3539,(R (R Z7440 u77 77) u89 89),Z3539,Z3539⟩⟩⟩,⟨⟨⟨Z288,Z4224,Z7630,Z288⟩,⟨(R Z1411 u75 75),Z5399,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨Z2110,Z6144,Z2110,Z2110⟩,⟨(R u54 Z2841 54),(R Z7067 u75 75),(R u54 Z2841 54),(R u54 Z2841 54)⟩⟩,⟨⟨(R Z509 u66 66),Z4850,Z7781,(R Z509 u66 66)⟩,⟨(R u32 Z1578 32),Z5561,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2236,(R Z6322 u77 77),Z2236,Z2236⟩,⟨(R Z3049 u115 115),(R Z7180 u75 75),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5070,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u3 Z1783 3),Z5741,(R u3 Z1783 3),(R u3 Z1783 3)⟩,⟨(R u48 Z2364 48),Z6556,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3248,(R Z7353 u75 75),Z3248,Z3248⟩⟩,⟨⟨Z1181,Z5240,Z1181,Z1181⟩,⟨(R Z1971 u118 118),Z5857,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u115 115),(R Z6922 u75 75),(R (R u113 (R Z2521 u81 81) 113) u115 115),(R (R u113 (R Z2521 u81 81) 113) u115 115)⟩,⟨Z3656,(R Z7458 u77 77),Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z330,Z4628,(R Z7703 u89 89),Z330⟩,⟨(R u96 Z1452 96),Z5442,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2144,Z6200,Z2144,Z2144⟩,⟨(R u113 Z2927 113),Z7100,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u68 Z605 68),Z4898,Z7827,(R u68 Z605 68)⟩,⟨(R u32 Z1628 32),Z5592,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2269 112),Z6409,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3081,Z7220,Z3081,Z3081⟩⟩,⟨⟨Z941,Z5122,Z941,Z941⟩,⟨Z1846,Z5764,Z1846,Z1846⟩,⟨(R u48 Z2406 48),Z6598,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3331,(R Z7371 u75 75),Z3331,Z3331⟩⟩,⟨⟨(R u32 Z1218 32),Z5264,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2004,Z5887,Z2004,Z2004⟩,⟨Z2668,Z6962,Z2668,Z2668⟩,⟨Z3741,(R Z7483 u77 77),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u3 Z113 3) u4 4),Z3864,Z7594,(R (R u3 Z113 3) u4 4)⟩,⟨Z1314,Z5307,Z1314,Z1314⟩,⟨Z2028,(R Z6058 u89 89),Z2028,Z2028⟩,⟨(R (R u54 (R (R Z2756 u50 50) u53 53) 54) u182 182),Z7002,(R (R u54 (R (R Z2756 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2756 u50 50) u53 53) 54) u182 182)⟩⟩,⟨⟨(R Z379 u4 4),Z4761,Z7733,(R Z379 u4 4)⟩,⟨(R (R Z1516 u77 77) u85 85),Z5493,(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,⟨Z2180,(R Z6260 u75 75),Z2180,Z2180⟩,⟨Z2989,Z7135,Z2989,Z2989⟩⟩,⟨⟨Z716,Z4934,Z716,Z716⟩,⟨(R u96 Z1654 96),Z5679,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2313,(R Z6496 u89 89),Z2313,Z2313⟩,⟨Z3153,(R (R Z7297 u75 75) u77 77),Z3153,Z3153⟩⟩,⟨⟨(R u68 Z1025 68),Z5173,(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨Z1900,Z5808,Z1900,Z1900⟩,⟨(R u48 Z2462 48),Z6668,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3454,(R Z7415 u77 77),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z262,Z3984,Z7612,Z262⟩,⟨Z1374,Z5374,Z1374,Z1374⟩,⟨(R u112 Z2067 112),(R Z6110 u77 77),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2822,Z7047,Z2822,Z2822⟩⟩,⟨⟨(R (R (R Z483 u2 2) u9 9) u138 138),Z4782,Z7763,(R (R (R Z483 u2 2) u9 9) u138 138)⟩,⟨(R u96 Z1549 96),Z5530,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2205,(R (R Z6306 u77 77) u89 89),Z2205,Z2205⟩,⟨(R (R Z3022 u57 57) u187 187),Z7157,(R (R Z3022 u57 57) u187 187),(R (R Z3022 u57 57) u187 187)⟩⟩,⟨⟨Z743,Z5058,Z743,Z743⟩,⟨Z1750,Z5716,Z1750,Z1750⟩,⟨(R Z2345 u77 77),Z6533,(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨(R Z3210 u118 118),(R Z7329 u75 75),(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨(R (R Z1145 u85 85) u118 118),Z5221,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨(R u54 Z1932 54),Z5835,(R u54 Z1932 54),(R u54 Z1932 54)⟩,⟨(R u112 Z2481 112),Z6888,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3572,(R Z7444 u77 77),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4248,(R Z7689 u89 89),(R Z295 u66 66)⟩,⟨(R u32 Z1420 32),Z5405,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2122,Z6160,Z2122,Z2122⟩,⟨(R u54 Z2853 54),(R Z7073 u77 77),(R u54 Z2853 54),(R u54 Z2853 54)⟩⟩,⟨⟨Z518,Z4858,Z7794,Z518⟩,⟨(R u32 Z1582 32),Z5565,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R Z2240 u75 75),(R Z6327 u77 77),(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3054,(R Z7187 u75 75),Z3054,Z3054⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5083,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R Z1814 u67 67) u115 115),Z5745,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u112 Z2378 112),Z6566,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3260,(R Z7358 u75 75),Z3260,Z3260⟩⟩,⟨⟨Z1194,Z5245,Z1194,Z1194⟩,⟨Z1977,Z5862,Z1977,Z1977⟩,⟨(R u113 Z2556 113),(R Z6929 u75 75),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3684,(R Z7462 u77 77),Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z340,Z4720,(R Z7708 u89 89),Z340⟩,⟨Z1466,Z5459,Z1466,Z1466⟩,⟨Z2154,Z6212,Z2154,Z2154⟩,⟨Z2946,Z7106,Z2946,Z2946⟩⟩,⟨⟨Z628,Z4903,Z7851,Z628⟩,⟨(R u32 Z1634 32),Z5606,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u112 Z2279 112),Z6416,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3103,Z7225,Z3103,Z3103⟩⟩,⟨⟨Z967,Z5138,Z967,Z967⟩,⟨Z1852,Z5771,Z1852,Z1852⟩,⟨(R u48 Z2410 48),Z6606,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3339,(R Z7377 u75 75),Z3339,Z3339⟩⟩,⟨⟨(R u96 Z1232 96),Z5272,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2010,Z5930,Z2010,Z2010⟩,⟨Z2673,Z6969,Z2673,Z2673⟩,⟨Z3761,(R Z7487 u77 77),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 Z187 68),Z3876,Z7598,(R u68 Z187 68)⟩,⟨(R u82 Z1347 82),Z5312,(R u82 Z1347 82),(R u82 Z1347 82)⟩,⟨(R u48 Z2038 48),Z6068,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2795,Z7007,Z2795,Z2795⟩⟩,⟨⟨(R u68 Z385 68),Z4766,Z7738,(R u68 Z385 68)⟩,⟨(R u32 Z1521 32),Z5498,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2185,(R Z6268 u75 75),Z2185,Z2185⟩,⟨Z2994,Z7141,Z2994,Z2994⟩⟩,⟨⟨(R Z720 u77 77),Z4957,(R Z720 u77 77),(R Z720 u77 77)⟩,⟨(R u96 Z1658 96),Z5694,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2318,(R Z6504 u89 89),Z2318,Z2318⟩,⟨Z3157,(R (R Z7301 u75 75) u77 77),Z3157,Z3157⟩⟩,⟨⟨(R u82 (R u68 Z1031 68) 82),Z5185,(R u82 (R u68 Z1031 68) 82),(R u82 (R u68 Z1031 68) 82)⟩,⟨Z1907,Z5813,Z1907,Z1907⟩,⟨(R u48 Z2467 48),Z6691,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3460,(R Z7420 u77 77),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u134 134),Z4096,Z7617,(R (R (R Z272 u2 2) u5 5) u134 134)⟩,⟨Z1380,Z5381,Z1380,Z1380⟩,⟨(R u112 Z2074 112),(R Z6126 u89 89),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2829,(R (R Z7057 u75 75) u89 89),Z2829,Z2829⟩⟩,⟨⟨Z489,Z4804,Z7772,Z489⟩,⟨(R u96 Z1559 96),Z5538,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2214,(R Z6311 u77 77),Z2214,Z2214⟩,⟨Z3031,Z7168,Z3031,Z3031⟩⟩,⟨⟨Z770,Z5062,Z770,Z770⟩,⟨(R Z1760 u66 66),Z5723,(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨(R u48 Z2350 48),Z6540,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3226,(R (R Z7344 u75 75) u89 89),Z3226,Z3226⟩⟩,⟨⟨(R u21 Z1152 21),Z5230,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u54 Z1943 54),Z5847,(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨(R u112 Z2485 112),Z6894,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3614,(R Z7449 u77 77),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z300,Z4400,(R Z7694 u89 89),Z300⟩,⟨(R u32 Z1431 32),Z5414,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2133,Z6168,Z2133,Z2133⟩,⟨Z2873,(R Z7078 u77 77),Z2873,Z2873⟩⟩,⟨⟨(R u3 Z530 3),Z4875,Z7802,(R u3 Z530 3)⟩,⟨(R u96 Z1602 96),Z5577,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2248 48),(R Z6338 u77 77),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3061,(R Z7193 u77 77),Z3061,Z3061⟩⟩,⟨⟨(R u82 Z922 82),Z5100,(R u82 Z922 82),(R u82 Z922 82)⟩,⟨Z1819,Z5749,Z1819,Z1819⟩,⟨(R u112 Z2388 112),Z6574,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7362 u75 75),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R Z1198 u85 85),Z5256,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z1988,Z5866,Z1988,Z1988⟩,⟨Z2645,(R Z6937 u77 77),Z2645,Z2645⟩,⟨Z3710,(R Z7467 u77 77),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R Z347 u67 67),Z4736,(R Z7712 u89 89),(R Z347 u67 67)⟩,⟨(R u21 Z1477 21),Z5464,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨Z2164,(R (R Z6234 u75 75) u77 77),Z2164,Z2164⟩,⟨Z2965,(R Z7121 u89 89),Z2965,Z2965⟩⟩,⟨⟨Z671,Z4912,Z671,Z671⟩,⟨(R u32 Z1642 32),Z5624,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2286 112),Z6425,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3109,(R Z7240 u89 89),Z3109,Z3109⟩⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5142,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R u68 Z1857 68),Z5784,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u112 Z2430 112),Z6620,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3393,(R Z7385 u75 75),Z3393,Z3393⟩⟩,⟨⟨(R u96 Z1241 96),Z5284,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2016,Z5950,Z2016,Z2016⟩,⟨(R Z2677 u115 115),(R Z6984 u89 89),(R Z2677 u115 115),(R Z2677 u115 115)⟩,⟨Z3826,(R Z7580 u89 89),Z3826,Z3826⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81),Z3832,(R Z7586 u89 89),(R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81)⟩,⟨Z1255,Z5291,Z1255,Z1255⟩,⟨Z2021,(R Z6037 u75 75),Z2021,Z2021⟩,⟨(R u113 Z2724 113),(R Z6991 u89 89),(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z353,Z4753,(R Z7720 u89 89),Z353⟩,⟨(R u21 Z1484 21),Z5476,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨Z2169,(R Z6244 u75 75),Z2169,Z2169⟩,⟨Z2978,(R Z7127 u89 89),Z2978,Z2978⟩⟩,⟨⟨Z680,Z4924,Z680,Z680⟩,⟨(R u96 Z1647 96),Z5649,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2305,Z6436,Z2305,Z2305⟩,⟨(R (R (R Z3131 u53 53) u57 57) u189 189),Z7248,(R (R (R Z3131 u53 53) u57 57) u189 189),(R (R (R Z3131 u53 53) u57 57) u189 189)⟩⟩,⟨⟨(R u82 Z1016 82),Z5147,(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨Z1871,Z5792,Z1871,Z1871⟩,⟨(R u112 Z2435 112),Z6638,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3433,(R Z7394 u75 75),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u68 (R Z192 u67 67) 68),Z3881,Z7604,(R u68 (R Z192 u67 67) 68)⟩,⟨(R Z1356 u89 89),Z5363,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨(R u48 Z2047 48),Z6088,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R (R (R Z2809 u51 51) u53 53) u183 183),(R Z7037 u75 75),(R (R (R Z2809 u51 51) u53 53) u183 183),(R (R (R Z2809 u51 51) u53 53) u183 183)⟩⟩,⟨⟨(R u65 Z441 65),Z4773,Z7747,(R u65 Z441 65)⟩,⟨(R u32 Z1532 32),Z5505,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2192,(R Z6280 u75 75),Z2192,Z2192⟩,⟨Z2999,Z7146,Z2999,Z2999⟩⟩,⟨⟨Z736,Z5011,Z736,Z736⟩,⟨Z1712,Z5705,Z1712,Z1712⟩,⟨Z2332,(R Z6510 u89 89),Z2332,Z2332⟩,⟨(R u54 Z3167 54),(R (R Z7321 u75 75) u89 89),(R u54 Z3167 54),(R u54 Z3167 54)⟩⟩,⟨⟨(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),Z5197,(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨Z1920,Z5825,Z1920,Z1920⟩,⟨(R u112 Z2474 112),Z6704,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3514,(R (R Z7436 u77 77) u89 89),Z3514,Z3514⟩⟩⟩,⟨⟨⟨Z282,Z4196,Z7627,Z282⟩,⟨(R Z1408 u89 89),Z5393,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),Z6136,(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,⟨(R Z2838 u115 115),(R Z7062 u75 75),(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨Z498,Z4812,Z7778,Z498⟩,⟨(R u32 Z1575 32),Z5555,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2227,(R Z6316 u77 77),Z2227,Z2227⟩,⟨Z3044,(R (R Z7177 u75 75) u89 89),Z3044,Z3044⟩⟩,⟨⟨(R Z775 u75 75),Z5067,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨Z1770,Z5731,Z1770,Z1770⟩,⟨(R u48 Z2361 48),Z6553,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3234,(R (R Z7350 u75 75) u89 89),Z3234,Z3234⟩⟩,⟨⟨(R u21 Z1164 21),Z5236,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z1959,Z5853,Z1959,Z1959⟩,⟨(R u113 Z2515 113),(R (R Z6917 u75 75) u77 77),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3619,(R Z7454 u77 77),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z320,Z4572,(R Z7699 u89 89),Z320⟩,⟨(R u96 Z1446 96),Z5427,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2139,Z6184,Z2139,Z2139⟩,⟨(R Z2892 u118 118),Z7097,(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨Z588,Z4893,Z7816,Z588⟩,⟨(R u96 Z1607 96),Z5584,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2259 48),(R Z6348 u77 77),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3077,Z7217,Z3077,Z3077⟩⟩,⟨⟨(R u82 (R (R Z933 u66 66) u81 81) 82),Z5111,(R u82 (R (R Z933 u66 66) u81 81) 82),(R u82 (R (R Z933 u66 66) u81 81) 82)⟩,⟨(R Z1843 u4 4),Z5758,(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨(R u48 Z2403 48),Z6589,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7368 u75 75),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R u32 Z1210 32),Z5261,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1993,Z5871,Z1993,Z1993⟩,⟨(R (R (R Z2650 u50 50) u51 51) u180 180),(R Z6945 u77 77),(R (R (R Z2650 u50 50) u51 51) u180 180),(R (R (R Z2650 u50 50) u51 51) u180 180)⟩,⟨Z3735,(R Z7476 u77 77),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z102 1) 3),Z3861,Z7590,(R u3 (R u1 Z102 1) 3)⟩,⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),Z5304,(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2025,(R Z6042 u77 77),Z2025,Z2025⟩,⟨(R u54 Z2750 54),Z6998,(R u54 Z2750 54),(R u54 Z2750 54)⟩⟩,⟨⟨(R Z375 u4 4),Z4758,(R Z7728 u89 89),(R Z375 u4 4)⟩,⟨(R (R (R Z1513 u77 77) u85 85) u89 89),Z5484,(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R (R Z1513 u77 77) u85 85) u89 89)⟩,⟨Z2176,(R Z6256 u75 75),Z2176,Z2176⟩,⟨Z2984,Z7131,Z2984,Z2984⟩⟩,⟨⟨Z697,Z4930,Z697,Z697⟩,⟨(R u96 Z1651 96),Z5668,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2310,Z6446,Z2310,Z2310⟩,⟨Z3143,Z7291,Z3143,Z3143⟩⟩,⟨⟨(R u68 Z1021 68),Z5163,(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),Z5801,(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u48 Z2458 48),Z6652,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3439,(R (R Z7412 u77 77) u89 89),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R (R Z244 u77 77) u85 85),Z3885,Z7609,(R (R Z244 u77 77) u85 85)⟩,⟨Z1369,Z5371,Z1369,Z1369⟩,⟨(R u112 Z2061 112),Z6100,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2816,Z7044,Z2816,Z2816⟩⟩,⟨⟨Z472,Z4779,Z7752,Z472⟩,⟨(R u96 Z1546 96),Z5521,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2202,(R Z6290 u75 75),Z2202,Z2202⟩,⟨Z3018,Z7154,Z3018,Z3018⟩⟩,⟨⟨Z740,Z5053,Z740,Z740⟩,⟨(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),Z5712,(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162)⟩,⟨Z2342,(R Z6524 u89 89),Z2342,Z2342⟩,⟨Z3190,(R Z7325 u75 75),Z3190,Z3190⟩⟩,⟨⟨(R u54 (R u21 Z1105 21) 54),Z5217,(R u54 (R u21 Z1105 21) 54),(R u54 (R u21 Z1105 21) 54)⟩,⟨(R u54 Z1927 54),Z5832,(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R u112 Z2478 112),Z6884,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3543,(R (R Z7441 u77 77) u89 89),Z3543,Z3543⟩⟩⟩,⟨⟨⟨Z289,Z4232,Z7631,Z289⟩,⟨(R (R Z1412 u75 75) u89 89),Z5400,(R (R Z1412 u75 75) u89 89),(R (R Z1412 u75 75) u89 89)⟩,⟨Z2113,Z6148,Z2113,Z2113⟩,⟨(R u54 Z2843 54),(R Z7069 u77 77),(R u54 Z2843 54),(R u54 Z2843 54)⟩⟩,⟨⟨(R Z510 u66 66),Z4851,Z7784,(R Z510 u66 66)⟩,⟨(R u32 Z1579 32),Z5562,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R Z2237 u75 75),(R Z6324 u77 77),(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨(R Z3050 u115 115),(R Z7182 u75 75),(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5071,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R (R Z1786 u33 33) u51 51) u163 163),Z5742,(R (R (R Z1786 u33 33) u51 51) u163 163),(R (R (R Z1786 u33 33) u51 51) u163 163)⟩,⟨(R u112 Z2375 112),Z6557,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3250,(R Z7354 u75 75),Z3250,Z3250⟩⟩,⟨⟨Z1191,Z5242,Z1191,Z1191⟩,⟨Z1972,Z5858,Z1972,Z1972⟩,⟨(R u113 Z2550 113),(R Z6923 u75 75),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3658,(R Z7459 u77 77),Z3658,Z3658⟩⟩⟩,⟨⟨⟨Z334,Z4656,(R Z7704 u89 89),Z334⟩,⟨(R u96 Z1456 96),Z5453,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2145,Z6202,Z2145,Z2145⟩,⟨(R u113 Z2930 113),Z7101,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R Z614 u75 75),Z4899,Z7831,(R Z614 u75 75)⟩,⟨(R u32 Z1629 32),Z5597,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2273 112),Z6411,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3093,Z7221,Z3093,Z3093⟩⟩,⟨⟨(R u3 Z942 3),Z5127,(R u3 Z942 3),(R u3 Z942 3)⟩,⟨Z1847,Z5765,Z1847,Z1847⟩,⟨(R u48 Z2407 48),Z6600,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3333,(R Z7374 u75 75),Z3333,Z3333⟩⟩,⟨⟨(R u32 Z1219 32),Z5265,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2006,(R Z5895 u77 77),Z2006,Z2006⟩,⟨Z2670,Z6964,Z2670,Z2670⟩,⟨Z3758,(R Z7484 u77 77),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 Z184 68),Z3873,Z7595,(R u68 Z184 68)⟩,⟨Z1317,Z5308,Z1317,Z1317⟩,⟨Z2029,Z6062,Z2029,Z2029⟩,⟨(R (R u54 (R (R Z2757 u50 50) u53 53) 54) u182 182),Z7003,(R (R u54 (R (R Z2757 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2757 u50 50) u53 53) 54) u182 182)⟩⟩,⟨⟨(R u68 Z380 68),Z4762,Z7734,(R u68 Z380 68)⟩,⟨(R (R (R Z1517 u77 77) u85 85) u89 89),Z5495,(R (R (R Z1517 u77 77) u85 85) u89 89),(R (R (R Z1517 u77 77) u85 85) u89 89)⟩,⟨Z2182,(R Z6261 u75 75),Z2182,Z2182⟩,⟨Z2990,Z7136,Z2990,Z2990⟩⟩,⟨⟨Z717,Z4935,Z717,Z717⟩,⟨(R u96 Z1655 96),Z5681,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2314,(R Z6497 u89 89),Z2314,Z2314⟩,⟨Z3154,(R (R Z7298 u75 75) u77 77),Z3154,Z3154⟩⟩,⟨⟨(R u82 (R u68 Z1027 68) 82),Z5178,(R u82 (R u68 Z1027 68) 82),(R u82 (R u68 Z1027 68) 82)⟩,⟨Z1901,Z5809,Z1901,Z1901⟩,⟨(R u48 Z2464 48),Z6670,(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3455,(R Z7416 u77 77),Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z263,Z4028,Z7614,Z263⟩,⟨Z1375,Z5375,Z1375,Z1375⟩,⟨(R u112 Z2070 112),(R Z6112 u77 77),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2823,Z7050,Z2823,Z2823⟩⟩,⟨⟨(R (R (R Z484 u2 2) u9 9) u138 138),Z4783,Z7764,(R (R (R Z484 u2 2) u9 9) u138 138)⟩,⟨(R u96 Z1556 96),Z5531,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2208,(R (R Z6308 u77 77) u89 89),Z2208,Z2208⟩,⟨(R (R (R Z3023 u51 51) u57 57) u187 187),Z7160,(R (R (R Z3023 u51 51) u57 57) u187 187),(R (R (R Z3023 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z747,Z5059,Z747,Z747⟩,⟨Z1752,Z5720,Z1752,Z1752⟩,⟨(R Z2346 u77 77),Z6534,(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨Z3211,(R Z7330 u75 75),Z3211,Z3211⟩⟩,⟨⟨Z1148,Z5222,Z1148,Z1148⟩,⟨(R u54 Z1934 54),Z5836,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u112 Z2482 112),(R Z6890 u89 89),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3589,(R Z7445 u77 77),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4288,(R Z7690 u89 89),(R Z296 u66 66)⟩,⟨(R u32 Z1425 32),Z5410,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2125,Z6162,Z2125,Z2125⟩,⟨(R u54 Z2856 54),(R Z7074 u77 77),(R u54 Z2856 54),(R u54 Z2856 54)⟩⟩,⟨⟨Z519,Z4871,Z7795,Z519⟩,⟨(R u96 Z1599 96),Z5569,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R Z2241 u75 75),(R Z6328 u77 77),(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3055,(R Z7189 u77 77),Z3055,Z3055⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5091,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R Z1815 u67 67) u115 115),Z5746,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u112 Z2385 112),Z6568,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3261,(R Z7359 u75 75),Z3261,Z3261⟩⟩,⟨⟨(R Z1195 u85 85),Z5247,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z1978,Z5863,Z1978,Z1978⟩,⟨(R u113 (R u82 Z2557 82) 113),(R Z6933 u77 77),(R u113 (R u82 Z2557 82) 113),(R u113 (R u82 Z2557 82) 113)⟩,⟨Z3686,(R Z7464 u77 77),Z3686,Z3686⟩⟩⟩,⟨⟨⟨Z341,Z4732,(R Z7709 u89 89),Z341⟩,⟨(R u21 Z1471 21),Z5460,(R u21 Z1471 21),(R u21 Z1471 21)⟩,⟨Z2156,Z6218,Z2156,Z2156⟩,⟨Z2958,(R Z7118 u89 89),Z2958,Z2958⟩⟩,⟨⟨Z634,Z4904,Z634,Z634⟩,⟨(R u32 Z1636 32),Z5608,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2280 112),Z6418,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3104,Z7226,Z3104,Z3104⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5139,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R u68 Z1853 68),Z5772,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u48 Z2411 48),Z6608,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3340,(R Z7379 u75 75),Z3340,Z3340⟩⟩,⟨⟨(R u96 Z1235 96),Z5280,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2013,Z5938,Z2013,Z2013⟩,⟨Z2674,Z6970,Z2674,Z2674⟩,⟨Z3762,(R Z7488 u77 77),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z188 u66 66) u67 67) 68),Z3877,Z7599,(R u68 (R (R Z188 u66 66) u67 67) 68)⟩,⟨(R u82 Z1348 82),Z5353,(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨(R u48 Z2039 48),Z6072,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2796,Z7008,Z2796,Z2796⟩⟩,⟨⟨(R u68 Z386 68),Z4767,Z7739,(R u68 Z386 68)⟩,⟨(R u32 Z1522 32),Z5499,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2186,(R Z6270 u75 75),Z2186,Z2186⟩,⟨Z2995,Z7142,Z2995,Z2995⟩⟩,⟨⟨(R Z721 u77 77),Z4965,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5697,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2319,(R Z6505 u89 89),Z2319,Z2319⟩,⟨Z3158,(R (R Z7303 u75 75) u77 77),Z3158,Z3158⟩⟩,⟨⟨(R u21 Z1044 21),Z5186,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1911,Z5814,Z1911,Z1911⟩,⟨(R u48 Z2469 48),Z6692,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3465,(R Z7421 u77 77),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z275,Z4100,Z7619,Z275⟩,⟨Z1383,Z5386,Z1383,Z1383⟩,⟨(R u112 Z2076 112),(R Z6128 u89 89),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2833,(R Z7058 u75 75),Z2833,Z2833⟩⟩,⟨⟨Z491,Z4806,Z7773,Z491⟩,⟨(R u96 Z1560 96),Z5539,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2217,(R Z6312 u77 77),Z2217,Z2217⟩,⟨Z3032,Z7171,Z3032,Z3032⟩⟩,⟨⟨(R (R Z771 u75 75) u77 77),Z5063,(R (R Z771 u75 75) u77 77),(R (R Z771 u75 75) u77 77)⟩,⟨(R Z1761 u66 66),Z5724,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R u48 Z2351 48),Z6541,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3228,(R (R Z7345 u75 75) u89 89),Z3228,Z3228⟩⟩,⟨⟨(R u21 Z1159 21),Z5231,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨Z1951,Z5848,Z1951,Z1951⟩,⟨(R u112 Z2487 112),Z6899,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3615,(R Z7450 u77 77),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u3 Z305 3),Z4492,(R Z7695 u89 89),(R u3 Z305 3)⟩,⟨(R u32 Z1432 32),Z5415,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2134,(R Z6170 u75 75),Z2134,Z2134⟩,⟨Z2876,(R Z7079 u77 77),Z2876,Z2876⟩⟩,⟨⟨Z531,Z4878,Z7804,Z531⟩,⟨(R u96 Z1603 96),Z5580,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2249 48),(R Z6340 u77 77),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3066,(R Z7194 u77 77),Z3066,Z3066⟩⟩,⟨⟨(R u82 Z924 82),Z5101,(R u82 Z924 82),(R u82 Z924 82)⟩,⟨Z1821,Z5750,Z1821,Z1821⟩,⟨(R u112 Z2389 112),Z6575,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7363 u75 75),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z1199,Z5257,Z1199,Z1199⟩,⟨Z1989,Z5867,Z1989,Z1989⟩,⟨Z2646,(R Z6939 u77 77),Z2646,Z2646⟩,⟨Z3716,(R Z7468 u77 77),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R Z348 u67 67),Z4742,(R Z7714 u89 89),(R Z348 u67 67)⟩,⟨(R u21 Z1480 21),Z5467,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨Z2165,(R (R Z6236 u75 75) u77 77),Z2165,Z2165⟩,⟨(R (R (R Z2967 u50 50) u57 57) u186 186),(R Z7122 u89 89),(R (R (R Z2967 u50 50) u57 57) u186 186),(R (R (R Z2967 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z676,Z4916,Z676,Z676⟩,⟨(R u96 Z1643 96),Z5628,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2287 112),Z6427,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3115,(R Z7241 u89 89),Z3115,Z3115⟩⟩,⟨⟨Z989,Z5143,Z989,Z989⟩,⟨(R u68 Z1859 68),Z5785,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u112 Z2431 112),Z6624,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3394,(R Z7386 u75 75),Z3394,Z3394⟩⟩,⟨⟨(R u96 Z1242 96),Z5287,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2017,Z5951,Z2017,Z2017⟩,⟨(R Z2678 u115 115),(R Z6985 u89 89),(R Z2678 u115 115),(R Z2678 u115 115)⟩,⟨Z3828,(R Z7581 u89 89),Z3828,Z3828⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38233 ok38233)
