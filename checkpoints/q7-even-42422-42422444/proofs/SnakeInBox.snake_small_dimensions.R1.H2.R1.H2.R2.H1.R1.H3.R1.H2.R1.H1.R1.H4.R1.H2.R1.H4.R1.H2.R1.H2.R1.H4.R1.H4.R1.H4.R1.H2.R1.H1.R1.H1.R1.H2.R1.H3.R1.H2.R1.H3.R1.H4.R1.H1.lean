import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1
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
private def s37333 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3244303) (lf 1098968476816916516) (lf 90117)) (node (lf 1548461) (lf 7822338300747308433424) (lf 1548461) (lf 1548461)) (node (lf 1679437) (lf 9371909854331165917228) (lf 1679437) (lf 1679437)) (node (lf 1777873) (lf 141304022384690) (lf 1777873) (lf 1777873))) (node (node (lf 774704907479523460) (lf 3211591) (lf 9224471006431507546150) (lf 774704907479523460)) (node (lf 1098981675520925860) (lf 7600959361861928157208) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 14027448525) (lf 9371909859828724056118) (lf 14027448525) (lf 14027448525)) (node (lf 138554572898476) (lf 6051225687487578062860) (lf 138554572898476) (lf 138554572898476))) (node (node (lf 14429905031) (lf 3342711) (lf 9224471026222716846154) (lf 14429905031)) (node (lf 12685058221) (lf 8043735265026314502172) (lf 12685058221) (lf 12685058221)) (node (lf 14430134471) (lf 17248878625) (lf 14430134471) (lf 14430134471)) (node (lf 1684415537923153974) (lf 693632411296284686) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 1319057) (lf 918841538581725238) (lf 1319057) (lf 1319057)) (node (lf 11953868501719538221060) (lf 7600869298665473605672) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 9224362949183415074970) (lf 909815645750247450) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 1135045111048782010) (lf 7748371185964799000602) (lf 1135045111048782010) (lf 1135045111048782010)))) (node (node (node (lf 4630814725) (lf 3490077) (lf 7748542328248197529636) (lf 4630814725)) (node (lf 12819226791) (lf 6862900447727854010392) (lf 12819226791) (lf 12819226791)) (node (lf 112713566560397) (lf 9371909855430677545006) (lf 112713566560397) (lf 112713566560397)) (node (lf 1908965) (lf 909835981346619425) (lf 1908965) (lf 1908965))) (node (node (lf 9961593105863934074890) (lf 3408207) (lf 1107996566926999602) (lf 9961593105863934074890)) (node (lf 3825655849) (lf 7379409283991684235292) (lf 3825655849) (lf 3825655849)) (node (lf 120410953392339) (lf 9150512904345811009594) (lf 120410953392339) (lf 120410953392339)) (node (lf 139653413453998) (lf 1044925282898968588) (lf 139653413453998) (lf 139653413453998))) (node (node (lf 50029725442059) (lf 3506557) (lf 50029725442059) (lf 50029725442059)) (node (lf 12819325111) (lf 7379481342685233922078) (lf 12819325111) (lf 12819325111)) (node (lf 5973286937) (lf 909804099200434188) (lf 5973286937) (lf 5973286937)) (node (lf 9372063017957968363734) (lf 9076536752677232869390) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 1026919682631049348) (lf 1144052852273938467) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1468216364308684866) (lf 7896107275837910876200) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 14832853149) (lf 90168610930724) (lf 14832853149) (lf 14832853149)) (node (lf 2089087) (lf 909811792090644506) (lf 2089087) (lf 2089087)))) (node (node (node (lf 2751668241) (lf 3326247) (lf 891803990382493734) (lf 2751668241)) (node (lf 7583703057) (lf 7379472332187444281368) (lf 7583703057) (lf 7583703057)) (node (lf 52232104534031) (lf 9371846808334429126708) (lf 52232104534031) (lf 52232104534031)) (node (lf 1892519) (lf 1157540566511796298) (lf 1892519) (lf 1892519))) (node (node (lf 44531361898509) (lf 3318163) (lf 1044950575424880708) (lf 44531361898509)) (node (lf 12416524441) (lf 7379472334386467536924) (lf 12416524441) (lf 12416524441)) (node (lf 12544308438262711230532) (lf 9372026963314640552008) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 2007157) (lf 945832893065084940) (lf 2007157) (lf 2007157))) (node (node (lf 119859250954395) (lf 927820693310562320) (lf 119859250954395) (lf 119859250954395)) (node (lf 1056825) (lf 9371783745845017919518) (lf 1056825) (lf 1056825)) (node (lf 67626206978075) (lf 1157515273717448718) (lf 67626206978075) (lf 67626206978075)) (node (lf 136905641238745) (lf 1107963581577969678) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 2751782949) (lf 9371648630159615164432) (lf 2751782949) (lf 2751782949)) (node (lf 119310502125765) (lf 8043744278822639026216) (lf 119310502125765) (lf 119310502125765)) (node (lf 6375989279) (lf 1107975676205760545) (lf 6375989279) (lf 6375989279)) (node (lf 2105599) (lf 9002902905366661087258) (lf 2105599) (lf 2105599)))) (node (node (node (lf 42332338626571) (lf 3522875) (lf 1044943976341749798) (lf 42332338626571)) (node (lf 31339638579237) (lf 7379508360984463310872) (lf 31339638579237) (lf 31339638579237)) (node (lf 13893197967) (lf 7527109351664846848054) (lf 13893197967) (lf 13893197967)) (node (lf 9150666052579047833768) (lf 141303620632692) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 12147990661) (lf 3457387) (lf 9002956972751445442630) (lf 12147990661)) (node (lf 16845856923) (lf 7379535384781250838556) (lf 16845856923) (lf 16845856923)) (node (lf 65426915254343) (lf 9371909876321398472788) (lf 65426915254343) (lf 65426915254343)) (node (lf 139104664461525) (lf 9224263826554996965388) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 86441664369572614550798350) (lf 783713201077731358) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 2105505) (lf 9372062969021915398174) (lf 2105505) (lf 2105505)) (node (lf 121510733439131) (lf 1157559254183215118) (lf 121510733439131) (lf 121510733439131)) (node (lf 69827243499579) (lf 9076707889463073259534) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 12483674284) (lf 7379508356586416799760) (lf 12483674284) (lf 12483674284)) (node (lf 58829979623499) (lf 7379535393577343860780) (lf 58829979623499) (lf 58829979623499)) (node (lf 761937) (lf 1157559255793827878) (lf 761937) (lf 761937)) (node (lf 3416479) (lf 9224470999834437779482) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 548875) (lf 3490065) (lf 7453367401470543560740) (lf 548875)) (node (lf 11879686285) (lf 9371909838938003128336) (lf 11879686285) (lf 11879686285)) (node (lf 42336231399437) (lf 7379508373079091216430) (lf 42336231399437) (lf 42336231399437)) (node (lf 1712289) (lf 945863684692525124) (lf 1712289) (lf 1712289))) (node (node (lf 918828892453707908) (lf 3342663) (lf 945863679390810162) (lf 918828892453707908)) (node (lf 34638307680295) (lf 9371846792941266337816) (lf 34638307680295) (lf 34638307680295)) (node (lf 14027432137) (lf 9298276005921082507318) (lf 14027432137) (lf 14027432137)) (node (lf 16175128751) (lf 7305604284502109274124) (lf 16175128751) (lf 16175128751))) (node (node (lf 117659959230598) (lf 3506553) (lf 1126027464285306962) (lf 117659959230598)) (node (lf 16980091053) (lf 9298140883638609985564) (lf 16980091053) (lf 16980091053)) (node (lf 16577716439) (lf 1157503178955145228) (lf 16577716439) (lf 16577716439)) (node (lf 136905775538391) (lf 1044919785474965518) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 1351717) (lf 981886979388497978) (lf 1351717) (lf 1351717)) (node (lf 112713432342661) (lf 9371756729744811786280) (lf 112713432342661) (lf 112713432342661)) (node (lf 6241869901) (lf 127554154610714) (lf 6241869901) (lf 6241869901)) (node (lf 68727732084797) (lf 9224110711864247484442) (lf 68727732084797) (lf 68727732084797)))) (node (node (node (lf 1351813) (lf 3490079) (lf 9224281854147646013476) (lf 1351813)) (node (lf 1564847) (lf 6420223625954293252120) (lf 1564847) (lf 1564847)) (node (lf 14027432133) (lf 7379517383576880857140) (lf 14027432133) (lf 14027432133)) (node (lf 2007269) (lf 945864784204152902) (lf 2007269) (lf 2007269))) (node (node (lf 113809185431687) (lf 3195219) (lf 134155988795442) (lf 113809185431687)) (node (lf 3825639449) (lf 8043492070646436053020) (lf 3825639449) (lf 3825639449)) (node (lf 981902380739748034) (lf 9371909862027747311674) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 1974505) (lf 747674507313201164) (lf 1974505) (lf 1974505))) (node (node (lf 50031738740763) (lf 3506559) (lf 50031738740763) (lf 50031738740763)) (node (lf 12819292335) (lf 7379517371482252951582) (lf 12819292335) (lf 12819292335)) (node (lf 16711885015) (lf 127554154496012) (lf 16711885015) (lf 16711885015)) (node (lf 9372063017957162926262) (lf 7305658328797149446158) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 1324083581899038754) (lf 7379382255796850196496) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 113812943986823) (lf 7600977385056530694184) (lf 113812943986823) (lf 113812943986823)) (node (lf 16980353229) (lf 891802896977936420) (lf 16980353229) (lf 16980353229)) (node (lf 17114816759) (lf 1107970178647736346) (lf 17114816759) (lf 17114816759)))) (node (node (node (lf 1188972293469110276) (lf 3522861) (lf 1098969576328544294) (lf 1188972293469110276)) (node (lf 16174686383) (lf 7895981166252251250712) (lf 16174686383) (lf 16174686383)) (node (lf 12322848423588720623630) (lf 9150512901047276126260) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 128108608430249) (lf 141302815080522) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 5436219409) (lf 3473761) (lf 1099005865581510724) (lf 5436219409)) (node (lf 1531963) (lf 7379481341585722294300) (lf 1531963) (lf 1531963)) (node (lf 121510330785989) (lf 8043735291414593568844) (lf 121510330785989) (lf 121510330785989)) (node (lf 68727329169461) (lf 7305793435686459179020) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10478020867438799962124) (lf 981891930814890000) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1564849) (lf 9371846796239801221150) (lf 1564849) (lf 1564849)) (node (lf 67626341195851) (lf 882794047180668942) (lf 67626341195851) (lf 67626341195851)) (node (lf 9445854497302812229816) (lf 1044942875219492878) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 128104447402149) (lf 7600770206279531741200) (lf 128104447402149) (lf 128104447402149)) (node (lf 128107132035269) (lf 9372062974519473537064) (lf 128107132035269) (lf 128107132035269)) (node (lf 17114587355) (lf 91270270042150) (lf 17114587355) (lf 17114587355)) (node (lf 3162371) (lf 1044946174559731738) (lf 3162371) (lf 3162371)))) (node (node (node (lf 42333143965709) (lf 3440961) (lf 1044946175365038118) (lf 42333143965709)) (node (lf 64325255864357) (lf 7896017195049270280216) (lf 64325255864357) (lf 64325255864357)) (node (lf 14966972559) (lf 9297996782744185028662) (lf 14966972559) (lf 14966972559)) (node (lf 16980517093) (lf 1157560360539963508) (lf 16980517093) (lf 16980517093))) (node (node (lf 98966516727940) (lf 3441009) (lf 1108013064970485830) (lf 98966516727940)) (node (lf 4094124061) (lf 8043618171436002656284) (lf 4094124061) (lf 4094124061)) (node (lf 65427317907527) (lf 9372081013107238862932) (lf 65427317907527) (lf 65427317907527)) (node (lf 9298276040563618513108) (lf 9076707888363561631756) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 122606218076303) (lf 927828389891956766) (lf 122606218076303) (lf 122606218076303)) (node (lf 581699) (lf 7600833269868454576168) (lf 581699) (lf 581699)) (node (lf 138003676356819) (lf 738678859909857306) (lf 138003676356819) (lf 138003676356819)) (node (lf 13946297033705294348346) (lf 9076743918260092289038) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 1523886) (lf 7379517363785671557136) (lf 1523886) (lf 1523886)) (node (lf 58829174300683) (lf 7527172396562072010796) (lf 58829174300683) (lf 58829174300683)) (node (lf 1056849) (lf 108862456250418) (lf 1056849) (lf 1056849)) (node (lf 3547567) (lf 7305658340891777351716) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1597575) (lf 3490073) (lf 9076680879959936892964) (lf 1597575)) (node (lf 1433647) (lf 5829873772398985314328) (lf 1433647) (lf 1433647)) (node (lf 100344237589254090412032012) (lf 8043618181331607306286) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 194620672196642) (lf 127556503216196) (lf 194620672196642) (lf 194620672196642))) (node (node (lf 25840603766799) (lf 3260747) (lf 909835981346619442) (lf 25840603766799)) (node (lf 12416639143) (lf 9372026936926361485336) (lf 12416639143) (lf 12416639143)) (node (lf 14027399313) (lf 8043681238323460374586) (lf 14027399313) (lf 14027399313)) (node (lf 17114652879) (lf 9002704739286475030540) (lf 17114652879) (lf 17114652879))) (node (node (lf 1515673) (lf 3244411) (lf 1108019664321953908) (lf 1515673)) (node (lf 4228341791) (lf 9372080982320913285148) (lf 4228341791) (lf 4228341791)) (node (lf 5973401685) (lf 1157515273583230988) (lf 5973401685) (lf 5973401685)) (node (lf 140204444672183) (lf 6125057700878335901710) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 10773132748219717271556) (lf 954875284275494988) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 7822338331541218279556) (lf 7822239234749645635624) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 8389369941) (lf 1098962980131733530) (lf 8389369941) (lf 8389369941)) (node (lf 14020102025499227422780) (lf 7453232287984164061210) (lf 14020102025499227422780) (lf 14020102025499227422780)))) (node (node (node (lf 11208351879) (lf 3260709) (lf 9224317882944665042980) (lf 11208351879)) (node (lf 3288719405) (lf 7527028270378879615000) (lf 3288719405) (lf 3288719405)) (node (lf 13758931085) (lf 7379535397975390371892) (lf 13758931085) (lf 13758931085)) (node (lf 16443547813) (lf 1157559257941311558) (lf 16443547813) (lf 16443547813))) (node (node (lf 113811198828687) (lf 3342675) (lf 1044943978355015748) (lf 113811198828687)) (node (lf 8120639513) (lf 9371657643955939688476) (lf 8120639513) (lf 8120639513)) (node (lf 1744981) (lf 9371927876426256826426) (lf 1744981) (lf 1744981)) (node (lf 16175145137) (lf 7748380185467472363532) (lf 16175145137) (lf 16175145137))) (node (node (lf 10404369013426501148682) (lf 711647910458277904) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 17114325167) (lf 7379535385880762466334) (lf 17114325167) (lf 17114325167)) (node (lf 14564368537) (lf 1098955283550339084) (lf 14564368537) (lf 14564368537)) (node (lf 66528305946681) (lf 9002758783581515202574) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 96218610196615) (lf 9371630615761105649680) (lf 96218610196615) (lf 96218610196615)) (node (lf 8486430125394151096454) (lf 9371864816135868874792) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 6376087639) (lf 909817295487451172) (lf 6376087639) (lf 6376087639)) (node (lf 17114783967) (lf 7748515301152875118618) (lf 17114783967) (lf 17114783967)))) (node (node (node (lf 1006739467) (lf 3195187) (lf 7453367402570055188518) (lf 1006739467)) (node (lf 16174686377) (lf 6862972505321892069400) (lf 16174686377) (lf 16174686377)) (node (lf 114912858300559) (lf 8043744285419708792884) (lf 114912858300559) (lf 114912858300559)) (node (lf 136905372803273) (lf 1107996567665557578) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 936845490254913678) (lf 3162467) (lf 9224471022924181962820) (lf 936845490254913678)) (node (lf 34638576115739) (lf 9150395794262824747036) (lf 34638576115739) (lf 34638576115739)) (node (lf 16443416787) (lf 9150539936938691559502) (lf 16443416787) (lf 16443416787)) (node (lf 1675407238955171892) (lf 9002893890470824935436) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 10537361549) (lf 774704900767768604) (lf 10537361549) (lf 10537361549)) (node (lf 1548465) (lf 8043735266125826129950) (lf 1548465) (lf 1548465)) (node (lf 50033349713947) (lf 1157533965415399438) (lf 50033349713947) (lf 50033349713947)) (node (lf 69827377979499) (lf 7453376396575170412558) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 128105521160357) (lf 7527028265980833103888) (lf 128105521160357) (lf 128105521160357)) (node (lf 1044949476249747652) (lf 9371756731943835041836) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 14967038111) (lf 1157533967026012198) (lf 14967038111) (lf 14967038111)) (node (lf 3227907) (lf 1044950572606308378) (lf 3227907) (lf 3227907)))) (node (node (node (lf 81000833945388945089052676) (lf 3547567) (lf 1044950573411614758) (lf 81000833945388945089052676)) (node (lf 11363716799950966136868) (lf 7896026202248525037592) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 5436465225) (lf 8043681236124437119030) (lf 5436465225) (lf 5436465225)) (node (lf 16174915757) (lf 6051171644292049518604) (lf 16174915757) (lf 16174915757))) (node (node (lf 116560313417860) (lf 3539313) (lf 9224480031222948347974) (lf 116560313417860)) (node (lf 8389107765) (lf 9371783744745506291740) (lf 8389107765) (lf 8389107765)) (node (lf 119311441748167) (lf 9372026973210245202010) (lf 119311441748167) (lf 119311441748167)) (node (lf 9298262528114529304756) (lf 1099005861823414284) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1318945) (lf 918828887084204067) (lf 1318945) (lf 1318945)) (node (lf 1630403) (lf 7379481348182792060968) (lf 1630403) (lf 1630403)) (node (lf 138003407855819) (lf 747682209196195866) (lf 138003407855819) (lf 138003407855819)) (node (lf 139105067229403) (lf 1126027459721904142) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 11068316686594672459788) (lf 7600896307069098344464) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 99740291179273090748661770) (lf 8043681230626878980140) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1827033) (lf 115459526115378) (lf 1827033) (lf 1827033)) (node (lf 3293449) (lf 9002758795676143108132) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 303109) (lf 3326235) (lf 1044943976207532068) (lf 303109)) (node (lf 11879702695) (lf 7379400274593406222360) (lf 11879702695) (lf 11879702695)) (node (lf 14027432139) (lf 9371846805035894243374) (lf 14027432139) (lf 14027432139)) (node (lf 1990887) (lf 1107993271278157892) (lf 1990887) (lf 1990887))) (node (node (lf 43433863536651) (lf 3391821) (lf 1126008766681628722) (lf 43433863536651)) (node (lf 16577388711) (lf 6346391615862070296604) (lf 16577388711) (lf 16577388711)) (node (lf 12470404365078758056002) (lf 8043699252721969889338) (lf 12470404365078758056002) (lf 12470404365078758056002)) (node (lf 139654084739278) (lf 7231862344203410636812) (lf 139654084739278) (lf 139654084739278))) (node (node (lf 1269787) (lf 3391869) (lf 1269787) (lf 1269787)) (node (lf 8523341879) (lf 6715389548831227346974) (lf 8523341879) (lf 8523341879)) (node (lf 5973385289) (lf 882794047046451212) (lf 5973385289) (lf 5973385289)) (node (lf 140204310421687) (lf 7453223274187839537166) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 125906229502117) (lf 963883575726948419) (lf 125906229502117) (lf 125906229502117)) (node (lf 1630279) (lf 8043618178033072422952) (lf 1630279) (lf 1630279)) (node (lf 8389369885) (lf 747687708901818404) (lf 8389369885) (lf 8389369885)) (node (lf 16980549853) (lf 9076545766473557393434) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 13356032135) (lf 3211559) (lf 9076897052742051069988) (lf 13356032135)) (node (lf 3288702993) (lf 9371702677753190219800) (lf 3288702993) (lf 3288702993)) (node (lf 44535523139655) (lf 7527172400960118521908) (lf 44535523139655) (lf 44535523139655)) (node (lf 15638257863) (lf 1157562556476244038) (lf 15638257863) (lf 15638257863))) (node (node (lf 927837191354318991) (lf 3424599) (lf 7748542345840383574084) (lf 927837191354318991)) (node (lf 16711622839) (lf 7600815248872875294748) (lf 16711622839) (lf 16711622839)) (node (lf 64327403610181) (lf 7896134315027861192776) (lf 64327403610181) (lf 64327403610181)) (node (lf 16846348531) (lf 9224119711366920847372) (lf 16846348531) (lf 16846348531))) (node (node (lf 120409073901723) (lf 837748700024881168) (lf 120409073901723) (lf 120409073901723)) (node (lf 516153) (lf 8043618172535514284062) (lf 516153) (lf 516153)) (node (lf 1794139) (lf 1157562552583929868) (lf 1794139) (lf 1794139)) (node (lf 13872528070710125068344) (lf 891790796242960398) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 1035927981531652230) (lf 6862891436130552741904) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 48933166964805) (lf 9371873823335123632168) (lf 48933166964805) (lf 48933166964805)) (node (lf 6376054863) (lf 127554354970657) (lf 6376054863) (lf 6376054863)) (node (lf 1056895) (lf 9224254827052323602458) (lf 1056895) (lf 1056895)))) (node (node (node (lf 5033287691) (lf 3326259) (lf 9076680881059448520742) (lf 5033287691)) (node (lf 1378131176279400482) (lf 7822203197156533583896) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 13893198023) (lf 9372026952319524274228) (lf 13893198023) (lf 13893198023)) (node (lf 9150666052579048063176) (lf 1126015366369067090) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 14295474329) (lf 3309923) (lf 9002920943954426413126) (lf 14295474329)) (node (lf 12685107355) (lf 8855256896282189807644) (lf 12685107355) (lf 12685107355)) (node (lf 16443482325) (lf 9372026966613175435342) (lf 16443482325) (lf 16443482325)) (node (lf 134706483601589) (lf 7748524300655548481548) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1302559) (lf 878304192388087836) (lf 1302559) (lf 1302559)) (node (lf 1515681) (lf 9150566932148176764958) (lf 1515681) (lf 1515681)) (node (lf 104576584825608357357961242) (lf 945833995731091470) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 68727732002875) (lf 9224263827654508593166) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 1044936279962468516) (lf 9371702673355143708688) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1663051) (lf 7822239236948668891180) (lf 1663051) (lf 1663051)) (node (lf 778333) (lf 945847189870624806) (lf 778333) (lf 778333)) (node (lf 3293443) (lf 1099005862762938394) (lf 3293443) (lf 3293443)))) (node (node (node (lf 95118293082253) (lf 3260741) (lf 1099005863568244774) (lf 95118293082253)) (node (lf 12685058213) (lf 7896044216647034552344) (lf 12685058213) (lf 12685058213)) (node (lf 5436448785) (lf 9150512902146787754038) (lf 5436448785) (lf 5436448785)) (node (lf 16980222125) (lf 7453124193896525578252) (lf 16980222125) (lf 16980222125))) (node (node (lf 12282175623) (lf 3211639) (lf 1099005865984163914) (lf 12282175623)) (node (lf 12685107381) (lf 9371846795140289593372) (lf 12685107381) (lf 12685107381)) (node (lf 16577667287) (lf 9372081028500401651824) (lf 16577667287) (lf 16577667287)) (node (lf 69827109511223) (lf 9224470992137856385036) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 270353) (lf 963865983540813870) (lf 270353) (lf 270353)) (node (lf 46734412161093) (lf 7895990182247599030312) (lf 46734412161093) (lf 46734412161093)) (node (lf 9224371956933029675210) (lf 882794047985975322) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 140204578660539) (lf 738675004639838234) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 12684992677) (lf 7822320286348798918672) (lf 12684992677) (lf 12684992677)) (node (lf 981897982156300482) (lf 9371864818334892130348) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 1810649) (lf 135247849472033) (lf 1810649) (lf 1810649)) (node (lf 3244301) (lf 891802890870865956) (lf 3244301) (lf 3244301)))))) (node (node (node (node (node (lf 286725) (lf 3326223) (lf 1107975676205875236) (lf 286725)) (node (lf 1417357) (lf 8043708236831480463376) (lf 1417357) (lf 1417357)) (node (lf 44535388921925) (lf 9371927868729675431980) (lf 44535388921925) (lf 44535388921925)) (node (lf 2105561) (lf 891820483057057825) (lf 2105561) (lf 2105561))) (node (node (lf 918820095555379332) (lf 3227975) (lf 9224480013630762303526) (lf 918820095555379332)) (node (lf 1499191) (lf 7822320290746845429784) (lf 1499191) (lf 1499191)) (node (lf 14027448521) (lf 9298140897932261146678) (lf 14027448521) (lf 14027448521)) (node (lf 138553767592108) (lf 6125012663782550487052) (lf 138553767592108) (lf 138553767592108))) (node (node (lf 100066162573446) (lf 3408249) (lf 9224480033421971603530) (lf 100066162573446)) (node (lf 12685058205) (lf 9371900838335818137628) (lf 12685058205) (lf 12685058205)) (node (lf 16577650899) (lf 141303619682337) (lf 16577650899) (lf 16577650899)) (node (lf 1684412239320891446) (lf 7231817309306648477710) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 303139) (lf 981891933365026870) (lf 303139) (lf 303139)) (node (lf 11953868503918561476612) (lf 7822230227550390878248) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 9224371956382669815962) (lf 1157536165243994138) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1144052310303523002) (lf 1044925283838492698) (lf 1144052310303523002) (lf 1144052310303523002)))) (node (node (node (lf 1155205) (lf 3522845) (lf 1044946175230820388) (lf 1155205)) (node (lf 11745419407) (lf 7379409281792660979736) (lf 11745419407) (lf 11745419407)) (node (lf 14832738507) (lf 9372026949020989390894) (lf 14832738507) (lf 14832738507)) (node (lf 16443580645) (lf 909835987185123398) (lf 16443580645) (lf 16443580645))) (node (node (lf 9961593105864873598986) (lf 3457359) (lf 127557442355250) (lf 9961593105864873598986)) (node (lf 3825655833) (lf 7526983236581629083676) (lf 3825655833) (lf 3825655833)) (node (lf 133605092925651) (lf 8043735281518988918842) (lf 133605092925651) (lf 133605092925651)) (node (lf 1657395039200477232) (lf 9002749775282748817420) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 50031738724379) (lf 3539325) (lf 50031738724379) (lf 50031738724379)) (node (lf 12819325103) (lf 8043564129339985739806) (lf 12819325103) (lf 12819325103)) (node (lf 8120901657) (lf 945844441829752844) (lf 8120901657) (lf 8120901657)) (node (lf 9372063017957968363702) (lf 9224110705267177717774) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1368103) (lf 1144052852273938499) (lf 1368103) (lf 1368103)) (node (lf 1468220762355195970) (lf 8043681228427855724584) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 14832804045) (lf 882795691481792545) (lf 14832804045) (lf 14832804045)) (node (lf 115457138711704186634616894) (lf 945840589646479386) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 4899151889) (lf 3391789) (lf 909818389160411174) (lf 4899151889)) (node (lf 11879702701) (lf 7527046284777389129752) (lf 11879702701) (lf 11879702701)) (node (lf 52232104501263) (lf 7896125296833490157620) (lf 52232104501263) (lf 52232104501263)) (node (lf 16577781959) (lf 127556905418785) (lf 16577781959) (lf 16577781959))) (node (node (lf 3288473615) (lf 3375457) (lf 9002956971651933814852) (lf 3288473615)) (node (lf 16711622825) (lf 8043555121041219354652) (lf 16711622825) (lf 16711622825)) (node (lf 119311307530437) (lf 9372062992111659581512) (lf 119311307530437) (lf 119311307530437)) (node (lf 68727597867093) (lf 127552744472588) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 119859250970779) (lf 954842291477438480) (lf 119859250970779) (lf 119859250970779)) (node (lf 96718788214909369626001440) (lf 7600959365160463040542) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 52232909905995) (lf 747686058359308302) (lf 52232909905995) (lf 52232909905995)) (node (lf 136905641238713) (lf 1125977980355887118) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 3288670247) (lf 6715326490739862650896) (lf 3288670247) (lf 3288670247)) (node (lf 128106595147973) (lf 9371909852132142661672) (lf 128106595147973) (lf 128106595147973)) (node (lf 8523603999) (lf 1157560355171254308) (lf 8523603999) (lf 8523603999)) (node (lf 2105597) (lf 9076689881661633511450) (lf 2105597) (lf 2105597)))) (node (node (node (lf 42334217674763) (lf 3350935) (lf 9002902911963730853926) (lf 42334217674763)) (node (lf 33538661834789) (lf 7527082313574408159256) (lf 33538661834789) (lf 33538661834789)) (node (lf 14966972615) (lf 7822257256844736544822) (lf 14966972615) (lf 14966972615)) (node (lf 9150666052578913616040) (lf 141303754850422) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 14295474309) (lf 3285391) (lf 9076743949046417866822) (lf 14295474309)) (node (lf 1126004373065261210) (lf 7527109337371195686940) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 52232641470535) (lf 9371927890719907987540) (lf 52232641470535) (lf 52232641470535)) (node (lf 139104664461493) (lf 7748542315054057996300) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10551960982613844549646) (lf 878301993499017246) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 9445588753034933305504) (lf 9372080983420424912926) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 138003542139083) (lf 1107974028549603342) (lf 138003542139083) (lf 138003542139083)) (node (lf 67627146502203) (lf 9224281842053018107918) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 12483674284) (lf 8043591143241168617488) (lf 12483674284) (lf 12483674284)) (node (lf 50032947060747) (lf 7527109346167288709164) (lf 50032947060747) (lf 50032947060747)) (node (lf 761889) (lf 1157560355305472038) (lf 761889) (lf 761889)) (node (lf 3449251) (lf 9224480007033692536858) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1161964990027087876) (lf 3375385) (lf 7748515306650433257508) (lf 1161964990027087876)) (node (lf 103915460010125) (lf 9372026932528314974224) (lf 103915460010125) (lf 103915460010125)) (node (lf 44535388872717) (lf 7896026214343152943150) (lf 44535388872717) (lf 44535388872717)) (node (lf 9445732885817342951584) (lf 945863682545041476) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 1171471) (lf 3162443) (lf 127556502716466) (lf 1171471)) (node (lf 65425170161715) (lf 7822338305145354944536) (lf 65425170161715) (lf 65425170161715)) (node (lf 16174948557) (lf 9372062982216054931510) (lf 16174948557) (lf 16174948557)) (node (lf 17114734799) (lf 7453178237092054122508) (lf 17114734799) (lf 17114734799))) (node (node (lf 117659959279750) (lf 3539321) (lf 9076897078030818508882) (lf 117659959279750)) (node (lf 16980091037) (lf 9371927859933582409756) (lf 16980091037) (lf 16980091037)) (node (lf 16577650887) (lf 725164211797442572) (lf 16577650887) (lf 16577650887)) (node (lf 136905775538359) (lf 9002704740385986658318) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 29140078370853) (lf 981891933633462330) (lf 29140078370853) (lf 29140078370853)) (node (lf 125908377247941) (lf 6863008542915004121128) (lf 125908377247941) (lf 125908377247941)) (node (lf 8389369947) (lf 141302814687258) (lf 8389369947) (lf 8389369947)) (node (lf 14020102025499227619420) (lf 747682203894595610) (lf 14020102025499227619420) (lf 14020102025499227619420)))) (node (node (node (lf 1613957) (lf 3522847) (lf 1044950573277397028) (lf 1613957)) (node (lf 1433743) (lf 6641584554839210524696) (lf 1433743) (lf 1433743)) (node (lf 14027432077) (lf 7527091336166825705524) (lf 14027432077) (lf 14027432077)) (node (lf 1876165) (lf 1157540566243360838) (lf 1876165) (lf 1876165))) (node (node (lf 113811198713999) (lf 3227987) (lf 137454523727922) (lf 113811198713999)) (node (lf 8120639541) (lf 8855148809891132719132) (lf 8120639541) (lf 8120639541)) (node (lf 1089988771796639938) (lf 8855419042361449857082) (lf 1089988771796639938) (lf 1089988771796639938)) (node (lf 1974481) (lf 7231871351402665394188) (lf 1974481) (lf 1974481))) (node (node (lf 50031738707979) (lf 3539327) (lf 50031738707979) (lf 50031738707979)) (node (lf 12819292319) (lf 7527091324072197799966) (lf 12819292319) (lf 12819292319)) (node (lf 14564384921) (lf 127552745119756) (lf 14564384921) (lf 14564384921)) (node (lf 9372058511608756486326) (lf 7453232281387094294542) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1324087979945549858) (lf 7600743184681767469072) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 127008023060679) (lf 7822338313941447966760) (lf 127008023060679) (lf 127008023060679)) (node (lf 14832738461) (lf 891802894830452772) (lf 14832738461) (lf 14832738461)) (node (lf 140204578889919) (lf 1125984577425653786) (lf 140204578889919) (lf 140204578889919)))) (node (node (node (lf 1188989885655154692) (lf 3359023) (lf 1107976775717503014) (lf 1188989885655154692)) (node (lf 11879686313) (lf 9371720692151699734552) (lf 11879686313) (lf 11879686313)) (node (lf 12322848423588720590862) (lf 9298086853637220974644) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 136905372803301) (lf 1098989367538040865) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 82209907429036952849072140) (lf 3490145) (lf 1108013064836268100) (lf 82209907429036952849072140)) (node (lf 33539064487963) (lf 8043564128240474112028) (lf 33539064487963) (lf 33539064487963)) (node (lf 14832804051) (lf 9150539935839179931724) (lf 14832804051) (lf 14832804051)) (node (lf 1675407239156768852) (lf 7453367388276404027404) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 10478164982626875817996) (lf 819738699561877528) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1564833) (lf 7822338308443889827870) (lf 1564833) (lf 1564833)) (node (lf 52232909840411) (lf 1157532865903755278) (lf 52232909840411) (lf 52232909840411)) (node (lf 9445854497302006923448) (lf 9002893891570336563214) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 128104984289447) (lf 8043492064049366286352) (lf 128104984289447) (lf 128104984289447)) (node (lf 128107668906181) (lf 9372080988917983051816) (lf 128107668906181) (lf 128107668906181)) (node (lf 14967070879) (lf 141298384650278) (lf 14967070879) (lf 14967070879)) (node (lf 3187075) (lf 9002920919765170602010) (lf 3187075) (lf 3187075)))) (node (node (node (lf 42334217707533) (lf 3473729) (lf 9002920926362240368678) (lf 42334217707533)) (node (lf 64325524299813) (lf 9371756720948718764056) (lf 64325524299813) (lf 64325524299813)) (node (lf 8191291231262545068174) (lf 9371783759039157452854) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16175112397) (lf 1157562559563251828) (lf 16175112397) (lf 16175112397))) (node (node (lf 116558702772356) (lf 3457393) (lf 1126027463480000582) (lf 116558702772356)) (node (lf 8389107771) (lf 8855274910680699322396) (lf 8389107771) (lf 8389107771)) (node (lf 12617996333166656897094) (lf 9372026971011221946454) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 9298276040563618513076) (lf 9224281840953506480140) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 12819095695) (lf 963857187447791646) (lf 12819095695) (lf 12819095695)) (node (lf 614467) (lf 7822194198753371848744) (lf 614467) (lf 614467)) (node (lf 122610245066907) (lf 1157515274522755098) (lf 122610245066907) (lf 122610245066907)) (node (lf 13946306040904549089338) (lf 9224317870850037137422) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 1417261) (lf 8043600150440423374864) (lf 1417261) (lf 1417261)) (node (lf 58829979607051) (lf 7600959372857044434988) (lf 58829979607051) (lf 58829979607051)) (node (lf 663585) (lf 108860308766770) (lf 663585) (lf 663585)) (node (lf 3383707) (lf 7453232293481722200100) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 13020217476) (lf 3522841) (lf 9224254832549881741348) (lf 13020217476)) (node (lf 26941189316623) (lf 6420169582758764707864) (lf 26941189316623) (lf 26941189316623)) (node (lf 12249052440094493458444) (lf 7527172397661583638574) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 1892581) (lf 141302815031364) (lf 1892581) (lf 1892581))) (node (node (lf 43432789811215) (lf 3293515) (lf 945864778902454322) (lf 43432789811215)) (node (lf 16577405111) (lf 9372062965723380514840) (lf 16577405111) (lf 16577405111)) (node (lf 16174948497) (lf 9371846811632964010042) (lf 16174948497) (lf 16174948497)) (node (lf 17114652847) (lf 9076491715581447454732) (lf 17114652847) (lf 17114652847))) (node (node (lf 1777817) (lf 3277179) (lf 1126034062831468660) (lf 1777817)) (node (lf 8523341883) (lf 6862945487022662680606) (lf 8523341883) (lf 8523341883)) (node (lf 5973401673) (lf 747686058225090572) (lf 5973401673) (lf 5973401673)) (node (lf 136905775440055) (lf 738668407570071566) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 10773132750418740527108) (lf 981896882039767116) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 8412634141899923931268) (lf 7896026211044618059816) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6241820701) (lf 1107974029354909722) (lf 6241820701) (lf 6241820701)) (node (lf 14020102025498824769596) (lf 7748380193164053757978) (lf 14020102025498824769596) (lf 14020102025498824769596)))) (node (node (node (lf 13355835527) (lf 3309861) (lf 1099005863434027044) (lf 13355835527)) (node (lf 3288719401) (lf 7600815246673852039192) (lf 3288719401) (lf 3288719401)) (node (lf 14832738445) (lf 7896044232040197341236) (lf 14832738445) (lf 14832738445)) (node (lf 15369543845) (lf 1107994370789785670) (lf 15369543845) (lf 15369543845))) (node (node (lf 783713206245908614) (lf 3391829) (lf 9002902928456405270596) (lf 783713206245908614)) (node (lf 12416639157) (lf 6862945485923151052828) (lf 12416639157) (lf 12416639157)) (node (lf 48933972369477) (lf 9372062984415078187066) (lf 48933972369477) (lf 48933972369477)) (node (lf 16577896691) (lf 1044926382410612748) (lf 16577896691) (lf 16577896691))) (node (node (lf 102815008792731) (lf 774698303698001936) (lf 102815008792731) (lf 102815008792731)) (node (lf 17114325151) (lf 7527109338470707314718) (lf 17114325151) (lf 17114325151)) (node (lf 16711885001) (lf 1157559254048997388) (lf 16711885001) (lf 16711885001)) (node (lf 13872528070710259515448) (lf 9076545759876487626766) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 100617059360903) (lf 5829873768000938803216) (lf 100617059360903) (lf 100617059360903)) (node (lf 8486466154191170060422) (lf 7822347321140702724136) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 6376087631) (lf 909817293339967524) (lf 6376087631) (lf 6376087631)) (node (lf 17114783935) (lf 1044942876024799258) (lf 17114783935) (lf 17114783935)))) (node (node (node (lf 1812045835) (lf 3227955) (lf 7748515307749944885286) (lf 1812045835)) (node (lf 16174686353) (lf 7379481339386699038744) (lf 16174686353) (lf 16174686353)) (node (lf 14027448519) (lf 9150548929844295155764) (lf 14027448519) (lf 14027448519)) (node (lf 136905372803241) (lf 127557443002450) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 936845490254913676) (lf 3195235) (lf 9224480030123436720196) (lf 936845490254913676)) (node (lf 67624193450011) (lf 6863008536317934354460) (lf 67624193450011) (lf 67624193450011)) (node (lf 14564368581) (lf 9298113889528636407886) (lf 14564368581) (lf 14564368581)) (node (lf 139104933028083) (lf 9076680866765797359628) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 14832345243) (lf 783712101566103580) (lf 14832345243) (lf 14832345243)) (node (lf 1548449) (lf 9371900839435329765406) (lf 1548449) (lf 1548449)) (node (lf 67626072694811) (lf 909815644944941070) (lf 67626072694811) (lf 67626072694811)) (node (lf 69827377979483) (lf 7748524301755060109326) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 828759099802173604) (lf 7600815242275805528080) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1044953874296258756) (lf 6863008545114027376684) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 17114587343) (lf 909818389160312865) (lf 17114587343) (lf 17114587343)) (node (lf 3252619) (lf 9002956948562189631514) (lf 3252619) (lf 3252619)))) (node (node (node (lf 81000834017446539126980612) (lf 3178821) (lf 9002956955159259398182) (lf 81000834017446539126980612)) (node (lf 12416622757) (lf 8043600154838469885976) (lf 12416622757) (lf 12416622757)) (node (lf 7583965263) (lf 9371846809433940754486) (lf 7583965263) (lf 7583965263)) (node (lf 16980418765) (lf 6124958620587021942796) (lf 16980418765) (lf 16980418765))) (node (node (lf 10671562887) (lf 3178869) (lf 1044950575827533898) (lf 10671562887)) (node (lf 4094009373) (lf 7527172387765978988572) (lf 4094009373) (lf 4094009373)) (node (lf 135804250415315) (lf 9372063002007264231514) (lf 135804250415315) (lf 135804250415315)) (node (lf 9298276040562678857908) (lf 1108013061078171660) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 270367) (lf 819750794189783086) (lf 270367) (lf 270367)) (node (lf 1663171) (lf 7527055300772736909352) (lf 1663171) (lf 1663171)) (node (lf 120410684874907) (lf 1157516374034399258) (lf 120410684874907) (lf 120410684874907)) (node (lf 139105067229371) (lf 9076897040647423164430) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 11879686309) (lf 8043618164838932889616) (lf 11879686309) (lf 11879686309)) (node (lf 99740291233316286277107722) (lf 9371846803936382615596) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1827025) (lf 141301337702450) (lf 1827025) (lf 1827025)) (node (lf 3326217) (lf 9076545771971115532324) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 565253) (lf 3375389) (lf 9002902910864219226148) (lf 565253)) (node (lf 11879702671) (lf 8043483061248158040088) (lf 11879702671) (lf 11879702671)) (node (lf 114912724082829) (lf 8043708253324154880046) (lf 114912724082829) (lf 114912724082829)) (node (lf 1892547) (lf 1157560357318737988) (lf 1892547) (lf 1892547))) (node (node (lf 43433863667727) (lf 3457357) (lf 945866977925742642) (lf 43433863667727)) (node (lf 1107989974287311014) (lf 6420178592157042720796) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 1522263958689046594) (lf 9371864826031473524794) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 139654084739246) (lf 7305649320498383061004) (lf 139654084739246) (lf 139654084739246))) (node (node (lf 17044376608779) (lf 3416479) (lf 17044376608779) (lf 17044376608779)) (node (lf 4228243487) (lf 6862963501421172195358) (lf 4228243487) (lf 4228243487)) (node (lf 8120901717) (lf 891801246301208588) (lf 8120901717) (lf 8120901717)) (node (lf 135805995245751) (lf 7748371179367729233934) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1026919682631073957) (lf 1117012567442522202) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 47834058006599) (lf 7527172394363048755240) (lf 47834058006599) (lf 47834058006599)) (node (lf 14832853205) (lf 1157516374705487908) (lf 14832853205) (lf 14832853205)) (node (lf 16980549821) (lf 9224119719063502241818) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 1677860869) (lf 3227943) (lf 9224471005331995918372) (lf 1677860869)) (node (lf 7583703085) (lf 6420241640352802766872) (lf 7583703085) (lf 7583703085)) (node (lf 44535523139599) (lf 7600959377255090946100) (lf 44535523139599) (lf 44535523139599)) (node (lf 15638257831) (lf 945866977925742625) (lf 15638257831) (lf 15638257831))) (node (node (lf 927837191354310790) (lf 3539287) (lf 1044946177378304068) (lf 927837191354310790)) (node (lf 12416622761) (lf 8043537106642709839900) (lf 12416622761) (lf 12416622761)) (node (lf 64327672045637) (lf 9371873840927309676616) (lf 64327672045637) (lf 64327672045637)) (node (lf 16577880275) (lf 882782497342373900) (lf 16577880275) (lf 16577880275))) (node (node (lf 102265185861787) (lf 900799095143686160) (lf 102265185861787) (lf 102265185861787)) (node (lf 516145) (lf 8855274911780210950174) (lf 516145) (lf 516145)) (node (lf 51133398278219) (lf 725164211931660302) (lf 51133398278219) (lf 51133398278219)) (node (lf 136905775554793) (lf 909805195020877838) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1384489) (lf 7379400270195359711248) (lf 1384489) (lf 1384489)) (node (lf 4899528773) (lf 7896161319033439420456) (lf 4899528773) (lf 4899528773)) (node (lf 8523604055) (lf 141302814769188) (lf 8523604055) (lf 8523604055)) (node (lf 1056893) (lf 7453376403172240179226) (lf 1056893) (lf 1056893)))) (node (node (node (lf 5033385995) (lf 3391797) (lf 9224254833649393369126) (lf 5033385995)) (node (lf 1378133375302656034) (lf 9371729699350954491928) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 113813078204559) (lf 9372062981116543303732) (lf 113813078204559) (lf 113813078204559)) (node (lf 9150666052579048063144) (lf 1157562557281550418) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 12147957893) (lf 3342691) (lf 9076707920249398837318) (lf 12147957893)) (node (lf 16845873339) (lf 9150404801462079504412) (lf 16845873339) (lf 16845873339)) (node (lf 16443416773) (lf 9298276019115222040654) (lf 16443416773) (lf 16443416773)) (node (lf 139104933028053) (lf 1044943974596919308) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 52228882915343) (lf 918820090991108124) (lf 52228882915343) (lf 52228882915343)) (node (lf 2105529) (lf 9298140884738121613342) (lf 2105529) (lf 2105529)) (node (lf 104576584825608357357895706) (lf 127554154512398) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 68727731871803) (lf 7748542316153569624078) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 1044936280432255142) (lf 7379472327789397770256) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 50033081294923) (lf 8043600165833586163756) (lf 50033081294923) (lf 50033081294923)) (node (lf 778329) (lf 1157540564095877158) (lf 778329) (lf 778329)) (node (lf 3318163) (lf 1108013062017695770) (lf 3318163) (lf 3318163)))) (node (node (node (lf 112710479126669) (lf 3293509) (lf 1108013062823002150) (lf 112710479126669)) (node (lf 134702859460773) (lf 8043618169236979400728) (lf 134702859460773) (lf 134702859460773)) (node (lf 7583965257) (lf 9371900852629469298742) (lf 7583965257) (lf 7583965257)) (node (lf 138554573095116) (lf 7748272099076415275020) (lf 138554573095116) (lf 138554573095116))) (node (node (lf 14429659271) (lf 3252619) (lf 1108013065238921290) (lf 14429659271)) (node (lf 12685107373) (lf 7822338307344378200092) (lf 12685107373) (lf 12685107373)) (node (lf 122609976631495) (lf 9372081032898448162936) (lf 122609976631495) (lf 122609976631495)) (node (lf 66528440148023) (lf 9224479999337111142412) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1319071) (lf 981880382318731310) (lf 1319071) (lf 1319071)) (node (lf 46734412128261) (lf 9371729708147047514152) (lf 46734412128261) (lf 46734412128261)) (node (lf 8191345281055680184474) (lf 1157532866709061658) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1144052860663513306) (lf 7231862351899992031258) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 11611185293) (lf 7896107262643771342864) (lf 11611185293) (lf 11611185293)) (node (lf 113263389532354) (lf 8043708252224643252268) (lf 113263389532354) (lf 113263389532354)) (node (lf 1810641) (lf 135250735710258) (lf 1810641) (lf 1810641)) (node (lf 3293453) (lf 909817289648783396) (lf 3293453) (lf 3293453)))))) (node (node (node (node (node (lf 548869) (lf 3375377) (lf 1125990074983792676) (lf 548869)) (node (lf 97318390243469) (lf 9371873810140984098832) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535388921869) (lf 9372026947921477763116) (lf 44535388921869) (lf 44535388921869)) (node (lf 1777825) (lf 891820489163980868) (lf 1777825) (lf 1777825))) (node (node (lf 918828891648401540) (lf 3260743) (lf 891820483057057842) (lf 918828891648401540)) (node (lf 31339772796967) (lf 7896107267041817853976) (lf 31339772796967) (lf 31339772796967)) (node (lf 16174948559) (lf 9371927874227233570870) (lf 16174948559) (lf 16174948559)) (node (lf 17114734823) (lf 693631311784656908) (lf 17114734823) (lf 17114734823))) (node (node (lf 117658348617862) (lf 3424633) (lf 1099005866521034834) (lf 117658348617862)) (node (lf 16980091061) (lf 8855419025868775440412) (lf 16980091061) (lf 16980091061)) (node (lf 135804653068487) (lf 134151224172660) (lf 135804653068487) (lf 135804653068487)) (node (lf 1684415537855774774) (lf 7305604285601620901902) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 319523) (lf 1144021519950659638) (lf 319523) (lf 319523)) (node (lf 117111747322053) (lf 7896017203845363302440) (lf 117111747322053) (lf 117111747322053)) (node (lf 1810525) (lf 945844442769276954) (lf 1810525) (lf 1810525)) (node (lf 2072701) (lf 9002749782979330211866) (lf 2072701) (lf 2072701)))) (node (node (node (lf 11074117765) (lf 3359007) (lf 9002920925262728740900) (lf 11074117765)) (node (lf 1433767) (lf 8043492068447412797464) (lf 1433767) (lf 1433767)) (node (lf 121509793849485) (lf 9372062977818008420398) (lf 121509793849485) (lf 121509793849485)) (node (lf 15638241477) (lf 909835985037639750) (lf 15638241477) (lf 15638241477))) (node (node (lf 87420906365063) (lf 3539279) (lf 1108000964973576242) (lf 87420906365063)) (node (lf 8120639543) (lf 7600770212876601507868) (lf 8120639543) (lf 8120639543)) (node (lf 133605361361107) (lf 9371900854828492554298) (lf 133605361361107) (lf 133605361361107)) (node (lf 1657395039200477232) (lf 9076536751577721241612) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 32437673615371) (lf 3359103) (lf 32437673615371) (lf 32437673615371)) (node (lf 12819325087) (lf 8043591150937750011934) (lf 12819325087) (lf 12819325087)) (node (lf 14564384981) (lf 1157540562351046668) (lf 14564384981) (lf 14564384981)) (node (lf 9372063017957968232630) (lf 747675606824828942) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 30239724216359) (lf 1144052856904466556) (lf 30239724216359) (lf 30239724216359)) (node (lf 1468220762757849154) (lf 8855337967672552390696) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 16980353237) (lf 882795695575695396) (lf 16980353237) (lf 16980353237)) (node (lf 14093889002893577273406) (lf 127553683996698) (lf 14093889002893577273406) (lf 14093889002893577273406)))) (node (node (node (lf 4899282961) (lf 3457325) (lf 945847186716246054) (lf 4899282961)) (node (lf 11879702697) (lf 7600833261072361553944) (lf 11879702697) (lf 11879702697)) (node (lf 12322848423588720623686) (lf 9371864822732938641460) (lf 12322848423588720623686) (lf 12322848423588720623686)) (node (lf 16577781927) (lf 127556906131530) (lf 16577781927) (lf 16577781927))) (node (node (lf 5435957263) (lf 3408225) (lf 9076743947946906239044) (lf 5435957263)) (node (lf 16711622809) (lf 9297933718055750565916) (lf 16711622809) (lf 16711622809)) (node (lf 134704738771155) (lf 9372081006510169096264) (lf 134704738771155) (lf 134704738771155)) (node (lf 68727597867061) (lf 1098955282677383180) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1286173) (lf 963849490866397200) (lf 1286173) (lf 1286173)) (node (lf 1564861) (lf 7896107270340352737310) (lf 1564861) (lf 1564861)) (node (lf 67626341195859) (lf 1157516373229092878) (lf 67626341195859) (lf 67626341195859)) (node (lf 9445854497302812360920) (lf 7305793436785970806798) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 97318121824421) (lf 6862900443329807499280) (lf 97318121824421) (lf 97318121824421)) (node (lf 128107132035271) (lf 9371927866530652176424) (lf 128107132035271) (lf 128107132035271)) (node (lf 14967070935) (lf 1125990077601628196) (lf 14967070935) (lf 14967070935)) (node (lf 2105593) (lf 9224263834251578359834) (lf 2105593) (lf 2105593)))) (node (node (node (lf 15944059559941) (lf 3375425) (lf 9224263840848648126502) (lf 15944059559941)) (node (lf 64325524299827) (lf 7600869289869380583448) (lf 64325524299827) (lf 64325524299827)) (node (lf 122609439662223) (lf 7896044233139708969014) (lf 122609439662223) (lf 122609439662223)) (node (lf 8255266891) (lf 141304023285882) (lf 8255266891) (lf 8255266891))) (node (node (lf 14295670941) (lf 3375473) (lf 9224317901636362715206) (lf 14295670941)) (node (lf 4094124085) (lf 7600896313666168111132) (lf 4094124085) (lf 4094124085)) (node (lf 65427317907539) (lf 9372026969911710318676) (lf 65427317907539) (lf 65427317907539)) (node (lf 139104664330421) (lf 1044946173620207628) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10671579279) (lf 837756396606275614) (lf 10671579279) (lf 10671579279)) (node (lf 1597507) (lf 7379472340983537303592) (lf 1597507) (lf 1597507)) (node (lf 121510733373595) (lf 1157560353694859278) (lf 121510733373595) (lf 121510733373595)) (node (lf 13946306041455445885018) (lf 1044950571801001998) (lf 13946306041455445885018) (lf 13946306041455445885018))) (node (node (lf 1425580) (lf 9150395787665754980368) (lf 1425580) (lf 1425580)) (node (lf 58829040082955) (lf 8043618180232095678508) (lf 58829040082955) (lf 58829040082955)) (node (lf 729169) (lf 1157562554328760358) (lf 729169) (lf 729169)) (node (lf 3482023) (lf 747687701452734500) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1106053) (lf 3408153) (lf 1044942876695887908) (lf 1106053)) (node (lf 12684992677) (lf 9372062961325334003728) (lf 12684992677) (lf 12684992677)) (node (lf 51132458639373) (lf 9150404811357684154414) (lf 51132458639373) (lf 51132458639373)) (node (lf 876611) (lf 127556502716449) (lf 876611) (lf 876611))) (node (node (lf 17043571204107) (lf 3195211) (lf 1107993268392067122) (lf 17043571204107)) (node (lf 65424633258023) (lf 9371873814539030609944) (lf 65424633258023) (lf 65424633258023)) (node (lf 14027432081) (lf 9372080996614564446262) (lf 14027432081) (lf 14027432081)) (node (lf 17114734767) (lf 7748326142271943819276) (lf 17114734767) (lf 17114734767))) (node (node (lf 1253401) (lf 3187075) (lf 9224471030620763357266) (lf 1253401)) (node (lf 4228341815) (lf 9372026939125384740892) (lf 4228341815) (lf 4228341815)) (node (lf 9076798002144061571270) (lf 1157509776025010188) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 140204444672231) (lf 9076491716680959082510) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 10773132750418941878306) (lf 1144024264971190339) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 117111747289221) (lf 7379517376979811090472) (lf 117111747289221) (lf 117111747289221)) (node (lf 6241869853) (lf 1098962979258638362) (lf 6241869853) (lf 6241869853)) (node (lf 14020102025499227619388) (lf 7231871359099246788634) (lf 14020102025499227619388) (lf 14020102025499227619388)))) (node (node (node (lf 13221798021) (lf 3178789) (lf 9002956954059747770404) (lf 13221798021)) (node (lf 12819226791) (lf 6715371531134182948888) (lf 12819226791) (lf 12819226791)) (node (lf 14832738501) (lf 7600878312461798129716) (lf 14832738501) (lf 14832738501)) (node (lf 1876133) (lf 127556637696070) (lf 1876133) (lf 1876133))) (node (node (lf 113810124955783) (lf 3277139) (lf 7453376426261984362564) (lf 113810124955783)) (node (lf 3825541145) (lf 9150296715071022415900) (lf 3825541145) (lf 3825541145)) (node (lf 1089990970819895490) (lf 9150566947541339553850) (lf 1089990970819895490) (lf 1089990970819895490)) (node (lf 1974449) (lf 7305658327697637818380) (lf 1974449) (lf 1974449))) (node (node (lf 10404368998033204142090) (lf 702640709056036880) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 17114325175) (lf 7600878300367170224158) (lf 17114325175) (lf 17114325175)) (node (lf 14564368585) (lf 141302814572556) (lf 14564368585) (lf 14564368585)) (node (lf 2039929) (lf 7748380186566983991310) (lf 2039929) (lf 2039929))) (node (node (lf 1324087980348203042) (lf 7822104113566684741648) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 8486466157489772093634) (lf 7896125290236420390952) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16980353181) (lf 1157533966891794468) (lf 16980353181) (lf 16980353181)) (node (lf 17114816735) (lf 7305793443383040573466) (lf 17114816735) (lf 17114816735)))) (node (node (node (lf 1188989886728896516) (lf 3457327) (lf 1125991174495420454) (lf 1188989886728896516)) (node (lf 11879686289) (lf 6641611576436974796824) (lf 11879686289) (lf 11879686289)) (node (lf 114912858300615) (lf 8043735278220454035508) (lf 114912858300615) (lf 114912858300615)) (node (lf 136904835899593) (lf 1098989368410800202) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 792721505079378060) (lf 3514795) (lf 1126027463345782852) (lf 792721505079378060)) (node (lf 67624059232307) (lf 6862999529118679597084) (lf 67624059232307) (lf 67624059232307)) (node (lf 134704470319301) (lf 9372062994310682837068) (lf 134704470319301) (lf 134704470319301)) (node (lf 1675407239156768820) (lf 7748515293456293724172) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 10478164998020239958042) (lf 981891931351760920) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 2105535) (lf 8043699237328807100446) (lf 2105535) (lf 2105535)) (node (lf 67626341195803) (lf 891801246435426318) (lf 67626341195803) (lf 67626341195803)) (node (lf 9445854496202495295672) (lf 9076680867865308987406) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 128105521160359) (lf 6862945479326081286160) (lf 128105521160359) (lf 128105521160359)) (node (lf 8560262142083443769540) (lf 7379508371979579588652) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 14967038159) (lf 882796797234806822) (lf 14967038159) (lf 14967038159)) (node (lf 3195139) (lf 9076707896060143026202) (lf 3195139) (lf 3195139)))) (node (node (node (lf 42334217805837) (lf 3506497) (lf 9076707902657212792870) (lf 42334217805837)) (node (lf 11363464596172608782372) (lf 7379517368183718068248) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 1712209) (lf 7822320307239519846454) (lf 1712209) (lf 1712209)) (node (lf 16980517069) (lf 1157562559697469558) (lf 16980517069) (lf 16980517069))) (node (node (lf 116560313417880) (lf 3482023) (lf 9076897071433748742214) (lf 116560313417880)) (node (lf 4094074925) (lf 9150422815860589019164) (lf 4094074925) (lf 4094074925)) (node (lf 12618104422856315822162) (lf 9372062999808240975958) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 9298276040563618382004) (lf 1044950571666784268) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 14966579343) (lf 981891931754414110) (lf 14966579343) (lf 14966579343)) (node (lf 680003) (lf 7895981175048344272936) (lf 680003) (lf 680003)) (node (lf 138003676356811) (lf 747682203089248282) (lf 138003676356811) (lf 138003676356811)) (node (lf 140204713140467) (lf 1099005861957632014) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 26941055082509) (lf 9371765723749927010320) (lf 26941055082509) (lf 26941055082509)) (node (lf 99740291233317385855918146) (lf 7822320301741961707564) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 106390194915959185433296928) (lf 141300532297778) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3178761) (lf 7748380198661611896868) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1089541) (lf 3244315) (lf 7453376408669798318116) (lf 1089541)) (node (lf 1360121175547961358) (lf 6715317487938654404632) (lf 1360121175547961358) (lf 1360121175547961358)) (node (lf 12249052440094493409292) (lf 7600959373956556062766) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 1990885) (lf 1157559257807093828) (lf 1990885) (lf 1990885))) (node (node (lf 43433863553039) (lf 3342667) (lf 127556636950578) (lf 43433863553039)) (node (lf 12819292327) (lf 9372080980121890029592) (lf 12819292327) (lf 12819292327)) (node (lf 1728595) (lf 7822338323837052616762) (lf 1728595) (lf 1728595)) (node (lf 15503843503) (lf 6125057699778824273932) (lf 15503843503) (lf 15503843503))) (node (node (lf 14564139161) (lf 3309947) (lf 1126035162343096438) (lf 14564139161)) (node (lf 4228309039) (lf 7379454321087469649950) (lf 4228309039) (lf 4228309039)) (node (lf 8120901719) (lf 1157516373094875148) (lf 8120901719) (lf 8120901719)) (node (lf 136905775308983) (lf 7231862345302922264590) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 99517413531813) (lf 1144026463994478627) (lf 99517413531813) (lf 99517413531813)) (node (lf 8412670170696942895236) (lf 9371765736944066543656) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 8389369933) (lf 1157560354500165658) (lf 8389369933) (lf 8389369933)) (node (lf 16980599029) (lf 1044926383350136858) (lf 16980599029) (lf 16980599029)))) (node (node (node (lf 1368199) (lf 3326245) (lf 1108013062688784420) (lf 1368199)) (node (lf 3288719377) (lf 7822176175558769311768) (lf 3288719377) (lf 3288719377)) (node (lf 8117504253868195217548) (lf 8043618184630142189620) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1908967) (lf 1157560357452955718) (lf 1908967) (lf 1908967))) (node (node (lf 927828394321764486) (lf 3424597) (lf 9076689904751377694788) (lf 927828394321764486)) (node (lf 12416639145) (lf 7379454319987958022172) (lf 12416639145) (lf 12416639145)) (node (lf 51132995625029) (lf 9372080998813587701818) (lf 51132995625029) (lf 51132995625029)) (node (lf 16846332147) (lf 9002758782482003574796) (lf 16846332147) (lf 16846332147))) (node (node (lf 120407194837147) (lf 783705504496336912) (lf 120407194837147) (lf 120407194837147)) (node (lf 9371806279240076607646) (lf 7600896314765679738910) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 14564270233) (lf 1107974028415385612) (lf 14564270233) (lf 14564270233)) (node (lf 113643749955258445950812216) (lf 9224119712466432475150) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1035923583082487942) (lf 6198808649475800924176) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 8486466157489704943750) (lf 7896134297435675148328) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8523604059) (lf 945846087204503585) (lf 8523604059) (lf 8523604059)) (node (lf 9445881521099733975230) (lf 9002893898167406329882) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 5033271307) (lf 3277107) (lf 1044942876830105638) (lf 5033271307)) (node (lf 32439284441139) (lf 7527055291976643887128) (lf 32439284441139) (lf 32439284441139)) (node (lf 114912858267791) (lf 9371909858729212428340) (lf 114912858267791) (lf 114912858267791)) (node (lf 132506789159081) (lf 141302815146066) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 10537345157) (lf 3228003) (lf 7748542346939895201862) (lf 10537345157)) (node (lf 67623924949019) (lf 7527091322972686172188) (lf 67623924949019) (lf 67623924949019)) (node (lf 16443449557) (lf 9298140911126400680014) (lf 16443449557) (lf 16443449557)) (node (lf 139104664576213) (lf 9224254819355742208012) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 12684861581) (lf 878301993364799516) (lf 12684861581) (lf 12684861581)) (node (lf 2105533) (lf 8043744273325080887326) (lf 2105533) (lf 2105533)) (node (lf 67626072629275) (lf 909805198712061966) (lf 67626072629275) (lf 67626072629275)) (node (lf 69827377979451) (lf 9002902898769591320590) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 8560118009301034123428) (lf 8043537100045640073232) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1044953874766045382) (lf 7379517379178834346028) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 14966972575) (lf 909818392851595302) (lf 14966972575) (lf 14966972575)) (node (lf 3260675) (lf 9076743924857162055706) (lf 3260675) (lf 3260675)))) (node (node (node (lf 81000834017453136398098442) (lf 3195205) (lf 9076743931454231822374) (lf 81000834017453136398098442)) (node (lf 134702591025317) (lf 9371765728147973521432) (lf 134702591025317) (lf 134702591025317)) (node (lf 5436465169) (lf 8043699250522946633782) (lf 5436465169) (lf 5436465169)) (node (lf 16980418733) (lf 7231763265011608305676) (lf 16980418733) (lf 16980418733))) (node (node (lf 12282224793) (lf 3277173) (lf 9002956974950468698186) (lf 12282224793)) (node (lf 8389107757) (lf 7896107269240841109532) (lf 8389107757) (lf 8389107757)) (node (lf 14564384979) (lf 9372081016405773746266) (lf 14564384979) (lf 14564384979)) (node (lf 2023543) (lf 1126027459587686412) (lf 2023543) (lf 2023543))) (node (node (lf 270365) (lf 918829986596020270) (lf 270365) (lf 270365)) (node (lf 1728707) (lf 7600842277067709333544) (lf 1728707) (lf 1728707)) (node (lf 138003407855771) (lf 88521021210650) (lf 138003407855771) (lf 138003407855771)) (node (lf 139105067032763) (lf 9224470993237368012814) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 11879686285) (lf 7527172381168909221904) (lf 11879686285) (lf 11879686285)) (node (lf 99740291233317385788735498) (lf 7822338316140471222316) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2105567) (lf 15570575410) (lf 2105567) (lf 2105567)) (node (lf 3178765) (lf 9224119724561060380708) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 2483134469) (lf 3391773) (lf 9076689887159191650340) (lf 2483134469)) (node (lf 1450159) (lf 9371648634557661675544) (lf 1450159) (lf 1450159)) (node (lf 121509793849541) (lf 9371873826633658515502) (lf 121509793849541) (lf 121509793849541)) (node (lf 1990851) (lf 1126007669787672644) (lf 1990851) (lf 1990851))) (node (node (lf 9961448981879765196810) (lf 3490125) (lf 127556905418802) (lf 9961448981879765196810)) (node (lf 1515577) (lf 6715326497336932417564) (lf 1515577) (lf 1515577)) (node (lf 1522266157712302146) (lf 8043708259921224646714) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 131956832059566) (lf 7453223273088327909388) (lf 131956832059566) (lf 131956832059566))) (node (node (lf 32437673631771) (lf 3441021) (lf 32437673631771) (lf 32437673631771)) (node (lf 8523341871) (lf 8043555122140730982430) (lf 8523341871) (lf 8523341871)) (node (lf 5973385241) (lf 1157533965281181708) (lf 5973385241) (lf 5973385241)) (node (lf 140204310192311) (lf 1044925283033186318) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1026915284316102788) (lf 1144046259834699888) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 12027664488512367419458) (lf 7600959370658021179432) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 14832853197) (lf 90163309215777) (lf 14832853197) (lf 14832853197)) (node (lf 16980353213) (lf 882790193923768346) (lf 16980353213) (lf 16980353213)))) (node (node (node (lf 2751668229) (lf 3260711) (lf 9224480012531250675748) (lf 2751668229)) (node (lf 3288670225) (lf 6641602569237720039448) (lf 3288670225) (lf 3288670225)) (node (lf 52232104534087) (lf 7822320306140008218676) (lf 52232104534087) (lf 52232104534087)) (node (lf 2023655) (lf 945866983227408458) (lf 2023655) (lf 2023655))) (node (node (lf 1187857) (lf 3391835) (lf 9002920942854914785348) (lf 1187857)) (node (lf 12416622745) (lf 6715389547731715719196) (lf 12416622745) (lf 12416622745)) (node (lf 12544200349672429731908) (lf 9371900862525073948744) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 16846315731) (lf 891789696731332620) (lf 16846315731) (lf 16846315731))) (node (node (lf 119857371906203) (lf 918813493921341456) (lf 119857371906203) (lf 119857371906203)) (node (lf 499769) (lf 9150422816960100646942) (lf 499769) (lf 499769)) (node (lf 51133398278171) (lf 738668406630522894) (lf 51133398278171) (lf 51133398278171)) (node (lf 136905775554745) (lf 945833992576712718) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 26940786663461) (lf 7600761199080276983824) (lf 26940786663461) (lf 26940786663461)) (node (lf 5436416071) (lf 8043735271623384268840) (lf 5436416071) (lf 5436416071)) (node (lf 6376054815) (lf 1098968479837356068) (lf 6376054815) (lf 6376054815)) (node (lf 1056889) (lf 7748524308352129875994) (lf 1056889) (lf 1056889)))) (node (node (node (lf 1155085) (lf 3359031) (lf 7453376409769309945894) (lf 1155085)) (node (lf 1378133375436873762) (lf 6715425574329711493144) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 14966972619) (lf 9372080995515052818484) (lf 14966972619) (lf 14966972619)) (node (lf 8855486620552901755048) (lf 134155989164148) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 14295441541) (lf 3359083) (lf 9224281872839343685702) (lf 14295441541)) (node (lf 12819325083) (lf 9297978754052024352796) (lf 12819325083) (lf 12819325083)) (node (lf 9003002018649834406084) (lf 9372062995410194464846) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 139104933028021) (lf 9002902897670079692812) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 52231030431771) (lf 981870486714081308) (lf 52231030431771) (lf 52231030431771)) (node (lf 1450145) (lf 9371927861033094037534) (lf 1450145) (lf 1450145)) (node (lf 121510733439179) (lf 141302814588942) (lf 121510733439179) (lf 121510733439179)) (node (lf 69827243630683) (lf 1044946173754425358) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 1044936280432255140) (lf 7379481334988652527632) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 58829174317131) (lf 9150404810258172526636) (lf 58829174317131) (lf 58829174317131)) (node (lf 778321) (lf 127554489204769) (lf 778321) (lf 778321)) (node (lf 3326211) (lf 1126027460527210522) (lf 3326211) (lf 3326211)))) (node (node (node (lf 112711552868493) (lf 3342661) (lf 1126027461332516902) (lf 112711552868493)) (node (lf 16443220149) (lf 9371783742546483036184) (lf 16443220149) (lf 16443220149)) (node (lf 5436416017) (lf 8043744286519220420662) (lf 5436416017) (lf 5436416017)) (node (lf 138554573095084) (lf 1044913188270882828) (lf 138554573095084) (lf 138554573095084))) (node (node (lf 14429905049) (lf 3277175) (lf 1126027463748436042) (lf 14429905049)) (node (lf 12685107357) (lf 8043699236229295472668) (lf 12685107357) (lf 12685107357)) (node (lf 14967038163) (lf 88520082333708) (lf 14967038163) (lf 14967038163)) (node (lf 69826975031351) (lf 6051225688587089690638) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1319069) (lf 1144009971319988270) (lf 1319069) (lf 1319069)) (node (lf 97926090784102505085681668) (lf 7379508369780556333096) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9224371956933029675162) (lf 891801247240732698) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1144052860663513274) (lf 7305649328194964455450) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 1417381) (lf 8043681215233716191248) (lf 1417381) (lf 1417381)) (node (lf 119860459299010) (lf 8043735273822407524396) (lf 119860459299010) (lf 119860459299010)) (node (lf 2105565) (lf 141303753916466) (lf 2105565) (lf 2105565)) (node (lf 3326221) (lf 945846087204618276) (lf 3326221) (lf 3326221)))))) (node (node (node (node (node (lf 286731) (lf 3457297) (lf 7305793448880598712356) (lf 286731)) (node (lf 11879686309) (lf 9371900831738748370960) (lf 11879686309) (lf 11879686309)) (node (lf 51132458688581) (lf 9372062976718496792620) (lf 51132458688581) (lf 51132458688581)) (node (lf 2105553) (lf 891820487016497220) (lf 2105553) (lf 2105553))) (node (node (lf 918828892453732493) (lf 3293511) (lf 909834881834975282) (lf 918828892453732493)) (node (lf 65424767508531) (lf 8043681219631762702360) (lf 65424767508531) (lf 65424767508531)) (node (lf 14027448465) (lf 9372026953419035902006) (lf 14027448465) (lf 14027448465)) (node (lf 16175128783) (lf 7231817308207136849932) (lf 16175128783) (lf 16175128783))) (node (node (lf 117659959279768) (lf 3449251) (lf 1108013065775792210) (lf 117659959279768)) (node (lf 12684992669) (lf 9150566931048665137180) (lf 12684992669) (lf 12684992669)) (node (lf 14967038151) (lf 725157614727577612) (lf 14967038151) (lf 14967038151)) (node (lf 140204444672243) (lf 7748326143371455447054) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 417827) (lf 918836583665786938) (lf 417827) (lf 417827)) (node (lf 125907840344261) (lf 8043591156435308150824) (lf 125907840344261) (lf 125907840344261)) (node (lf 6241869909) (lf 1157540563290570778) (lf 6241869909) (lf 6241869909)) (node (lf 68727732084829) (lf 9076536759274302636058) (lf 68727732084829) (lf 68727732084829)))) (node (node (node (lf 13221601413) (lf 3408159) (lf 9076707901557701165092) (lf 13221601413)) (node (lf 12819226767) (lf 6346436649659320827928) (lf 12819226767) (lf 12819226767)) (node (lf 13758980237) (lf 6863008549512073887796) (lf 13758980237) (lf 13758980237)) (node (lf 15638241445) (lf 1157536168196784198) (lf 15638241445) (lf 15638241445))) (node (node (lf 96216999387271) (lf 3162451) (lf 1126015363751493682) (lf 96216999387271)) (node (lf 3825639465) (lf 7822131141761518780444) (lf 3825639465) (lf 3825639465)) (node (lf 133605361377491) (lf 8043744288718243676218) (lf 133605361377491) (lf 133605361377491)) (node (lf 1657395039200477232) (lf 9224110704167666089996) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 50029859659787) (lf 3383707) (lf 50029859659787) (lf 50029859659787)) (node (lf 17114325179) (lf 6863008537417445982238) (lf 17114325179) (lf 17114325179)) (node (lf 14564384969) (lf 127552744333324) (lf 14564384969) (lf 14564384969)) (node (lf 9150697582724241866934) (lf 7231871352502177021966) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10846928735012546469922) (lf 6641512492847125954576) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 127007486189767) (lf 9371846801737359360040) (lf 127007486189767) (lf 127007486189767)) (node (lf 14832803997) (lf 891802890870751265) (lf 14832803997) (lf 14832803997)) (node (lf 14093889002893308837950) (lf 1098962979258777626) (lf 14093889002893308837950) (lf 14093889002893308837950)))) (node (node (node (lf 4899282969) (lf 3506477) (lf 127554489303078) (lf 4899282969)) (node (lf 11879702673) (lf 7822194189957278826520) (lf 11879702673) (lf 11879702673)) (node (lf 100948774286038799349235726) (lf 7822347327737772490804) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 15503777959) (lf 127556905869386) (lf 15503777959) (lf 15503777959))) (node (node (lf 3288473613) (lf 3440993) (lf 9224317900536851087428) (lf 3288473613)) (node (lf 9150418326558640242840) (lf 6862972507520915324956) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 14564368595) (lf 8043708269816829296716) (lf 14564368595) (lf 14564368595)) (node (lf 66528305913909) (lf 1125976880844259340) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 51129237069837) (lf 981863889644314640) (lf 51129237069837) (lf 51129237069837)) (node (lf 1564857) (lf 8043681222930297585694) (lf 1564857) (lf 1564857)) (node (lf 52232909905947) (lf 88520215904270) (lf 52232909905947) (lf 52232909905947)) (node (lf 9445854497302812360888) (lf 7453367389375915655182) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 101716168335525) (lf 7379409277394614468624) (lf 101716168335525) (lf 101716168335525)) (node (lf 128107668906183) (lf 9372026945722454507560) (lf 128107668906183) (lf 128107668906183)) (node (lf 14967070927) (lf 1157562554194542628) (lf 14967070927) (lf 14967070927)) (node (lf 2105585) (lf 7748542322750639390746) (lf 2105585) (lf 2105585)))) (node (node (node (lf 24740957921293) (lf 3408193) (lf 7748542329347709157414) (lf 24740957921293)) (node (lf 64324987412517) (lf 7822230218754297856024) (lf 64324987412517) (lf 64324987412517)) (node (lf 13893165199) (lf 8043618185729653817398) (lf 13893165199) (lf 13893165199)) (node (lf 199019792785482) (lf 1108019656671526945) (lf 199019792785482) (lf 199019792785482))) (node (node (lf 14295670917) (lf 3408241) (lf 1099005865715728454) (lf 14295670917)) (node (lf 4094124077) (lf 7822257242551085383708) (lf 4094124077) (lf 4094124077)) (node (lf 65426781003847) (lf 9372062998708729348180) (lf 65426781003847) (lf 65426781003847)) (node (lf 134705544077493) (lf 9002920912068589207564) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 12819095707) (lf 878304192522305566) (lf 12819095707) (lf 12819095707)) (node (lf 565315) (lf 7527046293573482151976) (lf 565315) (lf 565315)) (node (lf 122610245066955) (lf 1157562552718147598) (lf 122610245066955) (lf 122610245066955)) (node (lf 13946306041455445884986) (lf 9002956941965119864846) (lf 13946306041455445884986) (lf 13946306041455445884986))) (node (node (lf 1523884) (lf 6863008529720864587792) (lf 1523884) (lf 1523884)) (node (lf 58829979639883) (lf 9371783753541599313964) (lf 58829979639883) (lf 58829979639883)) (node (lf 1056857) (lf 107762944606258) (lf 1056857) (lf 1056857)) (node (lf 3514795) (lf 7231871364596804927524) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1597573) (lf 3424537) (lf 9002893903664964468772) (lf 1597573)) (node (lf 11611185293) (lf 9372080975723843518480) (lf 11611185293) (lf 11611185293)) (node (lf 12249052440094493458500) (lf 7600896323561772761134) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 876579) (lf 127556503478340) (lf 876579) (lf 876579))) (node (node (lf 25839664226315) (lf 3244363) (lf 1126007667169984562) (lf 25839664226315)) (node (lf 11437260579666835947558) (lf 9371900836136794882072) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 16174948553) (lf 7896107285733515526202) (lf 16174948553) (lf 16174948553)) (node (lf 16174932143) (lf 1044919785340747788) (lf 16174932143) (lf 16174932143))) (node (node (lf 1261056277933719577) (lf 3219847) (lf 9224480037820018114642) (lf 1261056277933719577)) (node (lf 4228341807) (lf 9372062967922403770396) (lf 4228341807) (lf 4228341807)) (node (lf 1777753) (lf 738678858970333196) (lf 1777753) (lf 1777753)) (node (lf 140204444672215) (lf 9224065669270903930894) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 10773096719422698307588) (lf 1144024269602144328) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 8412670172896167502018) (lf 7527091329569755938856) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6241820749) (lf 1098966830100152346) (lf 6241820749) (lf 6241820749)) (node (lf 114852675792889672658288700) (lf 7305658335394219212826) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 1171591) (lf 3195173) (lf 9076743930354720194596) (lf 1171591)) (node (lf 11745419407) (lf 7379454317788934766616) (lf 11745419407) (lf 11745419407)) (node (lf 121509793800333) (lf 9371765743541136310324) (lf 121509793800333) (lf 121509793800333)) (node (lf 16443547845) (lf 141302815047750) (lf 16443547845) (lf 16443547845))) (node (node (lf 113811198697607) (lf 3293523) (lf 7748524331441874059332) (lf 113811198697607)) (node (lf 8120639529) (lf 9297870667660967264284) (lf 8120639529) (lf 8120639529)) (node (lf 1089990970954113218) (lf 9298140900131284402234) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16175145169) (lf 7453232280287582666764) (lf 16175145169) (lf 16175145169))) (node (node (lf 10404369013426366930954) (lf 702640711203520528) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 12819226783) (lf 8043600158137004769310) (lf 12819226783) (lf 12819226783)) (node (lf 16711885013) (lf 1098966829160628236) (lf 16711885013) (lf 16711885013)) (node (lf 66528440393817) (lf 1044926382544830478) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 100617059377319) (lf 8043465042451602014224) (lf 100617059377319) (lf 100617059377319)) (node (lf 7896134315035445444742) (lf 8043699242826365239336) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1826911) (lf 909817289648668705) (lf 1826911) (lf 1826911)) (node (lf 17114816703) (lf 7453367395972985421850) (lf 17114816703) (lf 17114816703)))) (node (node (node (lf 1188989886728962052) (lf 3162419) (lf 7305793449980110340134) (lf 1188989886728962052)) (node (lf 16174686381) (lf 6715398552731947221016) (lf 16174686381) (lf 16174686381)) (node (lf 14027448523) (lf 9371900851529957670964) (lf 14027448523) (lf 14027448523)) (node (lf 128108474212521) (lf 1107996566926999585) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 7674638256168252850316) (lf 3539297) (lf 9076897070334237114436) (lf 7674638256168252850316)) (node (lf 67624059232283) (lf 8043591149838238384156) (lf 67624059232283) (lf 67624059232283)) (node (lf 14295916741) (lf 9372081008709192351820) (lf 14295916741) (lf 14295916741)) (node (lf 1675405039931916340) (lf 1044942875085275148) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 10478164998020239958028) (lf 878288799225069596) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1548473) (lf 8043708244528061857822) (lf 1548473) (lf 1548473)) (node (lf 67626072694859) (lf 891790800202547214) (lf 67626072694859) (lf 67626072694859)) (node (lf 2056315) (lf 9224254820455253835790) (lf 2056315) (lf 2056315))) (node (node (lf 128104984289445) (lf 7379454313390888255504) (lf 128104984289445) (lf 128104984289445)) (node (lf 972891882211819716) (lf 7527082324569524437036) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 17114587351) (lf 891803996489564198) (lf 17114587351) (lf 17114587351)) (node (lf 3219847) (lf 9224281848650087874586) (lf 3219847) (lf 3219847)))) (node (node (node (lf 80999653353768227677749252) (lf 3522881) (lf 9224281855247157641254) (lf 80999653353768227677749252)) (node (lf 11363716799950966136882) (lf 7822239225953552613400) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 5436465229) (lf 7896107283534492270646) (lf 5436465229) (lf 5436465229)) (node (lf 16980517037) (lf 5682236762817187397644) (lf 16980517037) (lf 16980517037))) (node (node (lf 116560313385092) (lf 3506545) (lf 9224471024023693590598) (lf 116560313385092)) (node (lf 4094074909) (lf 9297996768450533867548) (lf 4094074909) (lf 4094074909)) (node (lf 12618104422856315822150) (lf 9372081014206750490710) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 9150688575524852891828) (lf 9002956940865608237068) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 8191210140627843104910) (lf 900827139132686376) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1614019) (lf 6715398561528040243240) (lf 1614019) (lf 1614019)) (node (lf 122610245001371) (lf 747686059164614682) (lf 122610245001371) (lf 122610245001371)) (node (lf 140204713140411) (lf 1108013061212389390) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 1351112876781576204) (lf 7379535378184181071888) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 99739700883462732043010058) (lf 7896107278036934131756) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1827037) (lf 111061479538738) (lf 1827037) (lf 1827037)) (node (lf 3211529) (lf 1044926384021225508) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 106501) (lf 3277083) (lf 7748524313849688014884) (lf 106501)) (node (lf 11142112670088899641358) (lf 6862891440528599253016) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 114912724082885) (lf 7822320302841473335342) (lf 114912724082885) (lf 114912724082885)) (node (lf 1876163) (lf 1107993268392067105) (lf 1876163) (lf 1876163))) (node (node (lf 25840603750411) (lf 3375437) (lf 1098987168514752562) (lf 25840603750411)) (node (lf 16577454263) (lf 6198817663272125448220) (lf 16577454263) (lf 16577454263)) (node (lf 50033618231379) (lf 7896125300132025040954) (lf 50033618231379) (lf 50033618231379)) (node (lf 17114456239) (lf 738667308058443788) (lf 17114456239) (lf 17114456239))) (node (node (lf 14564139161) (lf 3375485) (lf 14564139161) (lf 14564139161)) (node (lf 4228309023) (lf 8043537107742221467678) (lf 4228309023) (lf 4228309023)) (node (lf 5973401625) (lf 88520081686540) (lf 5973401625) (lf 5973401625)) (node (lf 140204310421719) (lf 7305649321597894688782) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 125905424130181) (lf 1144026463994478659) (lf 125905424130181) (lf 125905424130181)) (node (lf 8412670172895966150788) (lf 7379535391378320605224) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6241755165) (lf 1125988427864424474) (lf 6241755165) (lf 6241755165)) (node (lf 139105067245789) (lf 9002758790178584969242) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 1630343) (lf 3162407) (lf 1126027461198299172) (lf 1630343)) (node (lf 3288703017) (lf 7895963151853741735960) (lf 3288703017) (lf 3288703017)) (node (lf 1695823) (lf 9371783757939645825076) (lf 1695823) (lf 1695823)) (node (lf 16577798375) (lf 1126008769299300422) (lf 16577798375) (lf 16577798375))) (node (node (lf 927837190414786694) (lf 3359063) (lf 9224263857341322543172) (lf 927837190414786694)) (node (lf 12416639129) (lf 7527028272577902870556) (lf 12416639129) (lf 12416639129)) (node (lf 64327135158341) (lf 9371864833728054919240) (lf 64327135158341) (lf 64327135158341)) (node (lf 16443662547) (lf 9076545758776975998988) (lf 16443662547) (lf 16443662547))) (node (node (lf 120409073885339) (lf 819734301515366416) (lf 120409073885339) (lf 120409073885339)) (node (lf 516157) (lf 7822257243650597011486) (lf 516157) (lf 516157)) (node (lf 16711884953) (lf 1125988426924900364) (lf 16711884953) (lf 16711884953)) (node (lf 13872528070710259286072) (lf 882783596854001678) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 1035927981128999046) (lf 6715317483540607893520) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1646665) (lf 9150512894450206359592) (lf 1646665) (lf 1646665)) (node (lf 6376087583) (lf 945846090358997028) (lf 6376087583) (lf 6376087583)) (node (lf 2105473) (lf 9076680874462378754074) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1812062219) (lf 3309875) (lf 9002893904764476096550) (lf 1812062219)) (node (lf 11289668611578937106466) (lf 7600842268271616311320) (lf 11289668611578937106466) (lf 11289668611578937106466)) (node (lf 122609439695047) (lf 9371927873127721943092) (lf 122609439695047) (lf 122609439695047)) (node (lf 136904835670185) (lf 1157560358258262098) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 12147990681) (lf 3260771) (lf 1044946177512521798) (lf 12147990681)) (node (lf 11585104751533025091610) (lf 8043600157037493141532) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 14832804037) (lf 9371927887421373104206) (lf 14832804037) (lf 14832804037)) (node (lf 139104664576181) (lf 7453376395475658784780) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 8117414157133615939724) (lf 837755297094647836) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1515697) (lf 8855419026968287068190) (lf 1515697) (lf 1515697)) (node (lf 104575551798932480008470554) (lf 945844441963970574) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 68727732002907) (lf 9076689875064563744782) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 1044931881915957412) (lf 9297915697060171284496) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 1044953874766045380) (lf 7527091331768779194412) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 17114587295) (lf 945847192018108454) (lf 17114587295) (lf 17114587295)) (node (lf 3285391) (lf 9224317877447106904090) (lf 3285391) (lf 3285391)))) (node (node (node (lf 81000834017453136196747268) (lf 3227973) (lf 9224317884044176670758) (lf 81000834017453136196747268)) (node (lf 16443187381) (lf 7600896311467144855576) (lf 16443187381) (lf 16443187381)) (node (lf 5436448841) (lf 9371864823832450269238) (lf 5436448841) (lf 5436448841)) (node (lf 15369609389) (lf 7305550241306580729868) (lf 15369609389) (lf 15369609389))) (node (node (lf 14429708441) (lf 3309941) (lf 9076743951245441122378) (lf 14429708441)) (node (lf 8389107741) (lf 8043681221830785957916) (lf 8389107741) (lf 8389107741)) (node (lf 14564384967) (lf 9372063014101892137072) (lf 14564384967) (lf 14564384967)) (node (lf 69827109511255) (lf 9076897039547911536652) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 270361) (lf 927837185984978990) (lf 270361) (lf 270361)) (node (lf 1613893) (lf 7822203205952626606120) (lf 1613893) (lf 1613893)) (node (lf 138003407790235) (lf 141297579343898) (lf 138003407790235) (lf 138003407790235)) (node (lf 140204578857147) (lf 6125057707475405668378) (lf 140204578857147) (lf 140204578857147))) (node (node (lf 1450157) (lf 7600959357463881646096) (lf 1450157) (lf 1450157)) (node (lf 120410416455883) (lf 8043699245025388494892) (lf 120410416455883) (lf 120410416455883)) (node (lf 1826977) (lf 17248878642) (lf 1826977) (lf 1826977)) (node (lf 3195149) (lf 882795691481907236) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 4630618117) (lf 3473693) (lf 9224263839749136498724) (lf 4630618117)) (node (lf 11879702695) (lf 6198817661073102192664) (lf 11879702695) (lf 11879702695)) (node (lf 13758980293) (lf 9150548926545760272430) (lf 13758980293) (lf 13758980293)) (node (lf 133056343867586) (lf 1157562556342026308) (lf 133056343867586) (lf 133056343867586))) (node (node (lf 9961593097067841052682) (lf 3359055) (lf 1098989367538040882) (lf 9961593097067841052682)) (node (lf 3825655861) (lf 6862900449926877265948) (lf 3825655861) (lf 3825655861)) (node (lf 1522266157846519874) (lf 8855364999165921312826) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 139654084542638) (lf 7748371178268217606156) (lf 139654084542638) (lf 139654084542638))) (node (node (lf 50029859676187) (lf 3473789) (lf 50029859676187) (lf 50029859676187)) (node (lf 8523341855) (lf 6862972508620426952734) (lf 8523341855) (lf 8523341855)) (node (lf 8120901705) (lf 909815644810723340) (lf 8120901705) (lf 8120901705)) (node (lf 135805189939383) (lf 9002749776382260445198) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1026919682362613892) (lf 1144050657881211000) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 12027664488512367419458) (lf 7822320299542938452008) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 16980353243) (lf 90170758414372) (lf 16980353243) (lf 16980353243)) (node (lf 9445872513900345000124) (lf 891797393312727066) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 4899282949) (lf 3309863) (lf 882796790993535014) (lf 4899282949)) (node (lf 7583703081) (lf 6715389545532692463640) (lf 7583703081) (lf 7583703081)) (node (lf 43435743043599) (lf 7896107282434980642868) (lf 43435743043599) (lf 43435743043599)) (node (lf 1892551) (lf 945866981079924810) (lf 1892551) (lf 1892551))) (node (node (lf 1140973581) (lf 3539291) (lf 9076707919149887209540) (lf 1140973581)) (node (lf 16711622837) (lf 6862963500321660567580) (lf 16711622837) (lf 16711622837)) (node (lf 12544308438262711230546) (lf 9371909869724328706120) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 1126035163149394130) (lf 909804095509250060) (lf 1126035163149394130) (lf 1126035163149394130))) (node (node (lf 981886983952629915) (lf 918813493921603600) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 466993) (lf 9297996769550045495326) (lf 466993) (lf 466993)) (node (lf 67626206978123) (lf 738678859104550926) (lf 67626206978123) (lf 67626206978123)) (node (lf 136905775456473) (lf 127552878690318) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 31338833174565) (lf 8043483056850111528976) (lf 31338833174565) (lf 31338833174565)) (node (lf 114912455614661) (lf 9371900844932887904296) (lf 114912455614661) (lf 114912455614661)) (node (lf 8523604047) (lf 1157559255659610148) (lf 8523604047) (lf 8523604047)) (node (lf 1056881) (lf 1044943975536443418) (lf 1056881) (lf 1056881)))) (node (node (node (lf 24740152582155) (lf 3506491) (lf 7748524314949199642662) (lf 24740152582155)) (node (lf 1482805) (lf 6862999526919656341528) (lf 1482805) (lf 1482805)) (node (lf 122609439694991) (lf 7379535399074901999670) (lf 122609439694991) (lf 122609439694991)) (node (lf 9150634525732254580904) (lf 134155988902004) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 14295670937) (lf 3391851) (lf 1044950575559098438) (lf 14295670937)) (node (lf 16845889723) (lf 9371765730346996776988) (lf 16845889723) (lf 16845889723)) (node (lf 1761367) (lf 9372081009808703979598) (lf 1761367) (lf 1761367)) (node (lf 136905641074869) (lf 9076689873965052117004) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 10551960982613844549658) (lf 981891931620196380) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 2105521) (lf 9372026940224896368670) (lf 2105521) (lf 2105521)) (node (lf 138003542139091) (lf 1098966829294845966) (lf 138003542139091) (lf 138003542139091)) (node (lf 69827243630651) (lf 9002920913168100835342) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 12550791341) (lf 8043564121643404345360) (lf 12550791341) (lf 12550791341)) (node (lf 43435877294091) (lf 9371765739143089799212) (lf 43435877294091) (lf 43435877294091)) (node (lf 761945) (lf 141302814785574) (lf 761945) (lf 761945)) (node (lf 3350935) (lf 9076897047244492931098) (lf 3350935) (lf 3350935)))) (node (node (node (lf 112711552966797) (lf 3162439) (lf 9076897053841562697766) (lf 112711552966797)) (node (lf 16443154597) (lf 7527172385566955733016) (lf 16443154597) (lf 16443154597)) (node (lf 7583965201) (lf 9298122883533751631926) (lf 7583965201) (lf 7583965201)) (node (lf 131956697825452) (lf 9002650696090946486284) (lf 131956697825452) (lf 131956697825452))) (node (node (lf 14429708423) (lf 3309943) (lf 9076897073632771997770) (lf 14429708423)) (node (lf 16980091067) (lf 8043708243428550230044) (lf 16980091067) (lf 16980091067)) (node (lf 135804116164807) (lf 88521021857818) (lf 135804116164807) (lf 135804116164807)) (node (lf 1684415537923154006) (lf 6125012664882062114830) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 1319065) (lf 900818886352986164) (lf 1319065) (lf 1319065)) (node (lf 11953832472922519257092) (lf 7527082322370501181480) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 9224371956933029609626) (lf 1157533966220705818) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1144052860663316666) (lf 7453223280784909303834) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 12684992653) (lf 9371846788543219826704) (lf 12684992653) (lf 12684992653)) (node (lf 119860593516738) (lf 9371900847131911159852) (lf 119860593516738) (lf 119860593516738)) (node (lf 1810593) (lf 137449758998578) (lf 1810593) (lf 1810593)) (node (lf 3211535) (lf 127554355085348) (lf 3211535) (lf 3211535)))))))
set_option maxRecDepth 524288 in
private def p37333 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x47f61fb846aa3f7219c1a151ef890647bc30551f9895212ac35e857ea3ef18ac1ca4b43968602540498b2096872d0c0488c14a3eb074c0ee863b037147ce1b78394a3bf477c1a151f1832a07728f7c3c108d51ca61b883a900251c9639286190e5147b63f488cea3d717b440e891b11892dbe5ca831d16dd47a62c391e89087246c42151e98b6247a2136c30d04d916ae0be85ab00fe055a8f4c511092e17b425e91e7918a479648d88b291971f9c46585eca3c717c4235489d919a22728f0c29f0dfa0d0c3d391df90ca24964938924a3bb0fdc2bd51d9a0621544814426d85ca0a7c12a834323b209b28edc1db00720f52138c2710686476642d891b10cd470601c91c0a3af04c4455881591f620528eac6250729474e32a867e9a23195c3a64d0f9a22343c1b14dc7864207a26e2cdc51b8e0d8a8e8c6b90c3d473e35a861ea39b06548e5c30105014726310861ea38f0e141eb51c58b9615ea8e1c273038e067a8d4c36f2351470632381b8a37f07f40f251bda32e22aa8ddc63f0c3d46be17b91aea37318f430f51b7814620ee41d91b591f620028d9c37307fd46c63d4863d0e550eb61b883ac8f4f1ee43d351af8f7616641a1814f10ce46b648d881ca3571a941a188eb11da21aa8d4c4cf0959469e48d88e6922323ec48851a5840602028d1c36f07860eb28cdc1fb0101466649388b6a2df249c44f5167a2ea06a272bc8d30c2137f63e187c11bfa1d643af876319e9386e35d91669bfb1f0c3e087518ea232c465ac75719691d463ae8751195d37ce3e983a0910f230444347d18fa2002a6e1c82d106d1f6e00587d98fb61f623efc7df1081365642083a50f9f1f7c4444259830a1f1c3e287c30f8217f42fa82590d7218f43bd877d22ce1a6439087230a720b242bd843709be0a0c22c8d9504ba45b44288e2b0f9e0da444083a49b2b37cc6f687d786da467a12cc1a30f8e1f0c3e085fd0bea0d841ad834d0536096430986150d321a6c3bd877d04220b24115816f0fae389c8d191990af5359648787fe8faf0d343e087c704b2184c34d822b03460d6c14d8dfd1b2a359402b85f5069a0d840b787c30f8218543be82c90ef614e43e386130d3206148cc8e571cc60db48b786270c4a1f5c6e18e1b0faa008400551998c0e17d42b8846b22cb14048afc037021509663e387c30f8209648d25153830a45940d642598f8e1f0c3e082592331389e0c2828d22be4562447c369030a1f1c3e286590cb60edc0dd83a103521f4e44388c1107d096621b919b03460d341ad829b030a1f1c3e285390fa60dcc2b8846108b20fdc12c8369111e395c6ca8d6500ae389c3e7888107420edc731911d8c6a1962713c7c50f861f34454800b093a005425883971c3612dc73486b50dd1223e1b481850f8e1f143e187c1051a223c3e7885104ba0b243be86190d3608440d6883f0fb6221c1d283a109ce0edc32c8e54911f0da40c287c70f8a20e444081ab074a0e840dd84e7076e198c72a4259830a1f1c3e28e2b1c6a0a3412c915910a238bc3e786350cb620e40dd81aa84b306143e187c105921df435a81e91c62084412c81ad0fae20f23e9c539086e466c0d1834d06b60a6c3e387c30f82181c2fe85f50af60dd435e877d0592187c31f863508d644748d38e351afe389c02d915910a61f4c4479152a34f362c29c8e6322b2214442987cf0fa6220440a83a509be392402d802f0262056408551a3886e14e42b884591be637b48d0c36d2341466e8cd8df306ea1af430f86351bed454e8a983eea33737f48d3919b092a17f42fa8539234615ea8d3c7c70f861f048d2c6990d3e18648bc877ca3470db421b84591bda4686273919f874a127c8cec881121e22a28cdc7c70f861f048ccc77f0ef618648bc869aa32f23ec44751958706464e43987cb0f931f2400551918042064a8acc18522b120d63ef8834a31f1f1c3e19170a31b0dcc0138421072d462e1b6849ca31318dc31c8e6909ce38c28c3d135114d32263e387c3191144b6005912d032546160738012a3070a348c0c4e722d945fe1b686c50d86096c8b5849c915f230445748d791ae18428bec611093a235e46b917b91c622b28bcc1df0cf945de01481a0991307f433e48558786196212cc36d0f8a1f0c42a88ad04b2322424e51758c2220e448788d2a2e700ac0095171883e19ea8b7c36d0f8a1f0c42a88ad04b6127412f84b10dda39a48a784b71b8618cc70d516d86da127c12e916b915e230442b5169830a0a348a3c611228e09728b3c7c50f82140c3904c898d8e1b24644516590721f3c428825ca2c700a407851618052004a8afc1ad22bb4484428515b84b221443e7883903554566146825ca2af235c3085155909e20b6486882ca2a7100433d5151a29e451c308514f84ce096a3fac90d0fe9453601584cf01e1452e3e387c30cf545263e287c309a21ba28a3c8d7228b238c42a514387e64506005888f11f61f42612c6fd184944fe89383f491272304449513da24e0fca89dc0330025449e893888ea27344a44465137911644d64868872a2670dac308513181ba004a897c02f002544b6416890d0f9144ae4699129921e2202893c7d3224b235430851238a0212ba890c90f1071447e3e387c1044a1a6a88ec36906d6389a88dc18503594466322872284af061c12b5117830e096224cc36d0931) (ReplayFast.packedGroup 6 0x49cc00945458b221f143e087b70bfa17d446188c5118e1fac3f087e3104a20744598919101e130425e87910d9212543a78c5b0af233cc3ad85530a9e1514659814d1b062c3c09980d716c22a4c0af8339021d49d63e287c10b221edc1aa833705ee0bac17a8b0f1966301c2d58119026e04cc0098cf316c216dc93985ed11861fac412815ea4e71f043e287c719ee181c2fa847308fe337450680a908d524761bb85910f6e1b0c28d84c1116622d43f087e3120624743c9833d0e7149b6258926d24e30dbc937526da4a626548a5862124da1b0c730526da4da384a937c62b1915483e015920ea4db1f143e086070c060ddc1bc83cd198523e648788f8a4d70b548a347d58faa002a8adc18522b5216e1b7885aa477180c30383cf0f8e1f143e186230cc6196491c8619247549a606d8012a4cf18c40cf52658f8a1f0c06c80d70dd9498e303860307ae1f0492e8a88a4c31f0c3e086070c060f5c0218cc4a4bf1f143e186eb01ca1ba292ece13077638ba92dc7c50c06181c1e787c119862a4c0238bc8a4b31f1c3e08a91178e011c66052398f8e1f14303860306be0d6c0e983cf0c76196242dc4db247109be36282f104de1ce442d891b120549361c18dbf032148ce11181b4a25707046ef439d873a44ac30851db8c0e180c1af835b23b5333e318827f22ed33361ad834d0c7618dc6f08e6905360a340ea499784561a6a468c8d10c212656929925b04be49343e187c70d0207ac3e08995132e1f146668ccf24b21b0c92e914b0c4218ac6968dbb1c260074919525d8f861f1c0fe8680a4b71f0c3e087c5199a333c62292530d8a49668a586211cc1495e1bf92559b7e063a929c7c70f8618a433d5251903a246c406524f8fca23aa926c7c30f8e080c34046638cc6184c33046f38f8e1f0c33e46ed8de61854376524b86be0d6c0ed52498f8e1f140cc81950cc549063e387c50f86188c37486190cb148e63178c8b80560e5a643c03700252b7e01a801293db44d443f41d58f821f0c64687c51916075431086291cc21b0c63d86c5185e18ac30180df14ea18b4303835f06b648e20eac7c10f8a322c3e38c870f8632343db86030bfa19f433d81d52482177c2f2851b0a3e148c63d8c7314ea0e1426e86c101b22b7c17b879312321f844c288e713da491e12086a6a48307543e387c30cf61f043e28c8b191a1edc30185fd0bea490436086c30d8a31ec61784dd01be039420f8a7515be05dc2cc82f7248e1f8440e8919029a1e4408c857b190a39062a985551c81491e3e087c519160ac40bb880d021d49063e087c519161f1c64387c3191a1edc303836106be490456f81750b320bdc5ca8793067e246449087e10fce239c41086a7029e11fc02e80d313d949063e387c30cf619f43e087c51916321c3db92410e7224143f188e9130a27b4922c24108fe1a9a921c2f10f25490615882ab14ea035c6174b9585ee166439c879312060eae48d891883ab1f043e28c8b03aa2e5415784950f8e1f0c33d867d191a1edc25f8c7b24860eac39c86c5185e26144f6804101be29d24c2c60706c20d7c92043ab8f6e1f0c3e08c8d0f8a322c24a81d5172a0abc25f8c7b0f8e19ec4c286070c06145428f8c8118e6128c1c2861f07560f3a921c7c10f8e321c11f87c30cf619f43db860706c20d7c48287e311d21a9c23f89ed248301f406944bf8d86146c2c88739097e47944815233870621f441a819283ab075488ec6b7229136fe419887b918221ea0eac7c103aa1f1c3e1867d06b636fc8e68c2e9b7f1f043e28c8b0f8e1f0c64686c5223a39820eac7c70f8619ec33e87c10f8a322c646898506b607548e68c2f0d8a1f1c3e1867d06be0d6c64482031b7e34cc919803103a507563e287c30c0e180c35b86e90c3e0e1432481d5079948fe64481dca47b241c48e48138fd2204a0eac7c50f860d7c1ad861f0dd6191c0ca81d4a47709fc375523987ae07746398047172947d63088873121a23426dfcdbf1c621f044c286070c06004c0158e15079e0eec6394dbf8f82261400991f51a661f042fe835506c2055c56f860706be00ac069923313da01a463b843508b602dc1118dbea3eb04643e087c3191a340c3db91f515be48de2cc82f7029a48d641087e712421e4a8fac7c102a234cc91a923701aa47d453a52378f82261400951f59a661f04303836106be0d6c01480d3246627b40208b9503a6088c8fa5235806648ce6b087c10c0e0d841af80d1017e27b2918c355069a09641714dbf805237843e0835f06b636fc0e981c11729488e35e9222a45f0dac02c83f0a45b127c456c00b115a238c3ea522b8c7a1a62914c7c70f861f0434c86190ef9489e31f83b4a44b013441b87ed921a1fb2911c7c30f821dec2ba82588f9f21043e783a2a44314041da521f806e0ed290ec7c10ba6182a90dc6530e994866125819503a52b1690c82eb05ce2b1290ccabf05ea2bba90bc7bd0a2a16c42f643b586e20ed28ffc48923fd47ae8f5814ea42b1f0434d52138906004c394836f079d48461a685f502dd483e3128396a41b17b446287e1113210528f3c5ed23ce13023d3c5ed0f4e2494461520b82fa0bf41908362a41347e42bd52078c66067a902c627033d47fe1c283cea3df0dbc24185c723fe47bc30583f70a5a0e5a901c1b103a548061c285a3086947fe2cd859d072d)) (q (ReplayFast.packedGroup 6 0xdbc315802b0c06035c1ea83930862034c1ca84cf0f8e1f042fa835b0d3218f4320850d03b638bc72a8e6309ce32fc351ca09008a2f0a06bc62b0f8e1f141af835b01ae1964331863b1912074a06bc62b00f61f143e0860301ae1a8c67342af8062004a06bc07b0f8e1f043db86070c060d841af82af0e36265421891ff01a633946708a0702f211fc12086a711ce23a447587e10fc61f9448c880f120a21ac3998c4f0f961cc406b82b1054a2a3c07e81d481af1f043db810f01ad1cc63e087b70a461cc406bca8f01ae03dc07e8b0316a6075417b831706851f2e3e087b70e66313c4398793067a0bdc39c8b030a461f2a439c7c10f6e177c2cc873916060ac43e5c0d7151d1cce36282ab0bca177c39c471b8c5610048a544bd85ee053a157c07b04de12f43158603055e1a8e8ff914a855f137c1b787c70f861f043db86070bfa17d41b0835f19ca49bc20f843101a6281c0bc847f04821a9c47388eb0fc21f9440e88c9055e338c25585790af61df408c81371606166417b814c897b18ac3e387c50f861f043db86030c32196c33d867d23fe26146728a0708fe090435388e711d21f843f18919120a1a8c25e8ce08d471f043db86030bea0d6c351850d0dea1c6c8e681d5189e0a9436287328d471f043db835b094e338c8e6858b189e17963629242897b1f043db835b0a2a473462786c505561ce2157c58b242d09be03d87c70f8a1f0c3e087b70c0e180c2fe85f506c20d7c929862904de136c20f843119ca339c37480d30d661ad435b8a070a1a15e40bc847f04821a9c6708ce311d6162c3f288c9242d09be3e287c10c0e180c1e7923b24ba330c91d862900f60d7c1ad923f0f82180c30383cf197a13444c6923b24a6100436087b7174e38bc7098e55055e006c1be88730f96229c24d851509ce2e547318af90d66497a03dc7c50f861f0430386030bea12c425e807b0d8609bc1e785e50c521ba491d86b30d6e14347178e131cc639541dd84e7197d17963018607079e1f041af835b1c2a38c41dd85e50d462e9c0ee88e58c4248e2351c7c70f8a06ec3318e608bcb1f044c7916084df01ec361826f0476398425fc7c70f8611ee314867c84df181c1af8361005e034425e8603079e01ec28d86c324da12c43e087b70cee11ec01a80fb01f20754152826f097e035c7178e13172a0eec57c44bf8f8a1f0c3768e6084df146c36184b10f8e1f143e087b706b6490432c8663097e33348c4921904de315223dc6030c0e0f3c00687c70f8a03bc23d8663249248e223dc6030c0e0f3c3e0926308e649744ff8041174d11ce1af835b23e108ee3e387c31a0501ee25e926d0b2212c43e387c50f8233dc2f2847b15261474472800d01d603bc23986a300ba109c03f807b02a2301c506823b1b061f143e087b70c0e17d41b0921108d62d8466e85c10126267e2f680cb0aae2322351c4730f8a1f044cf87b70c0e17f41b0835f06aa10d40ab81191b061a8c06783ff19ba283409a813716c232cc2e08093062217b40b0854511851a8e3e087c50f8e33dc3db83f719e6316c50682410d4623ac3f288c90bda16c42db8ced01fe2d826c1c7c70f860d6c018925b24964864681c6210cf9316e303836106be316a239c7c10f8a1f1c67b860706c20d7c239847f24e63374506842718b702a4067491d901e241c46348e58f821f1454986070c060d841af83cf198623940698043141923963e287c1133e22fe0118012916712c4075447b8bca1f143e0899f097a49b42c888e5161e0bdc45986c918b6036c23d80128aaf1f94403447b8f8a1f0458787c719ee1edc303860301e62d841e78cc301f6146423d8ced0b7a47ac02e85570c0e17f421a87c50f82056448e813d07ee33722abc6070bfa10d41ec87c50f8203cc5b0891d19ba0fdc679811f0b6e35ec0a684b71046155c3f488be923b1f143e086070c060d841af83cf01a6330c50680fb005e024c676839b1aa122ce3e287c1097a239458782f70bca164425887c30f6e17f42fa8355069a1e4c49087e71042053408c88b30c521ba435a86b705c615f4659812319e523963e287c124ca035c62d86c9116738c470a86070c060f3c3e287c10776330a2f2c7c50f8205d40bb8b0f1526499406b8d030d92316a25ed26d0f8a1f04303836106be10c448e84bd02f2034c50644bd8f8a1f0448e926d086212f42ed85e50a2214746768a9311ca04643e087c50f8e33dc3db860706c20d7c07e80f701a607545b08a0d062e22ca472c7c1123a1f1425e851119da147454985e50bb61f1c67b926d0862107c2c887b70c0e17f42fa836106be0d540ab8b0f05ee23942bf874f0f2224643f088e701a6491c50648e58f8a1f0467987c10f8a1f1c67b87b70c0e0d841af80fd01ee034c0ea8b61141a0c5c08f88b384821a9c0af88e50a8b249c41244bd923a49b420f802b06ee0dbc2c887b724ea151425e88b30bd912f6936836f06ee00ac20f891d24ea12c43158395086217f41b083550bba360c0ab84bc9b071f143e087c70c0e180c2fa8d8319e648f45b085c119ba11ac00980af0d3618d41ea523d826a004c07980ea9b071f143e086070bea16cc2db8cdd16c211ac0568012897b16443e287c10f6e17f42fa8d8319e615ec2bf84950e9e12f43c8923d1169360e25887c50f821edc8f485b719da2d8407b80ea9167) (q (ReplayFast.packedGroup 6 0x1f0c31486e90dd60dc48c244738c5e187a152c6290c3d09be2fe835506c2055c3e082a504de11cc30a86190d6e079c0f481eb24a610042de80ad1aee061c0fe8514815b02b45858af102522ac22dec3710c0e17f41b09211016203841d884350712004a28ac7c70f8a34346b58d87003a0db46c5865b0cb206ec1db83c324ae35ea056c0ad1682047c658447386e218a48dd42a58f861f0435a877c84df18a42fe85f5223a15f2070c37108b60ffa06fc3710d6e448a06cc7c30f821dfa062c7e9105502b6091811d16b901ee6ef8e63051a37da03cc26f00f201ec0628d3280f71f043e380ad161a03544ce8c870f8e1f043e1807b19f103563e287c301c2038c37640c5818a1f043e3860706be0d8403c80d3141609bc2fe8355015a2c340ab899d0c0602fc6b080d51522010c66080d9001a00ac21a83cf08b60ffc09a80b481b31f043e3899d225d03563e087c7015a2c344ce80d4818b1f043e3860706be0d8403c80d3141602b4586899d018a2f1c0208a9101ab035406c8012818b01e43e087c724a609bc69987c319f2031466080df00f509be3e087c7015a2c343e18cf90f8a33dc36186c50e61037e3e087c70c0e0d7c1b0807901a6282c0568b0d133a010c05f8a911ac2035489d40c58f821f1c303835f06c201e40698a0b04de494c3e18cf9133a1f1467b860301be31643628d33017e358403d8033002600ac06283d684df1f1c3e1868081bf11cc062c64f229502b63e187c10f8e33e417b859902ea1f1467b87b70c0617f406287e1103a246415287930f221b043618ce504de053454885230562043c40587eb116e037c60286770a2a463c26e8495015a0fdc2508cd919d616e4275839900f502b615287c30f821f1c67c82f7018a1f8448c85990f6e1e443e28cf70bca31643c986c319ca05d440e814d0a2a039c4ce811900260d8467883ff023e2d7c05692108a2b04643a780790f8e1f0430385fd0bea10d42bf84cf1c8233c206fc7c30f821f1c67c859902ea03143f0881d097a01e4303836106be019c06f42a5932a03143f0881d0f861f043e38cf90b3205d403c860706c20d7c25e806901bd03de3168c8881eb05d40a740c58f821f1c0ba87c519ee20340628a910a460ac408740c580f21f043e3860706c20d7c06280df81a6282a062c7c10f8a1f1c67b80df19d6145446288270f8633e42cc81750f6e03dc19c82a503aa03d45af85bd0bda03140b140f792061f043e380f718b21f1467b80df19d614544ce87b704de036c39a86fb03aa03e400940df8f821f1c07b8c5912061f1467b87b701fa0754152826f01be339428d873881ef209c40687c10f8e05d403c87c519ee181c1b0835f0fce2a4442e85db0a2a33ac07b80fd16be075418b81630116033c50587c10f8e1f1467b885d0a2a33ac2ed880d0fce2a441558867104e1f0c67c82f702ea1edc07b80fd16be075418b83430186058a42ec7c10f8a1f1c67b82ab0f8633e436287b712061ce23f3c2ab02ea148c08747e5804607ec0ce47cb85ee08ea38dc7c50f86133435b86e88d47241c40742f590d20d0a03cc7c10f8e008c03c86a285e3189432c41018f8e1f0431f869a81cb1f1c3e287c106be0d6c31a86590c4e480c34d40798f821f1c38d8a910f8633e44ce835b06aa040417b82f105ea2c3462c8c0502a203942d580791416010c0208cc1178e476c90c8195241e193c01c923882031f043e287c719ee1c6c54882b10a461f0c67c87b7020216642c88b0d19ca039462c86c50e721cce0bb89090fce2044087473199ca039462c44118c524522080c7c10f8a1f1c67b871b15220ac4291817700ba1f0c67c87b70c0e180c2fa836106be0d6c01a802f006e043c068880d101e282c3f087e3103a226443488c7097a2c340a8921116be1cc42f685b70b8216f46788cd919d611ac1fb810107b226540ea8411062e0ddc1a183cf046a330492c8c2324ba074c34a86270cb11cc63e087c70c0e0d7c1b080d11416180c2fa847508fa11e466c8cc1132a11ac21083ce8e3701743e187c10f8e33e43e28cf70f6e181c1b0835f0e3603cc07c80fb005e03645af81d519d603445868173054a0c5c28a85bd1416166417b91af019247aa38dc0230f8e1f04351c99d002509be3e187c10f8e33e43e28cf70d861b1467280df18b108fe493885c81b31f0c3e087c719f21f1467b80d924ca339436187c10f8a1f1c67b80f901f607543928ceb0df639a211dc7b712321e4a06bc909014b2334408407b8f8e1f14303860301ae0f3c03d86210cc608ec0fe923880f7180c30380d7079e09bc03d87c70f8a1f041b0835f24ba263c6608cc3197a340473086c51882039406f80e715f2498c15886a3174e08fc02089ff01a6034402e91af002602940538b4906363062351c0d724ba180c30383cf0f821f14661826f1cc21b1462087c70f860d7c1ad81dd08e60e56316867c81af1f143e086070c060d841af835b06de00ac31580d707aa0e4c21880d3072a330c506804517922b7c0ed43958c5600ac1b786070c06035c1ea8395099e0e4c218841f04de17d438d846b06b60d7c39881db0c0e0d84069860307aa1f0473086c50d4627fc5d38c410082037c54447318f8e1f04320822f0d351a8e3e387c10d4618f44cb46a39caa38bc3e086030bea143473184e70d451c6e303835f06c2) (ReplayFast.packedGroup 6 0x1d4c63f4a959ba2139c6ed4a93a342376a1b0c64106c12a460c3825c951f243c4408a1d86d20e8245bc1832499075645b889f0f86075445b875519050d861b087c10c321f0c3be82e104b218d46ef4a0f805a0672506c7c322f101e603c861094170da46ca911a94130da46f9911a940f398c2738e5493bf448443a49c19bda38ac1b68e3924d635fa46bce2b06da38e46bf855311ad26c60c39146934b10dc8d949a385aa362a4c6c02f13191f66308800b0fb223624d0c28d123b0b548a94361869a26841aa822b03d20b8c30d83610c0e0d7c01781650026247405949a18c6a35724cec21122a5265e6fb8e2f1cc601ec8c08e54932b186c30c898f8ae612ba4c6c165021526161b483a50016220448787cc80f31d643af807891af235c24f491d8046034a48ccddf00f6454c6fb4905a2ea06aa40ec75518fd1be63e287c1103a241437c86f7181524163e087c5103a075437d8c2091d300bc0b280ba91cb0d6c1a6829b00f6075246ac8db0c2122de3e181d518ce1d4c634489f8ec21d6c03c487382ca050a434c61b0c26009c1c9486791aa44ca42ec18522cd20ae41389cb0136277a413c093012a2c8a370cb4313ed1b5636a86e10c3d209612680ce9043173c286481d981a309460f43d38926094c06843d187a218041e94811890247f2407c4890b3a182a352c7bf0d491b9637285a50f3d20263e182bf0dba1d22053c0a70025201e17b8790900b18ac1c947eb8c560e5a3f4c5270b9a120c30547e786f211dc20a47e3805e02ca3f0c67924dd1f3e28b810e8f6f00a4902414f82f201a42cb814e8a3705d41798067029d12f635b837509a212b2155c2b10a4603562f6891d021d01e63e187c10f8a33ec1b0860706be12f40698a0f02f201e454a82b10a461f84483880f021d01e630380d5005e1f043e1835f06c212f40698a0f0f8a33ec4d280790f6e49a462e801305560374674851b0d8e1ce448289070f9d1f863e087c30c0e0d7c1b084bd01a6283c03c87b70f9f23a492244bd8f861f044d28023097a004a38dc7cf035512f601780d481af088c0f440d5897a035c06a8d5d0db31f1c3e282f18c7203961e182f081ab1f0c3e083610c0e0d7c06a80d1141d035606a80e5096203dc06b8d411a9600843e187c11342268c01180dd01c6342454a8b110086010403392550701035606a80d71ac203dc3e187c10f8a33ec1ad835519d21b1c1408c5c81af1f0c3e080f706b61b6406b80d5134a0d541408c5d22620d843e087c30c0e0d7c0688a0f01ae03543e28cfb134a33a436380bf117e34ca36cc7c30f821f1467d8a950a460ac403c860706be0d840688a0f08fe09040bc87b7021e1c6c40846638c6a196a25ec0e50f821f0c303835f06c20344507802b0052180c30383cf0f8e1f1425e88e50cc512fe210808281cb035c3e187c1134a004a06bc0370f861f0430385f501ae357471784bf1c9211ac21f8cde81af035c07244bf8f821f0c303835f06c2034450780d7198a00344d28d5d097a497405f86330726108469640e58f8e1f14072866281af1f1c3e187c10c0e180c2fa80d7141e12fc21b83a908d60f5431a92150d4f084406b87c70f8a181c301835f06b60f541e786250cb606c40e986a70db21b9c44780bf1a291b9e05f8d1c8db300340fd842101091a9e6a8888f1a8912fe3e087c70c0e180c01b83d50c6a1a620a5c8cd1011035e1b0860706be034206ac4bf0f8a1f0c06b862901aa052c37686e904fe186401b87c70f8a1f0c3e083610c0e0d7c1ad802f006a033c90c8a0f0cb612f20a5c0d5006e136c3e187c10c0e180c91d83cf24ba331206ac7c30f82269400987c30f82035c92986a701aa03740a546a781ae03543e287c30dda494c3e089a524d2052e54a814b130a283a0a5c7c30f822694009802b2476498206bc7c30f82269401180d7002503ee359862301e718dc30f40d7a4a6035c21087c10f8601f4507807f1622008c02e89a50d4e0f6403c847f02f21f0c3e087c519f603cc5b186d919be0fdc67a858d023e052c4118871119e485c07d8cee8db301e423f824102f2024c2e080cb100a249c44f84488d4f2a5407480eb0dce1b64020804324c22f2c66284118c92187a06bc0790f821f0c929807d141e11fc120807f1622008c02e86c10f8a33ec4d287b7041e104408c88bf0d4e188c01787e119be05245b180f301ae2a523f0c7c70f8a181c2fa846b0c6a0ea432c414982f2024c2e080cb100a201c49388ed104a207c0b08337029110463e187c1082233d44d283610bea0d3400987e116c600bc0b744118bfa17d42bf857b0d6a10423f0c07908fe09040bc87b70b1a047c0a588210e37233447786a48d4f00dc25ec7c30f82181c301835f06b607741ea8bcb008a3312137c599246a12f211dc5010209036e317871a81ab09bc08c86c106e2181c1b0835f0026035406980db0475035e0bb82b10a46043c06b873884771a9c11d40db8f8a1f0c06e80db0dd91a9e03c87c50f861f043db81770fc248dc67d86a7141d1f8603c87c50f821edc58789c10d4f0ac435392448f972484398c8cd10411a9e0bb87c50f861f0447388e90fc21f8c407810f0bbe148c67d87cb161d08ee03c87c30f821edc4d88a1d152a11fc120859905ee1a9c8d3823a8b7b1acc30f45158c720f5a137c355069a09bc17186b50f8a)))) (q (q (ReplayFast.packedGroup 6 0x1a9e1b486a68e371adc30f46f3924e212a373d129105d1a9e0c2871a84bb061c141825c8c0711fc2f688c911da23ac92244af8c42196224ec2c903d6079a1d0c18722d90d7e2a7919e86b70dd42574355844600c40dc425986e6187a0eac2e103d106b6017807b802a004a03cc3750c3d01d61b087c70f8a1f0430385f506be0d6c88f86990d3610dc108822b08d60dcc03c81ad132a01d407d82591a8a24646e58de10c2a196c03d81e703aa243c3ff81d303f63454028834d817e02820eac1eb0376061c3e6882f069a366c0fd81d51a290d360c38a0a84b301e40d680750c421f041b087c70d321a6c115807b03ce10dc108911f00f206b403a86a71aa21f1432c865b076e06ec12c890f0fde0d340fd8d1d0dce005c026434d86be0d6c0e9425983761f041b087c70d3210dc34d82110456181c2fa846b00f206b403a86a706e603ec718807b03ce07ac6f68d51030a26543e6882f141636b40fd8d1d03ab014400b800a80f70d843e087c70d3608ac30386990bea11ac03c81ad00ea1f0c0ef807b06e624620d6c3611c3501d61b0911f00ea377a051d12910a101d603a8e2e80f7185433e40758c0e1f041b087c70d3217d434d822b08d6096446b8185132a01e41b98211086e268c30a86b300f6243c3fb88511152028c6b38e5b1c0239ac0d681e700ea14e4408849d096212dc6458e1e80eb07ac1b983fd028210040a2807f1a72014405f8074835b0d7c1ad8355069a0b240ef825b229e097c8bb8dc481471f041b087c70d3210dc34d821100f22654115807b121e234c4d18615030a028c3e387c30bea19ec30888111bf9028e1b080790f821f1c34c84370d3608444d18615141901ee3e287c1110220e41d28af9223501e612c86070f820d843e386990bea1a6c115846b06e610dc88f87c500f235146e8836900f606b42b983fd0c4219641db83a1110623ec40086f30422077c0a1814102b201fc68a8051014506b603d8361223e01e46e887c10f8e1a6c115836904b2181c34c85f508d60dcc21b87c31bb620741d28881121e2144454849f093614e425881ad05c21dfa0d6cdcb030e0d843e287c31bca227c12d825f0dda1afc8e4407b86c2447c6ef807984b2181c3e083610f8e1a642fa869b045611ac1088437223e0d6c1a681850536235c03d807906c21884447407b8c0e1f041b087c70d3217d434d822b08d6096446b911f069a0d6c14d8185042201ec03cce351c7237b414681ad108220e4431890f11b6214403c857303aa0b248a94079830a265403c915880f7181c3e083610f8e1a642fa869b045611ac12c837300f6185440184df131e180a03dc6070f820d843e386990bea1a6c115846b04b2235c1b98211086e180c2b983fd0de6077c0a1814102b201fc03d8d671c0239b469c828d00a246dc88d407b8de6181c3e083610f8e1a642fa869b045611ac12c86030ae6077c1a6911f06b60a6c03d81d491af1f0c3e082e1132e1dfa301ca071005096630387c106c21f1c34c85f50d3608ac2358373042210dc88f87c50f8617f41aa834d11ae180c70d80fb04b2372c6b98ddb1bc2061c48c86b905c637942be88e492330d848e442598f8a1f0c2fe85f5030a0964918857d0d4e38e46f68d7f1c6238ac472c2d50aa632b48bf8cae8d4f0d8444786151345180e46b83610f821f1c34d822b0c0e1a642fa846b06e6084421b911f0f8a23946a28dd11b9635cc1b4818700ae180c32c83b707422204441890f11f61f34400800b0142005400983610d4d180e31386250c05239646b83610f821f1c34d82110d3210dc48c888f0c2a239248cc259134123961b088d70c0e1f043e386990bea1a6c115846b06e6472246bc361223e377c1b089191c361f143e085fd0bea061412c92310afa239471c8dfd11ae2be44e048e584b20d843e087c70d36246410887c511ca137c39282831cca37dc48e8d8a9417099c0c648e58f820d843e38699086e246470d8259132a0e94440890f1152395473288e51b15268e1b087c50f821c8c390828309be282a48cc361223e24646ef49a19c6a38e46f689a11afd24661b0911f0f821f1c34d821104b2399448c8df690070d843e087c70d36084434c8437223e2bc2330c8631005180e1b087c70f8a181c301835f06b6074c1e78660932b0da41b68e2a91cb154c24f43618c820d8237cc4df02150d8631a8ddf0c7a18d473186f924460d841a689950c7e18f431a86950422186c3e2835b053638bc7328df711ca01ec558843f1c920ffc48cc9a312312ac65588a0a95f3137c1418724932b265431a863d1cc50ffe2b983fe95e301ec50549958c6a2652558c6f718f1265631f81e906c2022c3e387c10c0e17d434f843708d6377c16486f92462265426f8e2f1bee0da41d28881121e21448ac4a9586d20e94381888511fb238c47e4a9383064642489c8e31225037600980dd0209265e2bb82588df318fc320863d0c6a281c37c481d952a378a37cc6351bbe180c2fa850d069a0d6c14d8a930df21a5431a8ab124521f0c0c288e5132e399403d881c95632ac417092311bbd1be631a86f91cc52b7e10181e6952718d43e387c104221a7c0f4843715262ac4503ca071c5d2a4e30c87c30f821dec1708539246237445498de295630b244cb81871bed265e1a6835b0536180c2fa850d0f862394732807b132e) (q (ReplayFast.packedGroup 6 0x36430a91788ed7244c3b5518380ae1f6a8c0c20303c945fe1b588d0a2eb47d41c051678c5a187a8aac3ab10d9453e2a7849e8f131e2442551498a020eca587c051161d451e010818e941b01445065137a2d6462a899c82f224206aa891c2030869447e1f88a8f951e223288ec42707f539b64f68a1c9cd70ae43a54e6982ae0c0c0774e638b3615fa72dc02d07253906197816e9c731af42ba84ac9c6b0edc32e4e3180520672717c0bb1c5702d470fc24701a5386e457849e9c2b139c1d240a38146445a700c83f035137f61d591fa99d70a0c6754df3896214e42564ded850606da6f2c28d0355378e26f8de1896212aa6edc6350c3d37462ba8cf09b9710dc1d24dc586ea004a121c30104860d8a6c3c63f076134ce1b58d329a4b349469183629b0b361c6c283629b5b12dc3684d9b851a445a6cac1bb0351362e0d581bb19d6067a6bfc63b1afd360e27383a29aff07240da4d7ba3be1e926bbd19707e535ce15d81da84eb2bc447a41d183a209d49334d6b8a72462a412c48d1049359e26f849a9ac3126c6a8c3b709be0eca6a5c29b0205351626f83a49a8300e40198f2c9a73140447283b309060ecc67883c70abd34ce3e88cef232e2652659c4531965347615c8748878b114c1e283b09a2b1af4255490f887e243c50e4d118422446a686c6bd0959342631283c30725340e26584ac932b0edc4ca4d01899e220267dc2c30e91157e2af85690c1533e6013839299ef20b457c4cf3899a12aa678c6bd06b5073631d81cc99df464c1bf4ced887e221c1d241cd839a0a440db4ceb84be445a433c3f1232e219a674c3b7071d339e25888ea99cb0fd4671d1bd2315338644383a299bf45145484ccd8f421c12662c6b50c46187a661c4b123151ff61bf80730ffa21f2660d13706fd32fe158884a99670efc1d84c8b8c720f0c1d84c8980560e4257cc1c115f131fe2408392984b18e46124c7980321f6a634c8290685317689c83f498b70a3488d4c5980560e4a612c3c30765308e20084b1072d30862948748983f14e424f4c1986de189430f4c0da26e0fc2605c267222d301e1db84b123e530160e0885c934326843d24927924e18425e5c393072e0edc2588bc987462f1e8ce849a972b006c3ed4b6390ae445a5b0c1650fc5246e319891a96bf12340684b538a6e03ba13cc27903412d263b6861e96230dc445f421f8c82087c0e281b4885f10bc1cb4b0f817e01ca586c3bb07452c2e3d086a0932b26541d84b039b46212a57cc019031d2bc626f843707692ac624d916b222d1e5e35a87970f01283605f80170fa21fe40394a0b84ce281e88b89c1a2aa064a239c36f0d6a11ca4d1c4b7093526864658928932f05440444995886e0fc2493c8af0935246e01681a0921f0fc41db840107252436364825a920f0dc464346ff8f421bfa47dc43707e923d62a8849e91e710fc1d248ed8e0a127c3d085390f05238e18c91e091c305d48f548df86de47da0a4c47502910aae0bb82aa84df05d413748dd86ea47e2466c185230523060ba91ae8fc30dbc3f047cf82ee1f3a3f3c58f0fcd201e3dd88068bcb1ef42f248718f8a486a431c7c51a210e0e1b383828e731ef439c47378f7a1cda0a6c17502991e8e3dc87a28f4b1ee43d2437d86ce0df21c0c36707010dfe1b3837e8e6b1ef439a478d8f761e320c7c183031d0e7e1b4839e87470da41d141938306064a0c8c183032106360c1818c819705e4065410f82ee043a3c7c7bb0f1d1e4e3dd87928f171eec3c547918f761e421f8c36b07e10fce1b583f287df0dac1f743ed86d60fb21fac36b07e921864388860909321c4424482390e2208a414c8cd1051002e431800a90b3218c42c481990c620623fec8630ff91fce43187f28ff723043fd47f191821fc2464c8ed1191228e47688a2913723b444d484d91da2132422c8ed108922e648388b8916b241c45a48c79236231a45ec91b1179226648d88988ccf249c33348d991c623d240bc8e3102d1fe647d87f88fdf243c3f748cf921a23ca333c8dd0ccd23264708666918f237c333461191b218422f6c8cf0bd9231646485ec9187231c2f6486d918a17b2435c8c30bd90d0e43683428fbb21ac1a1400b8fba002a3e6c7cd0015263e3e383610f821a6224dc36d0935127e1b6849e82bf05cc0af416182e6058248ec187229d096e0c3825a835706140d541a7830a069a0d4c18503510e961b483a482c705cc0b148118b8e2042372c7c30dc920960c08824897f009c25f480586de20123f5c36f0fd524663df924491d70dbc64548e5806e488246dc36f241d235e29691fe91a70aec90c489f89124802447c025233522061b791d490df0aec8e647b58052470a069c18101a503360c080cc81a30604068439386de0e4a067c181019d055e0be815687f70dcc1fd439186de0e421cbc36f072d12ae1ba84aa89530dd4254438f86de0e3a1d9c37107650ebe1b883ae87630dc41d844ad86ea12b21fcc37307f10ff61b983fc8e9b1f143a6474b8f8a1d2a3a4c7c50e911d1e3e287468e8b1f143a2416f82f605ba3cfc7c10f6916ae3e1879e87a706041e94101820201d2183c3070b552196320911e90970d0c2f691ed10dd2106432834290730d0c438886e903b059405a48038c7e119c01983b486bf0da4273835e90030dd48e447ff8d7a47223fbc21103d1) (ReplayFast.packedGroup 6 0x49bc92c81b10c5a4a049438e30a53f17243bc879ea53b0cc419381e89b8f0ca46e3529b8ba64a66196879ea52f0fec8d983b1076a49562e29254a52b0ad40cd529388120dfa948c1fd0c5a1a0a941c5d11c8149e601281fb0fca49e494181a099cb153c672528f8a9e462a942c00d03ce07940ce81a124fe0be4942528d8cfa4a2e34781e4a5070be494152898c7e1a72943c1e703ca4a161919283848a0d8a940d259005249fe0d082bb033949e60fd80250fca0aec0d0526fa4b207e493c926f04f1488e01c9222a4fb14cc3a6526ba4d6013293dd0950776422a93cc62d24b149de2d1860aa4eb0674180819ea4e7142c084526f80524962936c2fd03cd49ae3f9887ca4d308940dc526587760dfa92cd259030e060c0c282251fc9495e01c8647076a141c92b52598306061c0c28fe5006a060c0c381851fca496432081b8a4c7171c2e6835aa4b3061c0c181851fca06c401a82950522089492c52618c76331292fc57119e149760f482fb03c9496e32086a0a4b3190491c81b4a4af46cc01c83fb24464956293880ea4a746f424f52518d6e0a92926c4350cfd1c2e15c8e6b0e9a1c2c152524b8402492616d81e6a48f21dc8cb922ea48b008c8e64d5d84063572921c41d0782182a920c647007249028f8c1e506420ad48f85241836a0ad40f48321247348e40f4523f83fe079a91dc437017a02da91cc1e523e3092c17d836292e3072431d865e83e707cc0f2492d806224b20d8d239036205f40bf802901d524ce0c0817b125906c60d8836f126645840c38185006a3722499c1b100560dbc499801283630d640c0817d06a60d741a58183036225c46878d99804646924b8c18102fa061c4478d16836306c40fe923892b748fc1c1492d844602ca0d8c05d0306061449681b11b32254611281e4927b190c8f849338306061401a8d98836317fc304843506e6061c0c280290c5a06840d88dc8925b06040be892d12e224cc0348950925b0604496806d00ce24f2496c18102fa256c035892c836300a4316918503ca06c40ce4d9f9b3e351c028923aa47f461c8c54d9f830205ec3f182231b92077c108817b02fa367c68b8053247d367e0f581fb247a367a91fc13b1ae948f60e081a919ef33dc41b523b8406345a91cc1870306367a91bc02b01d548d60be817f01d548c633e867f060a48a62d485aaa447191c1d85221844a07a2307c60f0c1a005c3e6521b8a4a48662e6860aa42f18f43d48720a42b003400a91290fde44841d1804f0356137c086828302114846332855507e944fe1b5913ea41f034c12381e4a4170ae468e874d0e161c4c8e452058e2a3472901c5290e95480631a8cc4a3ff140c35d84aa90c70b0c43151fd908607ba8fcc5cf065a1c743cf51f7883e0fea560cac100d201b44ed4ac1958201ac4dd425384a6034a327c5270a6a0422208c64f082147d601180e8a3e300dc28583b482c3494408740c19052232c0608160a3df14dc3a651ed8c36185c32d51eb8ae20ff28f0c6b9237133e62188cf8a3bf079419181e6a3b718d4354869ca3ab16742d184aca39b0224041824d01a110ce310843304871aa433f407580ea090a69cc0751a71157e03a855e901f01d440747e980ea1fa28e1c07523dd46ee03a920a8c1701d4305436380ea0d8a8dbc249235f07dc0f251a780ea07940da81b903ee0ad41b149a58a7226928cfc401086e0fea8bfc2c903d136ee6dd8b5a95df047c577514b80a21f6a895c8af11ed36fe01083811b7e0642893c437143939260dd819e963b39241c14b1b924a1e9257ecafd169a047464c4a9995322c740918b1a9ccb12842bd4e6185c2079a72ac731029939260c191f4920b06144824e1392221da26fbc3b71439377e285829a9b7732bc08e8b089abb008c0424d2d9aca02825a0c82d03212a3e2a8918a931f016c1fa43eda24e0fb2432c02106fd1f1e25b83808f8b455c3e1d145222d1f0610881e48def20b454946d98ae60ff2303c753168117f621083fa8beb134425544af887e2a3c917439d8dee0e72080c039076503de35e861e81b70dc430f40d989be127a03ac7c101b6392403a898f08ce10dc06d8d5d01ee01646dd818301b212bc2fa886681b301d44c7846701b635744328ddf01ee36ec02c843702020844315914b080203644469121225606a2257c0db233e384a1f8c02107050d86015912e81b7036c1db83610f8e1f1425740db8bfa036c36c807481b717f41f880db1caa1f04724836b0c560d8407b914b08e636ec20084311cca060c69686650a9e015400e914287e339844c780f71b7617f4315914b086234b400e87c11c9201543e387c30cfa07ac200843701b2222c416819304ce37da06cc7c11c920fc41f786650a72036473245fd8f821f1c3e186070bfa45fc310867d224619ea8bfc0f71b76384c010919f06fe44d42fa81830f8245fc724519f8f8239243e387c30802102434082031a5917d63e08e490cca399443285f52446377a8c4c8790a9e45ec8c55137a26e096a6e1cdc3035144f61b5913c8beb1f0430385fd0bea462406c84350af6466e1708adea2eb060c0109174a32744d41c047c18f8201d25e3cbc70749307e60f91b2a32314041ad518f86fe36fc0c947c186c21f1c3e084590d31462608087c70f861f04340867b03be18543be40d982021f1c3e187c10ef6))) (q (ReplayFast.packedGroup 6 0xfdc691800d22da0e8224cc4b1086e12640bd817f09be139c0838d3505060a646898d17231622a445891212327216497143a182f605f40bf8d1f0276464c16483a0800f001c8b6c099011e10dc4dd817b02fe14e4970800d22d9001e04783f7030205f46918006a33b05ec0bf800d020912661d2919d09314b861b9912ea2db367c3eb4007811e026421b89bb0a7205ec0bf80070506041c594c4df0fad001e68f817d02f604ec164919302fe001c8b684df020a02be00680ea813326ec0578b2925ca347c8c98099007205ec0be817f0a7204ec16492e701da12c48c588b110b24b8454852e79a3e05f40bd813b0592464c0bf825f04b6215c4578d9f093d4b960c0817b12592ca604783f7165102be6ef808f07ee2ca46e7808f030205ec0be80991a36014c6be8de902760b243f1817b02fe084405792e122a5377e1ac817b069605fc01b81031bbe041268fcd1f00a2015c6854d1f9a0e014c69d408f9a3e023a915c7a92455023e0478d5b00a2447469452e3a2362a4404bc21122fd023e04b911d011d367e26f8104911f040c08380370a19023e0c0817b1a3226ec29c808f111e014402b8d351a16345c0bd817d02fe04ec1648e271a2600d41d0c103020a0a0c26f83a0911f023c4dd85f702f605f41a585391a0e358c0298d3b0aee1e7c6a3813b0592223c35082251c4e350a047c9bb0bee0d2c29c8211011e341c6b180531a7615dc0f481e50f3e0b246cf86a1111f18ec31c8d43119a026204bc37301f618dc8e48539137617fc2fb84950d7215f404b84950c0a17fc0c0817d097e13741a9835902fe223c96fc28101d936c60009258812f24f404b871782f605fc01a82990205026668d80511a99025e0c0817b012e346c0288d191a99025e0c0817b012e344c0288d191a85025e0bd817d1a3e025c164813a812f18dc6d882110e2e1c64350408f830205ec04b8099011e272238bc21102f605fc08387170d4136c68c9817b02fe36c48a9926b8506041a8c9cd1700a2351a6d8c6150c6e137c384849f115244a489083a30352354e1db81bb0cbd347e0c0817b1a3126ee68f91931a3e26ec02980511b6126ee4dd8d1f1a0e015c6a951a58d7647226cccd991c51464e0c0817b0456118405c518f830205ec019845b016936c66ab85731a7526ee4dd8d1e9b3315cc6be4d5386b20d4c1ae834b1a4a15cc6854d1f816606040bd817d1b32354c02880571a3e36044478db102760b246f78023030205f40bf808103d6461412f80e8a30b00044e0c9c104b53666059805900aa341c0c0817d1b31348e01180829a3300bc05a4b2983023572590c3bb011902ce0c0817b005e08ac059423b82f605fc11d4b158e761baa40dc0110a8b18f435d861e87db05f40c091a48013001c004866507d9057e0a6815f0a8a206a564c021231d29b61d18d7c811b008c0464a19821e1a8c17a49ef866e0ce466f49bb8302109c6ae48378c46069e39d865e811b06040bd808d138e069c41b8b291432010458a81af164200340598d07011e00ac68c801506b20d4c1ae834b0052343c1b381b102fa05fc536408d943200ac68c89bb034e2b244f7804106960d741ac83530052343c1b38015036205f40bf808d14db31e4005883310fa4b7a4f7c9bb106e00a450c800f001a00540c089ef14da27848c289f90b26147468b834b06ba0d641a98d0f04ae214442787ef105a01340c982ad05e6337e0b080f494db069c0158d190052003400a817d02fe097c07684b114da49ac1c04a6d86960d741ac83531a1e06040dd8d290c7606d40c581df13b5288e8c9887e943305fc0be8a1902f6288c56488371a2e29b429c800d020a137c1d08d230a02346c1d18cdf11092b260bd817d0592047409d8d0a906f00340bd817f25c102360468d07001a24ca0d3c02b1a32003400a8359030205ec1a9835d069605fc6898ab50052343c0e089cf162a2b2441b81a725c30a0c081483782fa05fc41f883710f620b496fc381032212c496ec25f01d92b26006818102f62b22536c17f02f6288c0be813d150e047c68549e9830205fc5c68a6d008227a2564c211012202cc6834ab586b20d7496f49bb86b206040be835d02fe26ec50c8041156a2b2496e81af25bf00a40e952dd82fe05ec0068102959305f40bd8aa1030226ec00680b31592024468352db884e1a043ba83fc8157121c05552d98c2a0c04182868283f307e413c4e658b36171473252d78aa6127a96ac6211bb54b4e21f89848ffb10243fe51ed848a09248f652d18c3a185c37486ef060a0aec1b152cf86ea0dc4293850ca59b0ad412281af03b51cd61588734a5970d9c1b590aca5930c940b784fd0b960d6a963c553231521a62108868a58b14b429283b2841708341038362840b08141058362a30f126c8c383808dcb0c1437252c388b60fea960c6470072488c1da852707ad4afe31d865c8fc31f8437652bd88c20fea95dc7ed00994ae601a829503714ade24880d0a56b054409d52b38c7606da958c1b706520acc03a47b58f6a0d8a957c3d707654ab619985d702dd4aae25880eea553121c06952a782ae03b2110c22106c549be0fd926ea37f1a3c8df52a583fa18b433f52a38b3e19ea950c1fd03394a1e15c8362a5031ae48b352798c6e4742937c1e503ce477c93c40ab848e02ac0675259896e256a718d25903fa) (q (ReplayFast.packedGroup 6 0x6041a9835d06961e0c3bf86bd1b0a14ec2a185490e5f279c4e1885f136d152667f817b02e205f40bf853f142a2b6c56a8a9d15a6148c33c80c105ce2af229fccff00ce019429f81fd141635a229fc06702f605c45ee8b190e5e2f4a16bc17b02fa04fc6b7815f06b206041a582d70efe4bdc6c98d7505360a344f58c7515ae19e40338bda85af057c3d482d702f605f409f83590c0a057c97887490bee05fc29f81051b12188435486350cb24b3c96a453f9b0217dc0c08609005e00dc69d846b1afa02fc21f8a0285af05ec0be813f1b2635bc0af874f0eda4c7c6ba828d1906319c5978ad705ee166418882d7100e2184491415f82f605f409f81810c1217fc6cb8adf1a1648846b7815f06e60dbc65f895f129210d4034899282bf05ec0be813f02be4c0469d415f8bee0d2c4f1879f02f605f409f8adf1a16365c304808b0ea236040af87f70a7e18fc6be846b087e2fea29fcd810a7e152430c808b19fe18142fb8359030205c4304817f25aa18fc3a58d7d08d610fc3ad8761181e328453b89f10d12148c3018c9e8eb706040b8817f183a28145468cdd0d12148c3018cd882bf05ec0be813f1b2e1d446c089e306960d641a9835d180a153c6c287f719aa364c0d18d970bee0d2c3cf835906a617fc35b85ab1aea0a6c146911b107a45140af87610eb63232626c437227d30160bd817d027e278c2fb834b0f3e301421b86990d523622602c17b02fa04fc56f8d0b1b2e1d446c0866500a206c489f475182f605f409f89e31b2e17dc1a5879f236607a40f383fd042207f433c84591ad235f46028c4d0ea21d643af8cf4989b1d8c3ae8cb493c705ec0be813f1b2e18141ac83530bfe0d741a581e90422089431e8d6f13c632fc97c8d8f189a36048d981e708b20ff4981869703fa35f433b8d791ad2187c35d8c051b0a13743b1875d096e3292626ccbf06b20d4c1ae834b0a9e335435d8d8493c705ec0be813f03d208ac69d8adf1a3e18f46858d9706a617fc6268d810cca331c1b892f90b56335430a89e303fa19f4347893c93c735d46c7836b03620d640c0817b02fa0d4c6b48281003a099c3e88b2513c62b3c8cb809300d248ba66ad2d51b11331e0bd817d027e365c31e8c4d1b0219940f4822b1a762b7c68f8d0b036217dc0c086091afa0da4235843f14062bfc1fa8065228131361b981e707fa4c0c0fe867702f605f409f8d791ad218141ac83530bfe0d741a592f90c3e363c35d8d8509ba35d414084b704ce31325fdc18102fa280c66b8c9d15fe1d54033806919aa2fec33c8cc6980b0da46024c1b830205ec5a78a030122306a99bc6a90c6a1a6a99ac63d25f14cce35d84ff06b54cc623091b2a65b09043524cbf86b20d4c1ae834b06e60dd49964c6b8a4632fa0afcd9306b205ec0be834b1ade0a6c1468b2718d6095c56985b7063e0bbc2c6815ea65f109c1fe485f8b1a0c44174885ea4a7188c39d86589cab188c39d865a96bb494c1f9485f85ae395442f40c186220302397c31105d21cbc060c0c110be0b5a004c0092279181e303875b0eaa2d72303c60716714cb66c2854f1b014cae22c8e449433090450c415d8482148c15882f72656057450c532b8b3211fc1555329931605ec59c817d063e0c5c056932118cd4c9e302817b055a0aa458b8b250dbe218a98ec60506b205ec49589230f461bd43a486c10db64c72985c6050bee0d641a5870f0e964c2c3a4532582f625b40be830d06262cbc99080ac8f1f05ec08e818113960ba430288091a3a4c5c5ad86c10f1e247c991d24f12314c8630285f706b20d2c388874b2616347298fc35906960a6a98ec78f16b54c6e36e86db01d922e636f8b0089db230c45c84eca63305ec0be812902461d6c5574b09830205ec4e2824116752bb60bd817d167a047c5764aef82f605f45774b07830205ec4e2847f08ea2cec3458b34942f05ec0be817f142e047c51042cf830205c40be817f15d22c2458389bf14362c1416782d30f760ac48d5c24108fe46aa5accb07023a2d6298bc11d0b322d6a512c17b02fa05fc512811d14354c561518c6998d2058a989c17b02fa1d843aa8dba967f05ec0be875315df2bbc59f5311806a06da957d2fd111228724d2c87510f244a48bd8a1d134a462a3cbc59d0f2d37e697d92ae9bbb07046ee4dc19bf2099c6e0530f826a4c362d08156a61748043cf53098a2616e42f65307849a034a982c05700154c0e20f83fca60308ac0f452ffa44e49546c352fd830a002a97dc3b309060ed297cc6b305494bde35c87829447288c1cf52f587fa12048d952f388321b62978c6b50f2a1e02977c633099e23aa932c01b24c94bb644a83f490a7214c455825b2316097c25880f0a5d7175c3cf43ff86e60ffa974c22704360d8a217c027085d14562f885f3076a14541d740a7840646041b78431004e029c04252e783264b9624e825aa50b0b240f3521b8c5a4a128eac3c123e545f624086bd23aa1af4678921b095945b61bf8d3587ba2872691c4c311012c7626384f5095126ee1b38b1c893347dc2e383fc874318dc60c409986da45f2047c6390786189432e4007800e17fc2fb89bb092a15ec2bc817d02f60b8409d4007937606040bd817d02fe14e404783f70132001c2588d23093201441d0916d1a3e351c074825f02760b2489b43a1811e14e44dd817d0302) (ReplayFast.packedGroup 6 0xa6a0b0c171018205ec59c818113e605fc53d82ef02be1ef4291826f023605f40ae862913164bc44f380ad063e286465585c302c211d4049818d04722f94337875b0b32232c4908792831b1f744258557028e032a0aec17f14f60bbc0af85230f7a09bc08d818113e605ec59c898b018205c40be83530bfe0634655815d143232bc18f831b062e16ac0568c11027e1db402080431732324420892cc831b05ec59c80c102fa063418f831b015a1a3460843418c6e0cfe35c91c8831b0bbc0af87bd04de058408d818113e605c40be818d1072207c4918be500ce34bc043866d0eb616643c9418d82fe29ec177815f0a461ef40b0811b030227cc0bd8b39018205c40be8239046a2f94608818d0ce21a343ad8c99015a16643c984790b864552177c26f02c2046c0c089f302fe29ec060860506b205c499482ef1a0a46ac4388caa85df0304994826f02c2046c0c089f302fe29ec0bd898b02e205f431492f113ce02b43dc82ef1956090450c88390bbe14744918ca30f261b6c65742ef8c52262c4b1426f82c2046c0c089f302fe29ec0bd8b39131603040b8817d06820a8c15882a9027e057c61a9321015a170c17786dd0dbe1d6c65185990a3a1e4c137892100ce01a44658be515fa11fc3388caa85df05fc53d82b102be0a8c09f898b0c0a482a0b0c17f14f6262c30286c102c20a8c158813f2416057a0b0c18113e60cfc5f28239023605fc53d80c102e205842f385df0a46146c0af873126520d0a0b0c3530bfe1b041778caf0b5606044f9817f14f6262c060860502f605f43048043192205842cb859315fa328c020838517320f5c26e86bd082105860c089f302fe29ec19f8be502c2146a177c18113e60cfc5f28067047205fc53d859905de057c29182b113de2302177c6c1030227cc19f8be504720bbc655817f14f618141ac887192aa1d3219fc6c1023606044f9817f14f618141ac818d0eb6166440f833f047a09045cc8cab10e219c40af8c990a4601a466f481f831a1d6c0c089f302f62ce41778cab0ce2326423c8069103e155c0658091012630443478c9c903f06044f9818d0eb60bbc65586711932046c40f814e85df16643dd811b030227cc0bf8a7b02f62ce44c580c10c0a05c40be815d08fe057c994891911e2493c41c804105462e6409f88632642324405685210b8623120c6c11b030227cc3378679195632640348597031a207c07a418d83024c8c4f9411b818205ec59c811b030227cc0bf8a7b05e60bbc17b8be5186a32bc020818d17321b04437418d97ca30d40c089f302fe29ec4c5898903620d641ae8041008600ec5cc8c910fb6065441981dd031a104436b8dbc93cf17dc1a5878d90be1e7a3c5c47900d221b444c84128e1b03043c692f10d8205ec0be817f12b21c34056931b02f605f454f831f0b6e06044dc8a170c0a0d645778b3f0b161e2c48b891f124a493c3d186f50e962464575865313c70104559478da5e21b04060860506b206040bd817d02fe048c09489b3129e284438680ad0ec216d418989b7155e0bac3c68917123e249492787a30dea1d2c48c8aab0ca6270e0208a96936f05fc0be931a932705ec0be8b05023a2d5a4c8c0c10c0a0d643a58a250302194c32889910082011c4fe499182f605f455d811d162d258e42f860506b21d2c0c089f302fe29ec4aac65300822e6242fc6b323711c362fb834b0f3e1c3497c415f8182057c656475b818205ec0be8dba871b45740d542d783fa078a0afc17b02fa2d6209fc0c102f605f46338b27023e2b4a060c17b02fa04fc0608adf1a1503060bd817d027e057c1ac83530c1217fc1ae834b00ba0b5c42f80c1086a0dbc31589550d7a1ae46ba8d850eb6258c1c6802b23e50e3630285f702f605f40bf84b1071a126c458888f01d2216467549638c1217fc21a8389113e48d23adc17b02fe137c29dc035020903060bd817d027e217c6c082d702be4bc41ac835306ba0d2c0bf899112c6185435e86b91b0a364c0608c5919ce14ec6cf83b7093622a48948d89078629b229dc00d007235f42738bca81830d64302815f25e205ec0be813f10be36044c889630d721d241a5835306ba1af46c28d8f0e9e33fc0c081710bfe05fc6bc84dd08121d6c64a8cc914022bec5a58a8b19960ba42db853b0a4603024c8cd8f0c0a17fc1b783751af21374204875b1321258e0bd817d027e335242fc3fd10be057a4aac7810f0619044a4c67316912186322861e90bf46cc0f4885f03cd0b5e0af82d7236607a40f383fd10bf19e43fbc6970efd1d6e1ac835306ba0d2c25884b71a1a36122a4c6210a911d4633d872f8eda1a622a4c6a925aa4cdc3b6867a85af05ec0be813f1b020b5c0bd817d027e36242048d791ade079c0f5802b080218ac1b581b107260edc1e18d7d0a9235a457c882f105a44a469a88d08a9307f48e9819c85af057c16b85438f524bda29fc63518310b5e1ac860502be4bc43a4817b02fa04fc6c982d71b0235bc3a78cff02e20d2c0bf8d7505360a342a4872f0a7e28544aa8adb153a148c2db8d890d524b5456c876d0c06162c56e453f86961d3c1ac817b06a60d74033858d0a7e16dc2d9854312c62cb458c8b2b1b0a1a4433b80f68a7f35d41ac86050e92364c29f8d8e8e5f06040bd817d0e5d15261ac860502be4bc43a4817b02fa04fc6c98d8f0e9e))))) (q (q (q (ReplayFast.packedGroup 6 0x18141ac815d06721e8c37a874b0ca6046c3528b3a82bb1b0406180c1010e048c08f817b167a26dc57782f70b1a1e4c491817d0c524bc44b389e7015a1ee40a781711072057418c813e82bb05ec4b3817f144206044e2860506b2010c59886570e961c4c385414f810e0304061811f02f6048c0bf8a2103022714092c0411625046e23f847d1676194459840c3810e0304061811b142e06040be89e31371046e04380c1030205ec0be817f025226cc4e18a108187030404380c30c0a1c34431811b030205f450b89b900862b8208dc087018206040bd817d02fe04a44d98a1100862a82061c17b02fa2bb40948aac810f021c08d80c102fa2ba40c089bf0482264c0be8181137e08f455d8235159608e4561817f14360d641ae8043018e030c57b865503ba076c107822f1a0d046e0bd817d010e2aa40bf8a1b030226fc574811b042e02440498acb15fe1a5c0a7833d05ca2b3c0b0815f0a46043c0be8087042e05ec5548181137e0244565809315fe1a5c57480c1015a04940ad83111636202a0a7c12502fa021c0bd8aa9030226fc10b8091159603040ad811b15d20c440bf8a1b12be0d640b8835d0082010c55d8af7029e057c3de82b1108224940ae87a5015a1db4349841122ce0772092c17d0302021c4df817b1552030408d8ae9024a05fc50d895d12be06c41a985ff04dd085e08d817d010e2ba4060817b155204940bf8a1b030226fc4ae895f03620d4c2ff821704df1d3c2d5862913ce02b43af803b0fb1085e0be808715d203040bd8aa9024a05fc50d8181137e25740d8804100762aec3ed8833042e0b9c1728ac3031e2b3c469819501ae34fa10bc17f02fa021c50d811b030226fc0208abb00862bdc0a7815f05621ef4574817b15520c444af860506b205c4304835d06862104414892502ba085c3b6841107aa076c0ee864722cd085e0be808715d205ec5548311018202b40b1c5c302c505760be808715d205ec554831112be03041a985ff0b5618a44f380ad0b861e920a7c17f02fa181498d8862823705f40438ae9018205ec55481250eb605742ca859115fa2c0408d814f0efe05fc0be8a1b030226fc4ae81b1008600ec57b8cef031b0e1470e414f82fa05ec0438aa9030226fc0a78aff031a024434b8aca831b021c0be875b02ba05ec2ec8ae905d61eec554831102fe286c4af8171262a2b5c990815f056231a20a7c17d010e1d6c0ae8591160205ec060859515fa176457482eb0f76053c554831102fe286c0c089bf12be05c4049931515ae4c840af82b10fba155c45180cb0086017457b889f11ae0f641cc844682371d6c0bd817d010e2aa40c089bf15d2257c06085f706961d3c3aa8787023602b457f879f012618f497c8d191abd05760be808715d21d6c17587bb029e05ec554831102fe286c0c089bf12be03040b8815d0eaa02b408d8aff0126170498a8c6b15ae4c840af411b8e9e17dc1a5817b02fa03043ad808715d21d54056879f0c7a257c302835902364be4167874d0e0e4b520aec17d010e2ba417587bb029e05ec554831102fe286c4af80c10c0a0d640b88791122e2484491892510720a8c15882a915ae057c5679321015a170c3d188cb0dea147445c8748829f05f40438ae902f62aa4188817f143606044df895f018218140b885e90bc211e423f847515fa264c57f86710cda1d6c562811b0f22248c41c82ad05460ac455d8ad702be194c343870a823703040bd817d0eaa1a2c05640878182046c08e817b0302272c512814f010e0574169818d262e1d6c4038043168e247c927830f16460c345978041162e4b3432a891913250636060811b144a04740a7808702ba4c940af852302f605f418980ad061e2c8c0c089cb05d205c4346899308fe063454c8679169a01a42cb821711de052c44e88cb0196104c2208697169d085e0c0817b1232272a0c6c47f00ce07bc42188e70d49021e0c0817b0182046c08e89cb02fa1efc3dd899316b619b43378b4d010e01a467e414f830205ec060811b023a272c11a82411646264c346818102f6030408d811d139609044c9817d04722a643388b4d0cde4c5c3ad82e90c0e201c4908731029d05760bd80c1023604744b682e9144a05c40be83530bfe05742ed85df0a2e1474291852116aa2d440af8b4726164c9c0568839263a1d3c98986db0b5505760bd80c1023604744b68a2502fa057415182b105522cbc0af8b25264202b40b0875b262e4c4c4038921122e24940c685bb16aa1c544c8878f132506360c0817b0182046c08e89cb02e2232c23f87a313261bd44c841618c0a0d4c2ff88090dba4bdc2d5415d830205ec060811b023a272c174817102fa1f7441c91fb249e248c8d6815d02c2063442593170b2e2bf433691ab13250636060811b023a05ec0c089cb05d217643528993031a1d6c3c886070d161a344138b4e831b06040bd80c1023604744e5817d0cde146c54c416182e2046c17491fb02ba1f749278557030205ec060811d139605f4065806700d22a6457e8671265a264a0aec18102f6030408d811d13960ba40be847908fe2bf44c986711532019c8fe411b81820d640c0817b02e205f41a5817f13162ce453d89f3023609bc177815f0f7a148c0ae862925e2279c056831f0b8628646558161193a1a3c3438c1125f208d404887dd262a213409f82170346) (ReplayFast.packedGroup 6 0x16cc5528691129e03243b6861f0cea079a064c3530bfe0322090c17b02fa048c094894f06a617fc3a79319019316ac31489e6818705ec0be80c1023602b406180870076048c0bf81291422148c0c089b30f7a05c40908337061e2a6c09380c9155e1e4449088cb08fe1a3455540c981861ef406080870076048c094817b02fe05f4508852302420cdc08d80ad061e2a6c09380c910920cec0c089b302e2053c551815d027e2a620aec06b03dd053e33c81e6824f05ec0be894f06a617fc2c585890b0e2abc5518aa70d26252436a85aa824305ec0be80c10186021c01d812302fe04a45088523030226cc3de812111e2049c54c82e7047203242f0858b0b122abc551866d0d4a2aaa064c92302f605c40be85ed0f220324557412782fa06040bd89b302e2049c2f6847908fe2a8c3388aaa824f05ec0be814e8243030c06080870076048c0bd817f02fa04a450882b1030226cc3de8171024e2a64090814f8b161624557867915450486060817d02f6021c01d812902e2030c3de8123030226cc0bf8a110562049c54c852302422abc09fc66f0c062aaa093c2e7047220e2090c0c30182021c01d812302f605fc0be812914220ac4291818113661ef40b882eb0f2220e449082410472232c5558a9908f219c4551411b81860304043803b024605ec0bf817d025228441588523030226cc3de81710ec216d4189811b155e162c17587911242248c465883908f211fc11c8aa3155619c454c411b80760c4c04385b50ec2030c060812302f605fc0be812914220ac40c089b30f7a05c408d8589154619b433c8aab153209041738d7a82370304043803b024604a406483130b6a1d84061817b02fe05f450885230f7a05c44d040c982fa06040bd89b308f211fc551866d155500ee04380c1030205ec50b80c9023e2714021808702f605f4060811b0c524bc4064811f12ce279c05685b512ca06044e2858d0d82030c50b85230f7a06c40b88b31007611e43c588cb0aaa15441ed83e11212396459a87350d6e0e7430f83a71c6d00ee04380c10192047c0bd817d023618a4978896713ce02b42da81210b1a1b04061803b142d049626091e5101900ee0bd8b33166225940c089c50a461ef40d886050c12010401d8b1319de053c09283d712060e148f284c1166d032608d92f10182021c50b81b1030205ec0be89b912ae2a7c093804300762b8406485890b0e15045718cef031a2b9a064c087018205ec0be8a9f030226e450b811b0c524bc44ac89e7015a0c7c2db86c101860ac429187bd02e2032409289091216232c41c847908fe2b8c57586710cda2b12092c2b10a461ce2064c17d030226e40608087142e010c5708041156605ec54f811b0c524bc44ac89e7015a0c7c2db80c30a461ef40b88241047208d40648aeb157e2b1c43588cb0caa19bc11f892115de179409f411b830205f404380c10236047c4dc8127142e0d4c2ff81250b1616242c3853d15de2b9c2d58041156605f4571895912ae06044dc81b1008600ec0ae8ae119de10441c286bd1c1105760c0817d137218143048043238e2b82092c18102fa021c060811b023e26e40928aeb0b6e030c50b85230f7a057209fc17d010e030408f8957030226e409380c3142e0ac40d8835906ba00ec0ed92cd0fb6068c09f885704b60a3a092c18102fa021c060811b023e26e42db80c3142e0ac429187bd02f605c410b822f1566049446288cb113624840ca8abf047209bc571866d02be2bbc5628753109602b418d868d158d065610b818102fa26e450b835906ba19bc57785e5159a065402181dd0caa2b82137c18102fa26e4302860900d61054021837715c219541eb415f842e05f4338866d158a1e445774125810e030408d811f02fa06044dc80c3142e0ac43de817b08f211d45718ae50ce22afc3458239015a0c7c0af8124845f0304043811f02fa06044dc8041142d085e0be858b0b122bbc3368ae2824b06040be89b902e2178423c8ae30ce219b45628aef1072248c3c8411b8182021c50b818102f62714092817b03022714060817d02362c2411c823515322c7c3388b3308f21a3410b411b810e05ec0be8a9f0b1a06044e280c30182285c15887bd02e2046c056815f042e11e423f847516662cec59a86710cda1a3c54c8aef163e0bcc3c8831d1bf9085e060808702f605f405685b5153e16340618a1702c31ef4155415f86a617fc3a785ab167d053e0bd8181138a05c432a815e8237021c0bd817d153e16340c089c50186030450b85230f7a05c408d814f0d52057e3018b3a829f05ec0c089c50c0a05c4304815d16761a2c583868d166a21ac58f916f012a112c0218399029d05760b88602823705ec0608087142e152c2d98b35023605ec0c089c50c0a18249958043029f0f54598411b82f6177408d86a50d522cea08dc17b0b662cd42a6817d153e16344b38181138a285c1a985ff11ce010c1d58b31100e192457785ab12921a5c2a440c3810e0304302818102f605fc061811f024627145108b3d029e046c43180431661046e04380c10186047c0bd8123167a259c2c6817d0d8218a497889e7136e02b457785b5167e0bdc3c98917124a046c19d87a482371b0406180c1010e048c08f817b167a26dc57782f70b1a1e4c48f924f122e24940be862925e2259c4f380ad167e16d40a78181138a)) (q (ReplayFast.packedGroup 6 0x439a57fc6150c26142c3934afd82fe17fc1a9817d06b2181426e92de8ce719cc3bd499da302267456f4afb803e3a7a0c1c02103052bde3148f308d4b18a43524aef981a2192576c40110c91196314862121cd115623284550c152bae43d8893132a2192574c577265d0f8e000887b115e0f8c1c1496792ce0e0a0c1c18315c12b9e28287cb88c60ed2147c7cb051d2b2e2bb83fc93d72b2c4f54ae580a639e2571c83f03552b861b387d895bb0d9c8ca4adb83ca2676164899c95b3475c8c54ad790f622bc2e1c5c307052b5622d918f252d2b4e458887d15992b3e43d88af159b35841c0418786ce015c0c34acb90f622bc2e183f0958f4064311901a9173016c45c4ac580b610fc4e192ec95870ae43a64abf887e31744794abd85be07a255dc89b11892ace3149056955f3cc43178f26955b0f9c24f49e38c56278a555caab21f2189485e4aab8c4618bc85d4aa98c5a18a4310903295172a2c313863121f12a9e3148aa58c4241e2551c22b23012a7e3168a9e954318a43109104953f18848114a9d8c423f2254dc6210c5243e254cc4b7151d2a5e010801f1d392a363fd883295174094311902294f71f7c8c94a7780ae3a32536c6290c5a40b2512c6290c4242a2510c6290c423bc250dc4371a89286631086291fb1285e3fc8076942b014477e4a1180a6002a502c83f10ae4b8a4cbc62d132d061e0c39195001610044588d6b07f9280602987da813f359404f49fd90ae096a4f9c57123651a2e34588d493d7099c4f5492584ce24924f8c577236527be0e089eda26606424d9c3bb136527ae419885725cd279e1b4918293c718a431090c8939744a46fb49c5a53a0b8a4e1c369260926fe3d4869a93772224458879086ab0a3435340d79266184c1118355062e47c406b49b9906a216497349b785924c024d9ce6d24c926968948d8283bb06d40dc82b503b9265e31586212019264e141926893230a640db4989880226224c5c3bb143916462a8805b0b2126261db839092e308ac0f248a790f6229a4b6d1b307f614e4200895a8f2717f421084370f260ff24b3cd7710ed25960fa81e692c7171c731495fa3660fec2e2859d0af91e2e24d84010f1525760408b5f01110c0e140830301d525660be8181010125560a2812e929f064402787f1106525261fd85c70af9249e18082f903cd249688b8a0710a207ac8908d1103c9248e8b5849a92430eec6df491f91120e8a212c32106c5106e20d842489e3185430984f0922f1dd448b44f189e24b14255491785fe16aa487d1b325ea4862485c7a90ef524260bf817d01d1240e12380d0820313c41e381008f8706443e1883091cf089492e48e3844a086245bc267116d23061648ade8b87170c8c548b98aa20fca45bc191037637b488b48ad88b246cc97f83fa914f170c1c14871844a06d2431c367030623540108808909b060c46a883503822be43bf885c9053139c2c04827806e0f1c27b83b2903f166c2d183fc901b14bc3a2480980b6002a403c2671b351ff627a84c709551f9629c83fc8f8b008c07747bf889e106c1fd47a381de043402747938a721f5a3c8c3a5086e307a3c7c38113da0e8a3c5c8a7226a0fc23c3c1c115f206a43bfc1eb0f8117660c185d88eb715c48f5917d23651d562cd860a8ea720b4427891c8e730b4c0ff9287059d1cde2a8805b22851cd6942825687c70f8c8c547318a161c4e01b83b28e1b099c0c846df874e235236ac3e107ca1642352c6211ed91a362a7866501311a2e3ef89b10ca7025c88d464983ce183e8ef82e28c0f10041f8460395be44748c082030d1e4b6a2f4c2830f421caa2f3c3bb038236fa2f2c3bb134a0e020ffc1ff24911096212860a8bc315f401d45dfa2561b3a2eed2552365176e45892c68bb3026422385c38a7210041fe45c1876e155a2cac4b70b2916ce0fa821d03c9165624d88a9114e44a489a8383233e0e922c8c8ad2315162e02c890e8b07061c3e2458186da249a2abc36719dd15363dc88e28a97061c916451b80aa1ff228bc05925a512660c1915088ff18e469c415d8472057223ec4712611112e0c39304888f00844dd4415877e490a208c18318f10f161b388b6827f18d409f43ab8d6e33ca1d3c36925f90e7620f8498867b005c587433b80a2183a19cd307241d086692091c083e708640f941218dba0482056c52301590cde31b9252863718dc72a4317806248ca0ecc62f0056136c8f941d783b20d5c0eb43118796348a187c1fd24350bbe011899685d7016c90842e98c4e25c2169c6b923610b3e35c92168557089492d42a38c7e0f12147c599100d048e01a812284df18b43f2423b806e08ea129c33325d50406323810084830da4965423f8a66218a117c2c523dd08862949204842f124c12941ef8c5633e20e6c327253d06c63198e5a832b00d40e6418d88020fea0b8c53909be0d6a0afc1b70372071c0e28220829f0dc4323861e827f1aa432d41298b1e104a093c5830bde1602091c645053206e2090c305057e16ac2fc874c8237167c2d540c985fe1dcc2d540c38c26105c1c980c189060fea056c2b10e6d021e31b91c8807705ec0be80c1010e00ec0918129023602b409080c30bb217742d98aa501922abc1758791123e493c0be818102f626cc345932d155503260bd817d0182046c0568087007604a409181210186) (q (ReplayFast.packedGroup 6 0x1c1fb82030cee19c471883670802006c6878d19166a20cc57c91470376283469485c1257d28367188d43141a344a68cce3100360d9c0c0817b016a00348ca84b12469343e7188359030205ec1a9835d0696343c5068d191a7d2cd67188b34a35b0eec2ab512386ee18242ff9122a357097c484519385022422485c6b912151a460fe86770cf21a42694cd291ab6463e7188a0c8d2305ec0be813d00760ddc1a9834b05c61a4435a86bd15f91a468d982590d221dea657c02904fe24224d6c04713591b860c0817b0dc1155e718855695bb38c456e4b43807232ba4e3c3bb1c591b865a186e113ba026c4e346e1830205ec370518782261354075518389a6135c30540099c621994004517d806e49ca8b7c24b03b536b64678dac96a714bc5a9516b8a7212f268ec5331a3945763a5920322b714bc2555155836e09140dc51518a5614c425551438a4a1694305432b865604228a0c3050b5544ee0178108a2671dbc3cf5031890240b621a85a90cf93d6e7ad90e50aaa3ef27adc5510a9e3f122adc86d117a156a778c62d033939b6319819c9cb715440964e5985ba07a2571d14b15c5109615984249cab0db43ed4e498d5a48c271ac79525e21df42e4859b0af508b611692b899cf1fc443d804f19ce0e02713c2992621387607480ef0b4e055a1aac4e706a9382631c861e9b8700640e08dc3032133261148cc89bfb37f47c48f810a9e3dfa6fed1d90aaa154c8104df7806a040a6f6c02d240d2c8e59190771f2615548334b239646154c2a78f9096472c8c7cd4d6b903e35aa6dec59d07ee15fa6ddc63d0d39367e01b88ac9b2f0af40814d938b3a0fea6c4c2e51b11363e2d681569b130a9c4204d858d6e12b2124c32904920d8a6c0c5330e8902a6041848701524732634c62118d135fe31086a91af319fc33d83090b4a16aa6bbc2cf23c20b4c15c86250e9935be30c83fd095a0d6c2d18d6b8a4a243a6b4c59b0a4a17143054d399a7247ca6b0cb530ddd357e02a840907e51d962a786650ec9351615982b90dd534ee92a841d0fd246ca69cc39724aa12b269ad1f30726149493b4d2f88420e4a691c4b70b85347e13f926695af12dc56b4d1188c225b2686c15112b9342e0fe8ada9a0f190c81a4d0587760704353454d8b76153255fc059157d33fe1b487da90130dac404454b86da152a67ec369255d146e00f851a88ff00dc23f4c358c5230d25aac61516a903de1b980f699f30dcc8e847418c721d021e2c02107892c563118b1497bb188c5ee41f9805207e267ac37501ed33ce3209268827f188409f48278c72209a398c6430e61052e11591da8197052c0654cef8c864be2675c1590275339e08692aa99bf4aac24d4cdd86e6004a66cc0231de5335e1b8913a969f06845a7819c99ab089432081b4999711748d94cc9843a0d8a0a7c6b50c52053a663d2f9222532fe3ca877a95db0edc5764cb58c52473a657c4591b0d32b63148ff09267116491340d7804a24ca018c03101ad32ae2478527079d07860f582c903c1328e12f810d01dd32868cf837e9613189c58442238072088a64fc37324c132761088c99886e476a3bfc77f15f13256313861e93d712dc4f54c9186e24722001c5510cca000a2e1c8b110fa170a646c021222e281c42b81eb10f6181c3414c838c42320a4f5c02113d5320e1b9927898f30dc407d42af86e60aba63ac033117d2b560198ad4962b1acc58a4c0f851a303a635c7950d0531a6354865898bb139c6084c4d842e02da61ac79504061a0a60fc10d020d2d5e8949121143a2d5c0d44c1d896e2f22095c12b093d3046010918694f7139c1468a7b1375303e53d888887c70d9c30883e30fb130360fe8e608007000c000809906f644f2602c1c92565256612f825512b1248e273892322b11eee29287268ecf1ee43dd876697f7139c24d4be580b615442a54a1186ce007c5084b5596aa2b7c997859f01912d561018b54961318ec5844bdd8d661cec3744b07a28a244c12d8b070ed121863598860938b08ac980925d138a4cda59fc55100b60d9c04c8b3f2279264e320899297a71e5433d4b9980b2014475f4b9584020b640f3498f88021a0a0d3c1bb034d09d62a888b1112a09d44c74b5f83d62b6e56d81e696b71aa432e4b5985fe19f25abc1bb1c692d5621386828eeb080c56f932f084e1dd43414a0186ce28025a8cadf23020b241088e26969f097c0dd915a8ca7194c8ac4b4d856a0a6a3cdc203084e19fa376c79b0dd92d2e3ca86f08f6b07e43da4b498ee61a0a5a3c1fd199d2cae30888af16552cfe1bd87d8967b22bc8a74b2b91ea154402d8b2a92a307f44a84b3b88123a82219c20308652ce6810866520612cde02d80571eb52cd61b38b949667154467188b895cf190c5734b319f9601647854b2f889a115c592860a959b12dc5664b2da33213ba595c4df189a0ed2593c4b7013117861a585ff06a60b8c2f04b25884615941fe4b238aa241ba58fd133031d1d061e387410cb1280600f8a009633350c9378e72962f01547414b1380b201547394b0f8d661cec37745dda31e116c2ee92c283f707ec667468b8e761c820c2c1850d152c266bf81c9033e4ac40ce49599c9206aa499d26f03f62562111c933044608624cac87b112626541bf4b078f0a097c3784b0583d60782580c62121bd2b1e56386310c4e) (ReplayFast.packedGroup 6 0x2fa20cbc0e7011a065c1cfc17b02fe0034081919d09420a0c00a800706d205f4076825f03bb1f6c5b14197811a039c0bd817d02fe44b404680e702f605f40bf8197006a039c1ac834b053647fc31b86bb06ea0d641a984d11212325414041b58536065e8928106811b039c1ba8353069600ec89f82e30d7a02340cb81b10c6a0d641a9861f198a1c7a0cbc0e70d7a0dd431d91c8811b0d4c01d834b227e039c1718cf10a06137c35e82c90e2e08ec1ba835d138e02348d983fd086e0e7c4429145032e06d40f286950d2e19cc30f41b58b8238648ac8dcc832f1af41ba80350c82089466e861f036a065c0ee408d81ce08ec38b89c70c1218141e6835300760d2c89f82e319e2140c57e86bd095a12c426f83750bee05ec1ae817f0f8211ac41d80351bee0a0c04686e110de07746b18d5b10e902360c0817d0c1217fc0d781df0026023402e8ac1086a452a41dc0e706960d4c01d913f05c61af4678850315fa08ec2fb860908d61c5c4e384ad0962137c1d1887f111244d43ef886f042220ec70c8c5b1b992bf61ac818102f60d2c0bf802f125a352a3e0c0e704761c5c4e386130c120d2c1a9803b227e0b8c35e84ad096233c426f82c90bee05f42ff835d08d60e8c43f8885226a45143e081b110de1a240ef895d249921be4e386090c0a0f343708d491077006c1c047c182f605fc12e8df68e3f189c8c9471781ce1c560be817f099e48da371c43f11e644e41f745e1899e47fa29dc41f100906c6073835902f60d2c0bf800d233a053e08185030535039e1ac817b02fa0d4c073814f0dc614ec38b8dd715fa0dbc01589090bc20a0438a912f1aae394c38f81b1000e04f238fc359029e0d4c57e802b12120a041b786e30e2e178438a817f02fa03ac1c2912306a617fc56585ab252106c61ac8353050206040be835d069606c438f81bb10de020469280bf0f822d0c050883b03512d0e21f841f1c791c7e31b819d0ce2197238ac35906ba1c7c31b81db254114ee0a78715001a178429d4ab580320704490ce310321223e25b89208bc30d641a9890915fa18cc140453b8e2a0034371817b02fa178409d813d059214e429d477b923a00648e645e1802247842f0471fa3a2178238ac14f0e2a00ac57e4715a46a12c4484825f23b114ee91a84b1235644da0a7c0e7073218142fb817b02fe053c29d86290e291c760e081a88e2b004442f453b8a761acc0bd817f0206041438f862904b2448a371c0e7073218142fb817b02fe053a29dc0e7073218142fb817b02fe14ec0a7c14f111d14ee2f0853b002218a48f0453b8c5205ec0bf85e10206041438f8cf902f605fc2f08103020a1c7435a85f70bfe15ec65f43c58c0a17dc1ac817b069605fc286829b020d053e30285f706b205ec1a5817f0a1a14ec14d40e7a3ca053c302817b02fa18240bf80e7006e377c08181050506137c1e284b109b6126c458885915220b2409d91b10bc2327c1eb8b42878b191c1b88caf02f605f4304835d02fe03ac076802b04be445c42b88af093e14e409e85e1239e1ad431186e32582077434b877a81cf479465786050bee05ec0be817f1b52039c07580ed002a00348ce825f0206143414182990f8607046e740e7a3ca32bc6d486c1029e18142fb817b0c1205fc25884db1c0a039c484800d233a040c26f850d079e1c7c38a8c110532271c55a84650cbd039e01084b106da06040be825f01ce476401a802f1b9e35340e083c50322100441980831cae346a8f2c14f06b205ec0be8353069605fc57e836f005603ac48484b104be0a0431991d9006a00dc8f284df020e0a0c14d911710ae22bc8c5853923c204f42f051e58bee06040bd817d0bfe126c458885904b60b2401d813b0a72001c2bd854b097e005c68d51d982f605fc08181050506137c55851d7878622028e9c0170fb5455e8c58e29801622c20a7ce291bbe455c8e98afd0bee0d2c0a7879f0bc2448c22c82aa95fb18142ff84dd02fa05fc075802915f9474e6ef91570c8e18141ac817d06a605fc015890901d6136c3a482810c66394c1e181c90cbd47363ed88568bc317dc2f051c780ae1f6a48fc00b123d470611d85031c6546c62fb817b02fa17fc01d813b0af546560be817f2249455e01c817b02fe142c082514b830205fc5cd8a7f008227d2722c64122cd356e89488f90e061cb472283a3076e0ba46ad4e4591e60e8c1db82e91c89271e4e38e0ea27f05ec0be813c983728740058888905706040bd882b183544f621f8a1ca25b0414892c4a101d5448e2fb817b02fa17fc09e813b05c215e2711c36906d6388a718c7db10652b8e7188ae29caf38c48a54e559c623952414ce3110510f8e71883e2942338c45084a019c62280236fce310dbd2b867188ae0965738c4595468d9c621a3259fce31167d2c9e7188b26958b38c45624d439c624c1269fce312259279e71889e6938738c44e14d339c62465267fce3119fd1cde71887368b2338c42c848099c62202236ace310da91f6671887d88a2f38c428b40999c620262694ce31227d160671885809a3338c489e4d139c6234ca433ce3110cd1f3671887cc8f9338c43e447d19c621f423eace310fa9235671888d49a1f38c48ab48d19c622342506ce31224918467188610930b38c472b47db9c621f6a005ce3100151a4671889848b8307ac0fe91230d22)))) (q (q (ReplayFast.packedGroup 6 0x1c69c49ab800e33224b3c0071a69252e0039182925b001c8a14249800e092248fc0071ad5243e003890e9213001c6b748e3800e35a2212c007084922ce0038d9e915b001c69d47b5800e1ed2437c0071611218600388e29077001c597482b800e495a22ac00708a91d6e003875a8837001c20d4739800e1ce240dc0071159057e003815e840b001c102480f800e4b42105c00704150c3e003830e8fd3001c97447c1800e48e220ac00708291d5600392968433001c10c4729800e469a03ac00700e911fe003847e8abf001c2af471f800e203a38bc0070fd11c5600391c28dc7001c90e460b800e182a1b1c00706c51b866d884b712cd19de0038613076a171c97d84ab09e21d52339c41707f5182620f862b001a47dc39483928c0b001c20f87eb001a22b22ffc6650a9e2d722fbc07d260d081e10382511cd905a60b48e2e897f0d9c1c18459a26a2342202ca8d06790d761b4835c87db0edc8f943cd86de18bc43043c5887e48ba1cfc63923450e2e3198a0e86bb002c4dd416186de05821acc63918310d4e66183908697153c1f942ab86de45ca11ec0c90cf908ee1b384011a6506d63148c6a8363007c56e40b9886e02e20ccd18b143a12c467441818d1e19fa0bfc4b1178d05f61b58051081234ca0bdc01d1a7d0586315861e829307f477840e786d601543ed40af8cea1df2032c375068100fe02c86e28077137c2e04007807e039c6f48065000e46cc1fe8437080200ec4d98de680770d2c1a98007227e00ec171806507fa02bc073837302fa05fc0158cdd01d600d41c591e10789001e01f80af1be2039c6f4836900ca06040be817f0a72001c0a48de7097e00ac68b80eb002e12c48ab4149800e14e401f80af1be2039c6f4836902fa05fc00d83bb001622c443e849f09be0e048ce88b2815f00fc0738de906d201941a9834b0e2a379c00d8161000e15cc2b880af0f9a0b8c141912103d2084488d814882c300fc0738de90e2a379c1dd801b00ca0d4c1a5803b227e46cc171843724be1af426f84ad0962288a0a4c2251b9102be0bd817d02fe041c08184a1015d039e0328459007e039c6f3806507f600dc1b980131bbe0e2491140e7807e08ec6f880652366001c29c803702f605fc00d810509be0232059c369032e06a2032c03f01ce345c0598de907da345c01380651bcd02ce01f8def0166351c02c817b02fe0dc411d80371be20414009912309be00540cc8d7481cf00fc07380b31a8d039e0b08539007e37bc02a85f7030205ec0be860902fe022c0d88d750276448c170823b1bfe37a42358665087e039c1fa8107020a22341418035225244846e481ab017e052450e41b182c217dc2ff81190af615fc01f86bd06ea4b546fa4161807e37bc02a818102f605fc01d913f059235d40da8dc9006a37dc14c892d020a0a0c6fd8d4709be06c411d8df10aa223d445488ab11f220548cb812f0262051c0ad8225105610dc1f7840500d21c0c0b089ae836305ec01f81b51b9206044968d47227e35d46f785f70c1206c46f441b5807e44fc6ba8def0bee18240d18ddf1bd202cc6a381b188d610fc05f818102f605f44de89c9023e280a0ccc5510119065e89087cc811b0db4046414fa2f6343a0a4c047135504f68948984823b00840c840e789be00fc11d8abf1bd10196302860907320192046ce29093d01961e78b20807f0194073823b02f605fc01f80351bee0a64082813d0506137c0468d7d011612542fb8609069644fc6cc857508d61e7c155408d823a38cc02b808d011617dc30482c905aa00ec71b85711c4611ac22582ab12023332046ca9110ae1f6c1b3808c827b06040bd892d1a99047600d808d8e2a381201fc0e7047601941ba83590696373c046803f05361aec08e8851224238b40d581c12372189c6d4411d81ce08ec0328dcf011a06c40a4403f829e0194073823b023a00bc6a68dcf011a06c40bd817d02fe041c892817b02fa05fc01d813d059235f402b8a9110a2215c89081ab007e011c4a587da829f039c11d80651b9e02341ba817b02fa0d4c1a5817f029e041c0cc81970d7a129c01d813d05c5066630283590c120d741ea81db13d1065e30283590c120d7431a8c190c3e0f3c31381d313d1053e03280e704760dd41ac834b05361aec96a8e2c823b039c1ac817b069605fc0a78104811b0194073817b02fe0a0c14691c1020d01961ac871701ce08ec0cb8673006a271c046800706d205ec1a5817f00ca137c083829b23fe12c408e800b10fa0e047074149a356445a08ec01b1c1d019630486050e2e039c11d8197079a06642fb8673005e11ac01a835906ba076c4e3808d000e06040bd817d02fe0e8c2e08885228a06d42818107174227ec65c8af5168a0a0c11e80650292047454841b58ce600d4073839f011a0d640bd817d069605fc0da45c186d2247a0ccc0e706960d4c04685710ae60b8c1ac817b02fe19cc01a81e70b82041c14d881b0cee05fc0bd839f0b82041c0c0817d03311706073839f232a02320ccc08301ce0d64339803506960a6c8ff84b10506065c1cf823b0e2e271c04685710c1218141e6836906a60fec21b8a1d103621fc4429129119e45144c284d11212397412f82810da2095c0cc87590b8234da339c0e7073e02340bd817d02fe44b21cfc0e7073e02322e0c18102fa2b0457989f500ce) (q (ReplayFast.packedGroup 6 0x24ac3dc883905ce011c52f45b586260c6461342e58f72268411b82e518a2310c5348c330b6a162423b817706260b9c42549a18f722e4c5d68b2f146e2f0418c847702ee2682172c2ed046e062c53c8c6518fa29c418985b502ee0b9253cc7b906322a146538c9714f216d42c4847702ee212a542c2551fee40047fe84b7093644ac3654a498f7229246378c3f150a323c5d08177046e062c1364a498f7216ec5248c2918622df4530831905ce08dc0bb8d7a949329245cb8b8d173e2ff45d14a4985da08dc0c58a87149231b45e78a82950f31c45438bcf82ee1532524c5bb092e40bc6da86fd18be0c4c1724a3f947e2f7c5e88c0318022fe45f38bf317fe095424b8379211128fe51f8bd517da2f345f78be117fa2fc251fca3f1492011c5b64a3f8f7216ec5e7847717b211dc3dc83790b1e1e9c51f8bdb02ee47a23d3c5bb0f720c6437e8e170f4d2f3e5fa8bf717ae2f8c5e78bfd892e1bf412a90a497b32f645238bfd06321bf40bb85890f4d470e2d586d305494706293852918d146c602a8d18a35710b4214860aa2b7105c3054b4b8d6a18a45a5422186ea0b3c99a91b904420b4a89fc36d11a132fe0288690951b1ad465f4725927a142c32186bb227e47fc6e49191151a1c92456c02b115913362668d848ce70da430845158c6a1452226c44d0ce519de30a86768e17128448f42218c42185c30a86130442456c38551a98c4a001a8d3c15123e9468e09b80eca33b0f743ec44918d6e18bc00340b58906124405a4ef18d661cec39384f90a12182a486c78522f6451435c87a912161df429c82c9121a462a499c45107f50ec631283b30762280c3128ef08e4b00dc9628df912661c928ccc0391917189464549678916259a8cac6bd000d464e8f991838c2a12aa72dc17502e6396a4e4c6651391114e2318452a2ef199421f89c89acf0edc6b38712a2e700dc8b041a78c6e188c0d34a95896e1a32051c4e7152a0e945e386c701452afe29c8abea2af0dec04c515187a60344246867ea2970f4c33f51498d7a0dd46ed4b09887e01645848396a28718048f14d9380b2221c4498cff002a162a058c5cb228215f409380b11b2545062e58e40813f014405f809f0f991be60ac86f8a27f003489cc64309fe44ce1ad912d89560ed497d85c70b364b143054343846e0bb41a151258b26019c17988e0884b0be421244eb90d6466427551238a661d22122c24506ae0d243e04ef18b9a259a736c6fb0d9d39a639d86b3161e16943754e0986e238223ddc52f0f751a2e31b868a9c5338a424d4e5d8a0e115c1d74aef88122bba729c36b1c5126fe31e89be9c7b46043cd868f2239322e6128c8b0786173470744f38d7612b4255855d09e6182a71cc00d115b133c8d4861507fa47cc1c288ad09510d16159829b068a0a0271bc6650aaa34626e6cdcd0351347e0148d1e9c6707f40a481e703ca068493f8245195d38b631f8def243e0f04711c5070c15386620f92bc9c1f00ac1c991f30902252a181c0ef05660c0a702c5f90226375a6ffd2d9034137ee08983d69bef06ec08e4df587763efa6f8c83302390c0e18180ee81ff03fc0a140e39c7215d417080e3028137be01b83b09bd30b849804de7910e21ec650cca11439377e80b826721c102a600680a89b9f18542b98dcf06b537262808dc88cef19dc1ad4dd79cd203aa6e7c6150ae6247c2564dcd812a0132054c1510151372630a835b006e19da6d8c7c5254d36a62b884ac9b3f0db402980170fa936662e3800d10220e441cb84830c2a11ac255855d0e2d091e12392b69afb0be419082e29aeb046c8a0830b01e10b963dc82e50ec235ea6b7c2c103a535ae12380ce9ad30cc43cf4d63899223ac30a8d0290ab18948eb8855011e00341618c211849356e3cc828e9aaf18fc06d4d4d8a4e182a6a5c2ff06c534ce00f80551a65197630b861b0cba19641228d4985860d8a6a3c2df06c534ee1718323230117d635b85f49a7316fc23888ca9a6f14641bc91e69a6b0f2c4404d2580b234a24d0c5b51341346e01788be9a2f172c0b74cb9869e32e2674c5a3199b122430545f7891a17da664c537058a1d2232bc327226509c60c58270847f195c11f874b0d6618a43784cc3a3921dc408d4cb986a20c14184917703a532be17c832306c51fde2a78d188e5308940f4864119e60c8439445158d521a62080c0390546040430584fb08c6145238ad1f70c564c0c38a853a8aef27c40ea857705c21fda1d4c3a909060f5264fc3fb0e2a0ff264ac369027a360a63fc00d098614d48a8861523e528560298a1498d705ac0b280b118b707a492e82e28ed71dac6874b5b8c6a18845ad4b638c7e23925aec5330906182a5a2c16502052d0e7ff81c1208d2cbe5dd858f17592c861b5898522521b7c1ef8a1c96131004433445388a6182a57ec1c1003202ca57ac4971c1647a2195c32b02dd2bce23783db08910a3e354867a829b0a3c0a64ac18a5e03b2003c02b099e001a546c5c70b36130c22a860b0e2a31fa511c02f02ca0412507c03722911c9631c803711ca4644280847f104e171c4b192fb0ac2182a34bc6570d2e1c92501c48107920e4a4b1c4ab12c60d6a4fdc4cd000d1ffe1ba87fe93d30d3c15d8e1c9393153c69449c7887e2f1a003c00709551f4e0d487d3074926f6007861e935f1efc2b1860a800f) (ReplayFast.packedGroup 6 0x111665a86290f2a19f434481e4882709f41b143d38b3a171c8ee40ad815a148c39943b199c219ca1cec56b0c150d0e01b92fa863b158426584a886330d9c60d41238e6224f42858639006e0a64091869713210c4e4bd8947091a35aa17ac41f0c5614ec2968396858b18ac20f91f7073a09c215cc87b115e2b32140c6bb06b509c64758c590906252a136c609103509ae31680d684d312c48b1425185c2150a124c9ab03d246bc6a34241845607942fb80b683e300cc6c3418b806a21ba0bbc1510101048631c83c30c4a19643a0873f0a5e2152069c3c30761032e3ca847a80db0da43ec404786ea1512022c58f08ee0de4207403d808a00f40078b5301960bfc01e836f001e011433783750022011c069806d01de0b144d6850901e2183c099810b237609248d7406d8f2a00f41b7837500d9034e01e836f001e182c2d68375008e011407840cb8cde079a036c047008a003c11780ee808f1b6c2d284dc808b00f40078617060a0afc09086dd13f21d34294866f008a0674140404584a20d8c020c29705a500f613686130c7a27e440688cf147e09a48db86870cda19bc34286890c7e19041c7819b007a011c4d68041046e08cc51d4041901a27e44d6804114b2293452d8a551476295c28c82a70f7211dc1bc858f0b7e19a470685eb06320c4c0368a4f14a2284c15c91ba808320344fc89ad01963774022818b14860104523404594ce011453140cba01a0eec80c404588ee0de48068e0d0082062c5358a650f7216fc2f5805d00d6034c4d340418b1e11dc28c8a3d1496291415387b9063a16fc369826b109500f646786130c7a27e4337819b147e2034336838f0c7e1a24342868704d226b43c2803d187a2984604897f18822f3461d8c390a3a05dc1568233063a1ee423785bf0b1e21b442588c51196226417388a312521e9402089e1042e0f4c02e808b08262bcc1ee8e13141900f6065803d03e208dc02241f18082276a022c2ed031640340bb82a7008a0104138851d13fe27744fb89f509761ee418e846f0b7e212a01ec21700ba447412081f1046e00f20f8c177054e2fb45f98beb17d214743dc846f0b7e163c06a403d854e0bb40c581f1108e211444e82f5197a32ec65b846f0b1e00f420983df23390bd60bb87b90fba0c7460b8c13182a14742c7846f0b7e232a065c2a714a629045448a8114fe08cc18e82ed03161ee406589a9042e01740f888431b7247ea065c46f04660a9c0bc809500d6032c1a14271854e01044ff89dd13b61ee418e82ed04e10aa63dc8d7a84d318f44d6880d119e28fc3f38a5f13f2186430986870cda19bc34286890c7e0e3c0cd85d10bf217c429485e304d22eac5df8a3516ee2e0c5d98b6b177611dc3dc831d0b7608c4154839b05da20e42a68771125622945c885870f4a111415c874f07b245742bc4269935a20342f18a5f13f209a45bf8b7314622d9c5d88bad055208c417687b9063a0bd435187ce84d311dc2c7826909822f0c5b68b79170a2ed43dc831d0b7e16d2260c58f08ee13041cd8b6917722dd45c082ed04620aa43b844c186f242c2134c58f06f211dc5158a33144e28e45148a370b7e08c417687b9063a0e6c461884b200e22d413484c08bc705dc5198a35146228dc1bc839b1c0517464d6880d14be27e43a587451cd60a7436087990c16292423b876d0d9a05cc0bb85e3143e28b451a8a390ba20de43d38a368edb1ee45df83791c211b3623b85af14be1b342d7876d177e2ddc5c18b6b05da08c452e884a94bf14642908a3494bb163c2c38b910b8a15345974a498b5e1db45d58b7f16e628c45d48b67171e2ec428c817708e208c4176854d0f72212c5d685c50b0d28fe299863f07a9233e1288641119d1f9e3f3866d17351f9e31e89ad145e20345cf851d02ee27e42c786870cde1a1434487e6901b1b6c40649f9857e1b743a349ad8a6e0b143a548cf8586076a3f3cb65173a2e9c5b88b7d145e16fc23787b9063a16d611882a90b691dc63dc831d0b76212a3b6cb6f06320c545bd46d388ee1b362c78d368cd30bb40c58b028bd7163c28c88c511361f9a2dac2ed1095011602289ad13f10116022804115050b9613388d1119e1b32136c26d0b6a1ae417245b584da048417286b3045e16d41a7830b15821d322dac22f024216ac2d285ad01d90b96334861e84db19a413687470da6187a136c6690f0a1cb41a7829d058a0afc16182b90cda19bc30f819b0da636043a285f90a1e14a429785ab01920e3c3a7876d0d7a1dc451f82e50b6a09b461b8b891882311462b8c2f189e3154173830d046e11dc2c483790b62125c705884a84db29241368c7318ee321463d85eb190129265d88bc5177e2e9c5e185eb88ee0de457a426d846e062c1368ca5192632c46548c9b092e0de4805426d84aa368413645b582ee29d45358a3914fa062c12a8d9c85cb292417285b50bd6297437e8dc11ccd29760bb8a2d14de29cc0c584971b6917ae17685bb0f7217ac11b854d1342319c6308c6308ee0de48f449a18f720c4c58d8d888bd71ee42f587a5125224ac41c82311342161e2c385890b1e2ef22c3cbaf0b0e2eaa4d0c7b9119634e423b8ba90d1e2dca2f5c31306322e2a2dac5bb0f7216d43d289290bd626845c38b7f0b1211dc46545eb82ee178c2f58a5d14c6299c1bc87a6934308dc2dd85b50f4a))) (q (ReplayFast.packedGroup 6 0x4af499884610b3a23a405d816d0af927be6e4850111ca33d412c896293c7139c47949e18c9a49f24eec1570616080434049db86da0dac85c4227a0b6153c829421b8c2a498a03ac21b044e01d465781e6938f015c73949af80b6016473749a98ba61e7a2efc4b70bbe268a4a3c87b115e359c36d492b8cca2352494c4b718b91d5630a888710f61d541d14219a35e0d8a0b9c21902e5179e25b85e6905726ac8d74097832220bc4189121228a247404b81a88eff0dac02c87da8eab137c6f086da8d4b016421f87e68c2f06ec98842198c420862196c32d0e4108be8be822f15fd13361db873089730eec60e4465a3f24a6c1da43b9887e0d7a18cc4e713750c3601584cf16110a861d584cd09be2afa10cc2a1043200c4133862b1d9e213c4168a9303d6215c0108367061a3b944f581e51dda373c74791c706310c3610c803104ce18ac767884f105a2a4c0f5885700420d9c3ed805906320792150c2190c563b3c01083670062099c12d82c9054220cc3ed81e9061a3b9402c8319845639f2186c62b1d9e086401889eb06310a8601882191816099c12d830d0c563b3c6958d271526047411b82e7054247f48fd43199dda373c3ad8e8f05aa3bd210cc6170c2a184c31091671d4105ce3108ec2825b12e41dc8380815305cc0ba812c80632aa44f1802100621a9410c846501522a6c02c843f07760c6210cc0370c2e086445f8a208433278c01886a5155200841b38219154e395c4c8421981522a6c4f1840910c211940548a9b00621a9402c8aa913c600841b3843f0a2e2b740058219112a2a84157c49707dd086602c86150a2e378c56e4031843200c455342198432119401980a91536185c0098023144201544d48aa8843324ac4f183bb01522a6c554802106ce222443e916d11a902a655489e300420d9c05487c90f9a08644169121128d086610c89af006a2a9a10cc9e315520084157887d1112086449484648433278c55480210c2e22fc51080bf06ce02a43e68d650f9220b43098755043210dc553877f0141086601886a50152185c01c882b043210dc10888bf014202fc51049af955202a44d4c9e300420d9c3e487cd134f20b48908786932320cc41f878681530abc43e888913c62aa430980a91432015c4c840a993c62aa4157887d1112184c0548a2100a226463528ad508ca0eec432919f131502a6157887d1552278c0108617117e02a4200837f077600dc23240a98c2e02a41fd497b9c622be2494c3bb19410abe55488350fbe24a44c886a5055e25ec0118a20932328944c88aa913c600841b3844b001628640288a21084e0bba4c8caa913c600841b3800b00a2080c510497f804634324bdcaa913c600841b3897b001524ae3ef883512562aa24bdc7df106a2aa402889478d4a24ae01889298f0e2a9a412c63f07590c8e1918d4a817700bc05d45218a42043a03ec07d1049245e15e807489d716e41cd851309d507366dd81cc8de318a437886830962181a121c621048502a605488be91cf4bd41fe84230c15233e1468a049197207c29688c388be182a329c28d0ca508e622e860a80bf017c11c899e916b3bfc02d8f2a915b099c1468a07000a160a1c6c28d0719229642891169147007473a489d86da2caa1c6c38d181522661468846829f153c0a7486f8aba182a435c63f06e232d242ac6eb0de214bc7354847803227ba1e9c5c70cd20f4c2ce83f711b9211639d86230c6e0c6c421c65f091e0f3a410c02b1a01206e00c8190901b167c6ba47f7896e271a3c6c3730f191f9e1b48c1a8f9f38d404047b986de35da3dac4d51ac11e9e31b8ef08f4b016c71b479980aa2bba3cbc01b2359027e00b809e8f0319943fb41698be605a23bec36b17c91dc63328ce48e7316cc39c45ad8b5a246a3b6c36923a51d3602d8e5a8e9718846ad472991ce1ca23a2c56d135d17461b9885e863f00a42e84163863e058a3a0c63523811cfe2b988ac82ef008c0bb468b8d661a2a39bc6231cd11cce01b8e5c8e2318b4719470f8d7a36a2374c30f19b91b7e3128a028dbb18ac8b84207805a081a36dc02107011b5631f8cb28d9b18d463446a3804e34ba34bc5c71b791a1631187408cdb188c58741f188ce07c2334c52d19d118262cf8916845b190411645eb86d61b522f1c3690dbd175e1b587368b230dac2c845d183e61ed22e7c73b0d66188c3748305161d16fe39385cf0e4516d618780128b5b00b431987eb0dca1a0a2c3d225035115861b68e2881a718e4069454d8c7e1c4a2a2c5cd0b9e1a820a7c14f093d14de2e685cf0d310d2623089f085630d240e940ad856202b2291c113020913762af8cf089832cb44354043973a274c0218a32864b172c192813902dd122e0fb836288fb15b48d940819696020435a86290f2a1ba415f8445860207dc1b182df0efa07a41988074866720e423e40818d6a18a43ca86e9036a19f4245844506e6003c1b8836f06ea130426e85230bae0ccc3c08797086a182c2bd8537144604d404086ad22a10cce26e81b5088a0dcc1ba8523066618a43ca867d0d6a1ba45a582bf05f21ab41b145238f2a1ad43be8a8d0b3a172c09c857a89bb1ad431487950dd206d433e848b088a0dc41ba84c100222d2c3ca86b50216041429b84dd0efa1ab421244dd8e221aa473544c18a5211ec546870f104111ee2ce85c50c15) (q (ReplayFast.packedGroup 6 0xc2c6c7406980d222cc1b4836d0181115e347868080d322cc034432b865604121fcc6bb09e6159c256423987f202ae227823880fb12148fb406980fa0fec1fe855d04e2183403e83fd06ce0da4055860900d219ec31090b080d301f41fd928b00fa02ac36c836706d20ff42ae84f10402080c0ef8ec902ae25d44a98069042e24d2055c07d0db20d9c1b48fad08ae42dc1fe855d07f607a40f38adf0156080476481570bb9183602285f48bbb28ac49c4271805609c2044c02701110e4616a825a84e309c426787170721150631586dd2606150433f45cb89061b8a228c4511185168e33f867b0a830c2408d43878a0209c601584cf23060e5a0b1c38704e10316062816289e3051c278821106d60d9c1b490ad0c7e0db485c83650a8215ae6e4861e8a830d9c1b5836d21720da4856908703ca07ac43090510c1a1aec35b90bf217a22b40fe900889f7372467a43ad8be60eb2278c147008a0db41b388b306d201f485786d908ae4af410883fd07ee07a492e832505c60c840898106828f0b140a344eb804e1c5222bc07d23d511362ae8d6287ef0fec1fe844f10dd051e03e83f711b6051c1b5836906da133c86a43f786d6051c1b490d6870f130c1e0838f072200342784271889a177443784570e15051e04a863f028e09c427d87ca84e318fc0a3807d008a0ed46e48270828f01f400684cf0fd502561fb88b306d60db4879407d80fa0dac1b68369028e43541c3809507ef011431c83c30e250e7631980d6870f0dac03e836d21e6051e1c38147012a01142758385812212241c283c1073a12a21c3c045012a0e1c49943cb806a0aaa1c3c04506d601f41b48095028e15ac240871f0796435a0a3c09500fa0d940a3804507ee15041c38933036646542ce857f0be2172428a83d48a830114275c095090300ac267919287ef011404a807d06ca17ec2f98933099e48220d9c933099e16742e39208828f02542808037028e23941d78619070a12aa0a3c5010a9a0e141e984a8812b0d9c03e836b012a12041b690b9008a024421a8369215a00dc1b288be812b051c04a836b06ce01f40228369215a0db485c803711ca04141d786391bf5051e022807d06ce0dac1b690b906d242b401b88e514260ebc30c85cb0cd212aa04ac36b06ce01f40228369215a12244124093805e2072048c59d0b4612a203ec14707ee01144a289f307fe107c1b38369036613ac0f4925d03ca0b8c03e929d064202444bb897912fa25844b989350dfa024c7a6893d1e89024602283f7083e051c0d984eb06ce25141ff89f303d24974171832103ca01f41b48095128225a4048915f1e89025620f8147036613ac1b381e500fa0da404a88b31e89025604d8095126113ae0d9814707ee07a4246c325236506ce0a383f70176051c1fb894513e60ffc0b58c5a828f08ac20f83f7008a25144f9836706d222cc85b83ff1f5a0844189814709120f3c8d98535210a450416a848d24d6454c49b81050366413a246c3f7083e0d9c45983691e8a02fc88e8ec8828f0fdc4a281470ace46ca0a3c3f7128a0ffc720814706271234481414787ee447402283f7083e0d9c45983691e8a250c4a289f3216e0ffc7d68e071c0608441b68ec9017e24ec4a0847109d615040a38313125e4c34183926c928b0d9c1b6841f06d222cc8574943928a2664049896a9267133c25443f788ba22cc1fb804506ce0db41b4841f215e24cc4fa493f8796383a499c4c70951243e0068c248f1b4a743c646058c32001a2eec44d10de0fe2264d29d0f3d10be264842e8b9b0afc6104417a586177420b45c592aa03c228cc3c303b113f60118cd6894318e4662447b883a456a1dfc83b07f50e4e211841908f6243a022c04511660e4c02283670a02276a1c9c045144e0e4c21684291c450e4e31588eb008a18ac0158393077e0f0c250836b06da252c27d90f28943181422688e3260511b62e285cd07f101161b5836906da011486a80c186ce0b14857404586d60d9c1b484fd0182380c7038a290bf611b497984191f5a24cc7a283fb07fa47ac2418485090e129c25090b71aba3b244ee8a2d12724b2405f893f1262250c49d892f0b2e056c28c8abb008924e64c3893900d2255a516c36706d228ae16a9084945313f4513886f1452108c4874a2989fa289c43783fc8d0f19ec343861e8183289c20f80c110de0fe42e6870b9ac6182a060c41f0c561c2c060838e89fb0d9c1b4836b215a18ac51384fd099e46ac4754a278a4e1494513802b11bd289e27b836706da0da427a90ae943f38ac4744733a58616740704417806e116c3998417143e0eba512c02d0e2128862c08c071929287e27b860a923707f448d4a198c5646522afc6bd0c16157c27e835a942746442808619243d071e31c92fb038e0eca503c573121125ee00c897a94070144046486d90da41524ffce491ae51c6638c929893f3008457d49f78c4e035a1d6c5f10b8a0f5c1d6486f8ace21ba4fac4230832182a22cc36708b20dfa45ec01700323a62436c1c120191b160e0811c8b1b006c1bf45599d4612dc74c427b9bde487c2838ccc838f0f1c30541c5838a071c1b1417584f60d8a08fc1750b1a21b445e811f0b6e1562298c531021116662cc8c4718921b0c62545998d8a166466846c58d8e1b2466d45998d8a334a125c24b1a9105362cc814c82db) (ReplayFast.packedGroup 6 0x3e84146865e81a700dc06942959efe00647c881c11f9a03cc0158fa11bca20fc41e87f1228a366c12f82671f96136c0ec83b70f4506be01b8c8a81e73ebc7c881af1f420a5418b8fcb1f9203f425b801b0c4e18dc1c58fbb07762f243e384df10ea21f443c87ef2242216446c83ab137a03cc1418d8a8757187401485b481e718dc079872700221cb408486cf021a097c3db81bb009d0e2e1b89172862f0a547d081af1f5e3e447e486310d6603f400d86370e760c5c1c58fbb07762f2426f872705060e0443a887d2242216488b8a91137a25621c5c6310d66382218bc4b10ced0a5607e8fa1035e3ebc7c88f7f03820a547e584b704ce223c6df84cd1f750a567d78f7f1f223e840d78fc90382006c14a87c304be19b42588c791f7606ac4ef82e88623001448242958e7618dc35980fd05061c9c26f850b1f760eec3588c1104be12c433641af9f5e3e447e681af1efe3e841468d0a8397139c25c41af803607047d08195851a2d7c58f418b8802090a080c3bb125103f67e380fd0d76062c1ba8fc901e7189c07940fd9f8e04040c5802d01fa0eac7e4831123524bbc49984810c320f4c38f85c9032a195434c41958c6637b41c582730e9219c432d4101820200d47e384cb031504067e48faf0b9a3e847e68f9102023eec1dd801b03163f1c0ca84b1098e0e0443a91211bca06ec31a81ae832b062c0148faf0b9a3f1c3138f9102023eec1dd801b1f423f3407e8375095612a468a880d0c3206540d781bb1bca20fc43d8ce706fe234c4c741af8c4e1edc13987490d4d06562fc85f12411062e7e48fc7031618dc385418b831600d40ca82ab1f5d06567e480fd1efe04047dd8fa1031617347e5863b0776099c3348283052a065401083170376072c0d7819106c620c48a28257059208040f1431781fa3f1c7bf81011f763e840c585cd1f9618ec1dd82670cd20a0c34084b109561854254829506ee0c5c66481130d4f210c32d4317806a041418b8d168d03099c0808fbb07763f1c17481f310fa21e442c88d90ffe095c36887591f9d19a601a8021036e04240dd810d129d062e7e68f7f03163e4230bc37525a917367e380fd0be9062e0c58fa101fa3f1c2fa87251f950ba61dd86da83170a347d040fd9f8e140c7e480fd05d23ebc016818b0b990ba630b837701fa173426f81011f76006c1dd878f096200a43738fc90c4e0ba230bc0fd1f8e1adc31886171f5e00b44fd461786ee03f431881011f763f3437f85cd09be2c3444288fd0e061cb47e482e98c76072432d8cab05d103f67e4871901f9128e002858281fb3dfc30b8fc701fa19a43408faf2352128c181c02b06051a063348fcb1f42099c7e681010d4e3eea30bcfc70e42173431d86170e563ebc0808fbb0cd23f2c7d082670032137c3408fc68e5704047dd86691f963e8413386a78b9a18ec37f84df1f8e1a9c586813d0d7a22147e7914511fa095c3af87048dff1bfc14185cd006a30147e446ff9f923dfc37f8faf0b9a00640808fbb0c761cac7e582831f42099c26f8fc7006a06dc0dd8681832220bc894868107451cae37f8faf09223f1a37fc6ff1f911c662818fc68dff3dfc7d085cd09be04047dd863b0cd23f2c1338283161a21fc01a882d1bee06da334c5cd0c7619a209ec00502791a9e37f8fc68b9b3f247c88fc70d4e3ebc7d087190b9a18648d447199f8e1b7635d83a08d030edc41045cd8d023f2c36e87251efe246c0808fbb0d021b7431284df04be173438c88a48e4b099c42346dd9f8e1c947d046a79f221b747e38fa10e4a137c0808fbb07761a9c0dd802902911c9614687218a063f3238cd12922420e8c6a981aa8dbb18d436e46fd84ce226236ec6dd0dfa3f32385c6bb0dff0dd454e861e8dfb3f1c35d88011f8d1b767c886810db91b9e66485cd01dd1b767e58f7f1f420a3401089248d632c3437386c48d0318d4334467784fe19b209ec13d161901e631180788cd3188c7e380798d6e01e2080c1011f91197e0fe8b4e81bf1adc01b912d01bd18362808037226504067d08fc702023dfc01b84cb86ea4582080cfc70a020402147c3c3104104067e381010e4a3f32080cfc70c1a099c44c8f910cbe040401c86770122132c1b4859f051d197e1e184808c1b3f1c2fa8fca884b12c417cc53906d10aee31b87ff0c4233e435c87950e760cdc3e78b150cbe1ac421282f905761c8c3d583628bbb1b3428a872d0dfd14be31e87a9059e14bc23144f1800a2ab430844ad95e202321b5c48d03cd0da628084a886cf19942a791b086cb001442e4281844e41420f9c00522e9051e2588590812b1aec256891f050101a62e98718808b39942cd91c5021500161b58367028e01a4002905106d60d9c0348369028e218485640058bba0d9c1b5814700d2421c5af8367028e0dac0349087008a0d9c0a3836b00d207cc8048369215a0d948288039012a00142fa90bd1326282a0f9c36b06ce051c034836520a207cc1b490ad012a13c46e4822301ae3d1c0668ecb017e089449a436586d60d9c0348369028e42b401b860d20120d948b0460d89e2177467b911a8bbb0dac1b38069028e177485f828d210d177604a836b06ce01a41b481470e4a42b22d6c20f048513ce0fe85ac88c71c84561872a86db118c913409586d601a41b6836921aa0d9c04a89da861720b43ef87868183)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x221c58682e9131613a437d84bb08721e2417245df83d62d6c576824284af23948b286450baa390432f41e1808a095c7e88f8301e607843328fdc83c300144c288d5224220d442c8fa5051a446c108918103c23a3c1338409236245ac7ec4445842246047474257800a0114079844504ae177c7eb46ff800a26148948f070dcf10fc4c546cf800a177e49587df106a1e1a12bc44501e60dd412b86650bbe4b5212bc6810889078612b81e115251a06002884c8cbf459412993368c8b239463591648bbf1adc266cfab0dfa3f82222c0f31f120014332898511f224ac3ef8f7906530a34222406986ea4b5403486b706522d342664499800a1262222d11b035608440dd9337027e1e84396870082fb140406f404582fa3ecc0be8fdb02fa3e54022817d01e63e0c22286448b0710248d88df3088d111635a87950c5221546a2844523be0a6a0bec17d00890ac625b8021039105f60be84cd056a0ac414d43e3896e0722190c7ff1f2505f631087ff0d6a1e543e783211a8a0a6a022c0f3008a3edc7ed8f87004205f40e484b1096e02047ef41c987c617ac56e83eb12b505f63ff8fd4808b05f40228f8d1f1e3e547bb87ff1f263e2c27386210d5207247cb82671252177c1db83e18e5a1b320e4c0810f2a12c43c5867a808b07240228f831f663efc27386b11f4901160e48681000a03cc0228fad09ce3e7414682bf1f6a201c13380a310ae160c1f38e1a808b1884079804507c2139c32f86b1851a341232fc4e71f4e24a43fb83b71e024c043668b5b04560b7c16187c087c33f047cf84b70cbd011624a80f30d6a331404087cf09620b2402284e7057e2f241db83e107e221d489488f91b9617721f0c401081230d47424045800a12c4008849501e63e7c14689b11522215c022887b13060f841f846819ef63df47bc82bf03963e1215fc4950d6a02043e784b10592248a0e4c1c91f6607240798f83057e191601080051fb23e941468267133a077402a8e8e8ad71d5441942bf996a0dd47e841c983921ffc7d841c983921ffc7de8fa3057e15ac37e8fd28ad70204258828d01e615ac4c083f110ea44843548de5019606ec101889f16b515ae2008409186a3a3215fc7ff2392331414680211fa6099c4f681bb0c4203cc3548b5b027e132c1db912315be4c0415f8e8d1e0e102421f8c2b159230b40f590308663099c146858283931ffc7c0417d82fa07241988fda879b00dc34043319f2a3ecc7c18371196a3f6419884b7128e215a198cfa5100e3f620e4c1c909f63f520e4c1c91f621af44f741c986e20cc40e48f9286630dc465a8331079a00842b5828d124915ae27d8fa2879b0dc40e48fd286630dc47c081c98d7a15aa0bec0f303920cc41e68f871f6e3f7c25b802106e24724265930115be3c340be8e92879b07241e68fb51ef63e3437e8f9c879b0724198837101e6472432283cc8c8f06ec5ad464580420dc48e480f30c8a3e5c26584b726022b7c77f817d1d05191601083712392188432284b70c8e197e1468267100e323442787851b59191e25b802101e6132c9808adf1e0205f47424645800a03cc7d3828d09964c0456f8f0b16623a442048ae30aae17360dd85cc89971aa431084ca879b3e1425b86a90c420f34265c7770ee645e499b43cda6022b7c77e8e8100b206c620481b08797080c5a48ade86630cc423f8fd48663072423f8f931f020a667e986fd1f4507261b88cc4837307040dbc28d062103f60e0831081e703f44a880f281fb03f41e580f280d34cdc03491da8203136c04040fd9efe3ebc08081b71f9603f425b81c91f7603cc322802105d21b3c43e41b7820203cc14c81011efe3ebc7e486b303923eec079864501fa1cec07d87272232004426f81b7037245541dd8331182212c440741c981e619141b886b125f23f2a080c0fd1f5e3dfc7e681c91f9604047e580f30072191c07e84cb03761b9a0e4cfcd079a0a0c7d7865f03923eea31dc4b1010117361db8b5a839303f427381c90b9a22148bd88fd093e1c1429c87a10eba2a347e7410182023eea1e6cfaf079a3dfa2dac103250604221e6c3cd0376008407e85b51f76139c1dd85cd182221fc2e084b10fda20b489a804d009e04741bf8061021a097c3e28e8a8b6b03cc01c8cf2879b3f24079863b262107260e4836f079a00b42da467784fe333c26d87e083933ebc1e686771f9203cc32281c91c4d0f360028f7f0dfe0f347e580f30032191446a86cf906a389c0dd870d1f410f3607986ff079a1b3a37fcfc901fa3f3436786250dfe3eec273802b14411c2e2738a208e07009c2188bca8dff466407946cf9efe3ebc36786768da31ecc39146cf81fa1b3c0dd86d11f961bfc7dd888f04ce3e8237fc0f30c8a03f401c86e78d023e82368cfc90d4e3eec36781bb0776001446a81f3106a12c408e825f0cd91b3e07986451c4d1ac607e80f30c8a008401c82b91066215c45b8fa08d4f0dc467744cb81e619042654681896e00841338acf1be119de7e680fd0cd2197c7dd46698ce6221c2e6465f90c203ca2e6c4e7161913365ad8d1d027d132e01c88708973246c0a483d383fa27fa14ac7b1266d03ce0798a251efe0a547d043ab87861cc214acfc901e600647c881c1052a0c5c7e582670322370c4188211228a45fc12d431786de03ea14acfcd1f2203cc14a8633005a) (ReplayFast.packedGroup 6 0x47624a80f31f1237f408e8f7d0eaa3bf43f9c05922ed1d56980822b24ba4cdc3d982e2823b3e243328c910d66047238fd17b0f450eb602283ad1f661f847d846ffa26a1e221d6c121008a03cc37f8fd10242011407983750d76187c1d68f831fba19947df86111bea1d5237fc71f0fc23f5c7de8665138a1bfa3f0c37523491c7e310837119de382435d8fa31f023f5c7e9866504ce1e2441686c4875b13fc35d933312c612ac1d68e628e37002c43e4121808a04843908fb2802326f400841218fc2048438d802101e61c7c1f18fd88e3f020425880210e3d0ac61588fd8845f142c398822f059e0a4c4f047e18e4201123edc2770cd90016002892a8fb300144bd47d5800a248204fc005013d1f4e0028d328ed700143b541dd800a07720bdc00502f51dee002877a8fa3001457147cd800a395a0c2c00503091f2e0028d428f93001469f444b800a112a208c00508211f0600287cc8f6f00143e447ab800a1f423d1c0050fa91e3e00288d48f1700146874789800a23423bbc0051419184600286108ee700144c24749800a1f6a005c00500151cd6002918e8e5b00144d8472b800a45a2392c53912151c8635c86210cbb26f48e48011a496004435c86211c121ea43548515266e08ac11491432426197238dcf7b00361c6c38fc1c901e51c6e25884b701023e122b5c72d0d950486090856b1fa11bee00287d88c9b08444df456b808a088635c85030441048602281210ffe3e047e98fa304ce1ea499b82111b8513a628587310c9a0b3a266c50305a50d561dd856b0d89048602281211f623e0439d80810f2a0aec2588b15076e097c6df81bb027d0486022862300d30dd493c404582423e540908f99008a03cc0348f9306aa3e6c332828b09d23e3a145c00507861994687868d22f612c4145800d23ad0d567cc8f77003218940d78f8f09ce306438184cb1d064c0402a8eff087e1a42034c00502423ddc00c80450c4a03cc0348f9b0cca13347c7867306aa1f6228cc3b11a32137c29c8932899b0a3c02243559b26015445a8197814e3a0a034c06900890486022836f01e6065c0908fe31f0e199401580050c2200643bf912f1e1906e625880988243065c022812103720d5424a86bf02c10d56079835501e63f74332862f06de00ac26d88eb080203f43c0828d00b212ee8978f0086ab14641aa866503b20edc07e8c95051a3e7a1aacfc51f5607041aa83b703b10c2e43f830b11110cc601588810d9a2d6c2698cfa837304840cb804503720cc407984bb051a3e9225dc4cd0cca03f20d9c38706de14040d988e4866301140cb812103723f4424880448373001407981b909763f5c7e98fa30cca0cc225dc0f3000a070400c802b1042133c1db84cd12561fcc41a804f194606421afc10d0fe2013a0dcc0f30df63f5c7d186650371052e1b7802b0b1644bc7834121832e011425d8f831f1203cc2a781211ef214647be83b9119a26dc77e41219f121aa40728f7d06be0ee40a540e5811e03940908cfa89773e0c07981970976011237dc6b7235112ee3128f811f1219941b784bb239210bc7408055099e00ac410927123ae0edc2008f7d223e12bc0a5c437029510be218842f04062b7c0648682897718941b7871a832f065c7ed80450976065c23986fa8e3300147d28fd91d1e0a34133801d00aa0772386c36f0056321a14cc62b05311bee7d286478dfa3f620cbc4bb008a03cc0cb862506de33148e48fdf1f52099c323865f800a2ad2323c0551d260a6621883ca832f011425d80f305320dbc66291c90c4a06bc0e08647071a3f040cb84e70e05191e0e081af1f3e139c26593011e02278c21f887f0fa620b41088b0515f1065e0028fa71d22070400c8055032e379214cc64706de331414c46478c4a465225dc0451f063e1c07980691f023de414684bb1efa3de41b78cc51f0a028c322c437087e052e0a58efc89773de400283c303de3a0402a80170f9a078689086471bc901a63128cf4808b01a402280f31f1a3edc7dc86651ef606e47ce4069808a03cc03481e11f0e3f6c0028fe30cca153c30888931abe3a4c0118d0f004218847d48099164e1dfc2588fdf1e1a44bc56f861d046f0b2458341e1800a0114034849501e6078401082371f362c8c332814f1f1e18444498d5f1d06008c66b8eff00b212ec7c544e989ce2cf433944bb800a152c00584df112a23ec90f44398a2a476c90f85371ad108de0f0804500d208dc07984390cca053c0dc8f9e829f0014332814e88733f1427386b11f5508de0f0804500d203cc11b8fdd000a24ac3ef81c11bca3e92145c28b07650b96204805515d508de0798287046d0a2e26f914e850f001449587df0cca44fc4168786846f001401080f3046e3c3c02c8fab051a1f243e6899d105a448412bc6a90c42070457c81a903d60844121903123b508de233814a83c30114034849501e63ddc6fe81e0829f139c0a741e1800a3e2433286111126357c7408b511ef104b63328b26823b2c9c7c24069808a03cc0348fe31fb63f5433280051f320dd47c391c90d6e23547ef8fa9106a099c362406983c23e540f08f93008a01a40f08f93008a3ddc00283751f3603cc3328d711ada472435b8f971f16099c12b8f8f11a224ac4168859152607ac39a800505160a1c133866511a220b4549811d046e0084339887b025a)) (q (ReplayFast.packedGroup 6 0x2416029801d111d240e31e816091fb4c0c8fb8539086e468247dc28d03b922d616288b491ab005438a48d3910e22bc45b449d8e92215c133849d123922d645a837311a63cdc73a801d00a621d47a483411e99234e45a80f711a63b3c00e87cd211623543ad90c091ab21e48658057074e28144dd828309be0b4a469c8b511963aec45e837310f23b4c468c17324f1232e00e87cd1321230e46487dc916f2fec6038d82916b21fc07b48818c76170a43fc0210eeb0eec6f389908e6700840e0898b0776373220bc4b717f5105631e84ba81ef22cc07b4195838206521d7c37325f10386070856d0e66116c9618033082e10541d746a38042007476746878f2a1bc207bc01901ed01060208738867f009c2108c9f0d4503de19f80f70c061a1c315817300a621fc858468781ee1a1c3018373196a22040298775116922061b980f7067e1a1c65a8cf921ce22041bb88b68ea71d4c0c9433f8d0e0cfc1b98cc516aa472245bc65f0016099c691908490d3002c691433f86e61a1c19f80f710d222d402988819caa0b1444048698d0e0dcc66280f70eea014c43447759dba27ac75e46878eea1a1c010801d116922b6338869e8d0f1a1c3ba88b500a622b245ac2c51d9122b64568687058a42c2456c2c50c6e1a1c842887521692296258871f8e3e462a343c6870eea03dc45680531d7a27ac76e808113d6229476e48ad81ee22b431b887f8016348c43f48ad90d203da452c4d50962207c228896c8d0f1dd407b8687111f39544c84881a10a233c85a487f8016170c31d90e690d339540058d230b8612c40409097119e43b2343c05300ae39da061c0c30c2621a401386868187184c434918d0bfa030c46541cd839a1a7a43cc05710e91a1e2108c9e81ef03dc31f86868def014c43a46878eb6424c3ad80f70d0e377c3ba86f71db11a1e3ad80f710f21864309837307f61e5434347758c261dd243cc4271db2437c029801d0c6e438c43ac749119d1c3e02b8adc8def014c32f45258dee1e2207bc0f70eb622cc29246fd84ce197a292c373198a43845808cf921c61bf484940f79166437c2b886bd01ee497c38785251a0608e44fa866b0a6d21364228f828e331114422800901e63e0c7e886471f4a18f431f8fdb1f7e0a3415f899d0e31160e16487ce82ff05fc0404445908a002430c8613109a03cc2c188451fba19947c180090c3218f43208fdb088a3e522c1c009108a160c323c6411f29160e31e8f831fb63e9440d8646888b3e9414687730b064484222485d8c8218fc7c7484d800e3eca422c6350011210e0e08de4903713440404801825a262a3d0c1eb0f91127624e87c88ee3139c04647658da6127a3aace1b0ce51ca619186e18d5219f236ecced0ce51b4e8bd878a8cdb10248d840098012191601a87288bbb10240f587348b9f21f456645bd88221842232c02319cd0c5e48e828b8e92215a0dcc7e707ba155a0cbc0590df5049e232869a824310dc1db85dc808b0164208400981e6002409080450516049c02c8055032e3bfa093cf9b015b153c3328781080200ac0dc87ea808b00247c680f302423e6c3328045051612542a78127015a2c9c7cb40ad9eee3e347ca83170e763e6c2a792f906423e5439d899b0dea02b44a681131ade2112190d1ed235d0c5e7cd854f1f2a008433283710b7a3e5c37083170812016419045bd86e21acc8e443219dfe31d47414317896e2002145c0091f2a01143f08f9282972b3c308412180123e540228f77024203cc010832102960f8c7cb414b8d72188c32e412182423e3208ec36f0c5e217a004c14b001203cc18b811d1f063f647ee8fa504ce199489f882d0b9d047608e828b008912ee89091290f5206ac0d4828304220b4c50d86a0862f04741b780450c5e16f2158c43124e1052e004814b1fa10a2e35c81608297047402286bb02c104b68948772801304b408e804501e604840a5831707560ac4332828b0d1a12c430886250012099c24c82c915be12ec6c9854f0cca0dbc01588db080246c48978e6e89773a2402a865e801319943c5917b229e1dcc894868d0a9e36346c88fc10976138c00486d31439162e1fa91970f5512ee21f87551e150ac61d5828b05623f821d6c02f05550ac6133865f00b21d54787428b8c4a0dbc7d58f9f0cca1dcc308802b2252224c2c584ba850f1d244fe414b825a03cc022811d02423e241458f7d01e63e2424a8dfd0c8a0a1c015814a850f01643aa8efc829719943b883f5096222344e588de825b0474312804501e6048436e8fd70cca1dcc308912911260eac0a58fbc824318941b791d0823b04841d6811d050e3ecc07982b102590a1e08e8fb3008a1acc1d68121023a03cc1438fdd0cca153c30888931abe1e2c01086c103923e9474784b1006208de11b8ade888b111488d4287892a03cc7c48dfd0c523de433280990f1618442588893160e357c1648adf1d0104b624a80f31f1237f40968f84823b04841d6804501e604747bd8fb90cca3e741438fb504ce1e3c41a85cf8382206a143c66d1f71047609083ad008a03cc08e85cf10860a1c07946d18cca1bea336c6650c221ddc45789110d1a453c25884df17ba1a2c3c287a10ec9173e39d86b30042072425885cf0cda09dc4d581e91afa1b44171484784ce12dc89b484380420f8c7f0481d87ce1a42400c71f251d) (q (ReplayFast.packedGroup 6 0x127485e424b86e21ad43e78cef0592456485f41bfa15a42142c884b101021bf485941bd96b6092c366409b81360a7c02088d1037a3b04435849d1ddd06f6020853d11a213c42018407037a164425884b7010239fa0dec55102e60dc43bf886b0f4620fc42b881722f61d3454c8d3123c23b1477b854b0b2237946cd91590a2213940df81bd04c60b44425453d91a23b8c3a487b70f46215c89a917b1d7e00dc3dc8807159a190c774429f81360a7c204804109e214f44688749106620fc12b8f648a7b0104468840909e21f343878833107e12c4040853d220a1bf4851453d8082095a278c04111a20b2e2a887a30016155c8bd8895076e127c1f784df086e209214fc09b0082234414f909b10d61bf487a429f8136010446887a322f61edc89a829f0db60edc24d84df0a990a7e3a48857107e1d3c25884b70102392c84f8e4d053e43fc6f291590df606fc0de82cb05a2230a14fc6b9053d0cce1468de522b2366c38281bd13410a7e0408a9b1c1243e204dc04111a214f404d8ed921aa102456e84b10102438432f82672125026e46887a322f6026c76b8a991dba02a60a38080813723443d188170152002c44a917b0e9220fc419890508121f4c2ab83ef096612d423884f10b7207043ea914703520bb40f6809b0356353c18a829f0665026e05487d1062a0a7c04d884b026209546f5490591a21e8c8bd918b096212dc04090d88a7b0104468853d1db243542048add212618ec46acddf0cbd14f629c88d10f4645ec3db91350e92215c2a885470a7a38947109091120a436425b89a3100e1f1c46a83f0920b020497884b105920fc436d849b22b2235623b85130981234602d805715c91ee61b88ee509423b9a020c75b008115c600f86fa8083180c0204087a5761eda020c041010e40ac02080871d3e005c043804109d63e044688e9f00a60dcc43a8341205d021e275808681ef070400c8b1e810f1d6c07b8041010e0b147d84087810e03dc020887f1f7a24847e840878c0613ac043424184ce370a043c0f70082021c3ad8e8d1e0e00740288373093a21d47e98fd501f63f42043c0f7010e01047d1857107fa107c7ce408790fe13ac02080f70eb622cc7de40418c0613ac02082410f723de453d8f870d720dcc0438f828f7313ac020824111663df22bbc28d01450906120812b805e04aa120c4eb0aee090402087b91d0a29ec74986b907423a3a3dcc0410aee090443f8e868aef13ac2bb8241008229ec3dc88d500a23c3435c83a11e11235600e8881801624ea3dcc01d0f72014443f8f028f7329ec24e888100160dcc1a087b8910321fc7d947b99f6e22047ef457789d60074120804106e61ee4780805100163e9431292790aed1ee600e824100820dcc7ce8f0100a23e940058d231f4e03ec2bbc3191f51090602082410aee17143dc47e5942e1eaa3dcc70d1d123c1400e805106e621d424e8fc31f8203ec7df4577848215dc2e2c41f159515de12080410e1a3e7a120c041048213ac4598fac84830904275804111660dcc4f58fc124023efa120c041048213ae5658e610cf215da120c8b31f3d0616028800a8083180c020412b88c2090495e40e1851a0612020c2c5117a125402083ad01c21254468812b01ee13ac6418ea1092a010401788d100a60e9c3a489bb140a137c141810b021205ac088852fa4960d8c3f491ae8a133a642ac85e489d73a9480880530b89038624a804101c2005497040e18082234407b84eb01c23a6c0298e550a1113ae02088d101ee14bc2758e9b200e28442e18d230def12c4040901a8a5f03dc2978ad51242241449080f710ea014c750452f9d361bdc80e44eb8c862b52020c7e511aa01020c6c6b90f7214bc70240418fca13ac46880f71282009c21085fd07fa10dc29c91a10fae137c0c680411e41063602b844b0319250627587e501ee24ac1d3893b916222240cc47e58c061f9249ccf15003e39c23f2c7e5117b006c45e4937a022007c75247e581ee24ac27588d1074e39540958a0513760a0c26f87e505a640d2497d19f0fcd1f96169837320224804691903889d7234449784eb11aa03dc495893512621f34284c875140a0a0c459901d05a6137c28484f90a9611ec3f2492f8c0603dc49788b3200d24be00d80f71256234407b892e926322cc78b492f801621d44978d23126124d64598e9a926322cc563492f86e622cc8f0901c9257014c02b8e70920b341c80c48d18c0603dc7fe89051d2e23441628ff691a323447ff47918ce622bc44384e70f2124a600b8ea4924b0eec6f34905920a03dc7fc8fff124318e456a49058c06241407b8ffe920b241407b83731ffa3c4c74b805711a23fdc312927920060c6400b83a691a30dcc5088319200603ec4689000920b03dc4598ff891a3007c5088d22916b430c07d90c48b8b0eec3cb919f19f903de30180f686a712c424b85c4831b1f9c45883b706a503de07b818d116a0b143ad887f1d9922d616280f7116a06341b981ad120a04ac49088d110fe3b3a468c37311a1248643f8ed2920b0b1443f8eba825721d418c84e7051a233c42c8a91115e04aa0c6c2c5120a22d407b875b031a21fc860418d80a600744908875093a1d6c1b9862124f2442c86280810962207c26a8add08a20632490c75b10fe42220ccc62b083e4c0c8fb8539086e066248dc159020d) (ReplayFast.packedGroup 6 0xe9c479913d09be0edc2fa84810cbe099c86443a78f8244840e081ab050637943f7800b11121ccc35e83a7000e184c25d90fa871f015c1c743a7899a42fa173c2cb00221af41d382e700ae1f0489081c11bca1af4874863d0f521ff428185f508c50e9e165805700220e3e31a8cf50cbe099c018433384ce4362165c05700162224008804106660e64165909d11e644f426f83b7090249ea199c0110d7a0b2c84a82e78c7e1832165c6bd0c2d0a6623f9090848f1f7c42c865280770edc01d401180320042122cd930c2107d600a8c8682b71ae4481409b93562af41b14011823201040088b3701363cf43d1914502b63da40f68f6482b745641468c0b05920a7c7b3409b848a026c020801102b62cdc1cc87c10a2e448426f81f50c7a1ea416982cf0506446c10889bf0d42121401e846b0b8e242a0fac1f502b5091604d80410022056c59b87a3228a07d48838299048a1ad414682468533026c0088041166e056c0fa87a3228a04641229159051a0b243e7824798164412122c09b002201040ad90a303eb1a941db81a796b61b3412282c324960d8c4d587af266d056e8798b3721361e8c3e091452242194c87b8637093a43d40ad81a7097504be31b883681eb06ec2ef401181360104008812f03ea091c35c805b074e22c42c884b1010218f40b080f51e91091e02d85510ee23dba0fac1ed025e016c2a887711e82164425881f501023dca0fac05b0df904be0978f5c810b091c042417b85060a4c14b8adb03ea0d8a097c12f03da3d82097c1951e75004604d805713ce270c42b8889112a00440978517087e278c35285510152137c1db83ef080217ac258837902f60204644908b05a60a0c60590c882f73224865412f80ae1f04020812f0c7a070425d412f8e9e427487d8e43025d0046020809b00ae270c44a888913ce215c008843f13c61a942a880a9076e0fbc20085eb09620de40bd81ed8c6e1c820bdc7c10c4202041c790cf211a099c60586350d521f540d28b5682b70edc3f385c1086e137c9158651059d051e2b582ce8023188400881470d7218dc32e41478c42270c458888913ce215c41f80570e9e0a640a3815b059643fc7278e511dd2099c605891d0bc605ec142828905ce23240f687dc859723fc41f832882b742840ad802b116d0a6629f815b093a194c87f415ba142427c20b90868023188435a808102b618dc00892f882b7270c45884b117f6015c3e087ef1112279c41f84db0e6642fa097c9e711fe215c41f805709ce1dc42a3833281531544562409b808202a404d8f531eca0dc459b84a11ece1bf479e409b808202a404d812f21be2b7c16490f30efe215c851891d10d64412097c62107da2cdc849844b093a21f48708c350102100421884b107e242ba065c05b0df502a6054809b0082032c7ae805b1e7e12742c8863b1ed903d654c8f6c8197188410181471c123d442a880cb1e8a009c218914b0109032e79c8adf0592211c7aa8c3501021004258895a8153026c02080cb01ea02a414c863f02c102a6020809b019603d402b87a322f6205c72a8857080e15443a68adf059204bc098815b0152164447a85930a221a1c24e91592192397c260840305951a1e8458a992151101e1b880571caa215c56f82c9213a24748ac90f919de43ea07ad0d7080e009c21880f4880f015c72a90d70f4645ec3db913510ae080c56f90b10592425454c825b21ce097c35a86868197032c31083ed9c12051e2658ade8197188402b8e5501960dbc0138431080e03d60a387ea8197015c3d1917b102e395442b805d07da15441018adf059204bc098815b0196152c12d91590b221444131859309de22ec41180f48197421454c86a90196425a1f6c0570f6e44d472a8857023242b4848818d076e2b7c24e82c921b2456415d90da831b1f1c36d863b21b1026e0c6809b008223441f687d100822344435870f0e9220fc85181c11bca441a387c7d101cb18e407243eda126040446a418d81360104468818d1caa1e8c42b917b07da1f44387882510d6395442b88431d86201c77948439caa20fc4218ec48e1f1f4472a88571dd23afc40387b887db18ac1b78ed723c23b7c2c884b101023b744038ebc831b026c02088d1031a0fb43e8870f0202212c7b681c11131230e1db854c91333cfc1c68f6e9097394c412470f9e76040437e8f5e87db063404d862b06de04048f08f391eaa099c44c8f56831b026c02088d1031a0fb43874843908644421f6c7b70fda18ac2c884b1038202fc01583ed009920962c888f50962137c48791d68e1f1f44278886b0e1d1f4635c864302c11c3e3e68857213a43e440390fa89e318ac1b78639094249e4072c6a901c9063646887a322f61f3442b862b06de046427885510e1e02a4873849f09be425440390e900560632387c7b70fda18ac1b792790b2212c404081c1017e0cc429ec3b7009913c63e690d7080f215c08c927921b64244403915921b20b2414fc6b50f9d06fe1b884a08137026c02088d1037e42bc1b8886b2186422413381dd051a43041a090c4837f026c02081bf1d963b2473a81730efe0dc442b80a923c23b4475d88071da506fe04d804111a206fc7a28f4906e21284125cf370dfa3d2a0dfc09b008223443e68833107e06fc12580a904ae068c864908b04ce21b43ea424b8f9a215c08c90870496)))) (q (q (ReplayFast.packedGroup 6 0x3dbc7b884a31ed90c2602c8309201a049c81b430980b20c2413381970cca23ec88a4309832e1994889409191ca209c280862106e21aa42298091048635fc33d830919860da2251c28d04ce199425144cd848e3c4a250c5d5045a05ba212cb350c21036e43080da824f199421240db8942036c79a81270cca1bec02a8e73004a0c3c6e244bb8c860dc494040db81b6128609386bd0c5a355a06dc0db024d1096308887b141e23941db84370702109469440dfa48e0dfa06dc0df094212ec318863f0d6e036a25dc0590c5a002c002905b097300b425c44a180b218fc316800b10fa001406b8eb908120dfc1db8a0e824f11d4093449b8c7e05f223fc4090e69037e06f846580521c4206fc47f01bd047e2db811e859718a4165422f89d208ba217c615085d0cc60ec8330889b107c2a042f7858227a20a6c2f70299107635d91388187009c06143e58c6e1f821c2c41d08990be602a89ae8023062400842bb8036339a11fc2c3047d0a3e20487d28367140438983850365049e430863f01be0dd48238fef1e5e016424e925120f1048e1e1862512ce342206fc28f0c72140438983b7243e10dc01b812306ea037c79a8f271e2219943cc88bf1ce5037e02c85010c72487c21b80df02460aec826903f0cca162c09382f8857701642808639243e10dc06f812307b20aec22283e520b63fd4232908087cb01641f242bb8a02209c31c82bb243d119613380f4844b127482b412789622b742008d7e824718e42808713024600e431c822510e233cc32a812687cb19942aa858a870f016436843858a020e141c343cb9afe12a21aac69d1ad21a6215dc31d08a50a6628d85cd079508ee00b8e9e80cb2684380401180320044032804107ca0d5487986bd06ea0a6415d823b06c242ea15dc6bd21ae00cc89c819521f50a66232829900ca004401782bb0556422a14cc465053211d631f84fa8533019484a40b5816a0a62232c35500ca428a203c55107e302646118d1886ab00441d6801906aa0f96008804113221d24115805b07c90fa601984fd0456119c626928886ab019402090bb06aa0e64008806503460fa468d81d707a207041dd896e87d3010403283e91dc90d5603280110082435c1aa83e9808201947218e470e9e264450083f1096212dc04090f887cb075438c43cd8bae308c2c8435589fa3b92185c4e70ea9092e170871880cb092c03242bf87d20f944d9429982ca287a032c01900220eb403240b78e923802032c0410e3202dc0328299210e07041ba8621103649e485e838d217d019605b806505771af411dc991061621ec1aa41b5810206d4258823a816f02dc0208719057642e4844805b0e9220fc42b865303da431215dc01100ca02dc02087190532022c71f8e3b03820eec4c8830b110e1fc443d87491402262c027804d05d2219423a85b90a3a163c02f899f046a48f207ac00b10fa1f2407a87d480cb010438c80650533016c120c7491321019605b80410022090403290b9215a0dd435e81c1006618e489984ff217e0e34555861e80cb010405b871900ca11fc1b884a121ea07041c6840680cb26440328a011dad01965a88064848302dc0208299213502de00c80b70022063629f84cb260102f61bc83ee816f02dc02080bd0e3102de0c680b700821c6400883cd111e014c76591810576084412090bc85770e6415f8081186a42fc46b82ba879b223c02983cd09362304029849b08ca21444d3884e88cb096c12f846489373b9c13385e688cb07041dd846513210f3624a86b50b06125404083cd0962097c12d918510ae07ac43d860703690f3631186b50f2a1f3c37582df0e8614ba199c2670ea5063605b80410e3200440c690ad06e2128485e849d00a6346c765418d89360f3476b899110f606344ce9181076e0a3410890db1b860aec19943cd89fa0f3224dc053111d0f361e68ed6890b002c56940b78032010438c8011017a02da240c40924b102f602d888e816f00bc1559087090a424405b909f096e120205bc02f0556421c24290910d6a188c24d90a10c6e26f444780531d7e07fc0e083bb1322221c3f88ce7143a013413b8437017a1fa405b449b805e0aac84384852122139c185c30b16191216155908706e218e425088bf213e3afc6cf8a1122f6173a240c99110f60ba220bc0511dad0fae1f583e92341101e1b8862108fe49e487b4065a1aa019486d4405896207221f8c87b115e0fc436d849b231616c42c4851308ee156a157c43f00b2072400586a50a2e22541bc82ae879b18e43dc81c10799100e3498782879710242029146874f07ac3ec438f89be1fda165c0810f2a227c33d412d89ce1fda07fc12d13c5038e1ba85751ba2038c17080ff0025004602080110e32092e0ea8e61042207ac91e40698862460410183cb02c21a2433f401180820b2c1c780111eba016c00c81c10e921f0441f84151e7e37947b74011871e0b2c00886bd00d2016c8d48403074e092a201c05b0d7a0fb61dd80190016170443e835589be3784174406983820e3c16580110d7a01048d48f471e76206c7af8267071a0d540348f60874f0dd4900438f85960044020838f0d7a0dd408c8037232214042b484ab22620caa1c7cf511e72016c32f826710363d52165c01905950b9e31580068597015c008804100161f0444487ef22420b2c173838f0e66) (q (ReplayFast.packedGroup 6 0x33aa369c87520391b4602290208d33084421b84548d2703ec80c4093812623a2343c1b31fcd11f61ff847d0db1197e35d84dc890f05ac1714339890e0ce2184c059061119762b980948cab270c18c46518c2212dc4538b268c7724ac50a8e808bbb21d44ce89f889170a0c149829709162b6a2dec4df16190d76273805106b916ee60789e28b0b005c74e4085804e10c40f78203010a46022b8c055002e162a22ac05108a91586028876c89f7014c00544ef9e22014474a44dd80360eec3b991290746378c24d42238776088a1adc91f06b5132e25b849a898727c4565847d886e10044d9447b85061be222ac017017e34b43e044518c56091220ec45108f90fde2679270878f130c26e436d86da2b7a1dac8b1116d08664d58218876727d41fb43a98776006c6f3436da23a109c8c0932f04060d96304845685cb133c01582ab1c720e146cc85670bfa0fec6eb8c7f08f50a263fe886f08320fda049ce1f01250a1602980170df509c6228826193ea0fea12bc00d23ee0bd41d4853a84ab108413885fc84630eec00d8222844f281c6e782588447379c30841dda3a2331a0d1c6d3251d04d60ee856111ee39b207ec037055603f2092c551113a184c1f840fd806e04d4008804507b20dc41cc81250042065407e88bf1df601543a481a3106620fc12b40fd8042072425981c10cca153c89f80fd0c221e2c1b287ed105a0a2414288af12261b1457c914f04c60954118876b0ece16ec27788bb102620e408781790091068e01080110df6199488a419580420652092c13500220494869866500320dc437d805506d904960228135003200441b881a30c7207041c68de5107e20f43f888af0efe1d248a280551b3609841118227251e453c28884df07660ed41db83c708aa013c2c28125021d089e45f8ed4844722fc73a41a3826a00640d1886d07d200446f2883f0fbe1dfc0028f4e826b00dc11383d910c2140c111837109f604d433283e90546188479a88bf083a3ae209ac639008a0f641b88611113a22bc422877f117e04d417284cb1d7104d65898f35026a39ca27dc22710c2140c1118045037e2c4427d83e307d23cc227dc3d9039212dc0188eb5054610762ee8636844f00dc4308503044618e40228039083a416c1138665095a3c9c332863907b222743088845115e132e27d914e895b0164256858a883b0f642818371037e415c13383e91e4e0a8c96a862109962b7c02c87a10c6d0f0e458914e86db22fc769422390c2140c111804507d23cbc02c800b0392001425b907d10d641e2194c0550ae1088e43090548317016c72a40458e1a011401c818b07d23c6a0c5c039008a0f64805801b00b2062c59c86fa831700e4022900b07b2006c0c5902b0efe20fc47f81ed00720114194902e8413460474f418b883a011602285bd075601142de853f0786088c008803903b21afa022c2230b7a0fa4008803906da004431c803906e201640228833107e00640e086fd1bca18ec8a381eb006e062c3328209221e1acc886418b8c72062c689463b80720dc445a46378d5240b41214617893a41ca2dec03907d23d9402c82230022442433285bc86db1b3c7b5422380720dc430b805900aa350411188bf1d61088e01c8371044622fc1b646178032218401c86fb093a199483b886b20e5183642b92e50f91181e42e80088a03102400f84be89f7137c0e344a188121e0209ac54f081204d46a885fe890b007c0e444818c5a32b220ec03910c23fb21b6c05900aa39ea1b4c4b709090d0e008902a863b007c94943178c22007c20489948517007c2404233846626820e3ca23131a0adc6e3829a807300e428088028367008400f8e94826b007c09a417da3b635a428a41639422225209ac4091982357a084c2d508e9036e00f80918f9a233a01cc465007202440d980388123107c0b1407b8036404a01cc0db00722184280803706da01ec084832a80f722cc821863f02fa14042a683431ff6004429a809107ad00e606d88b3007218fc43085cf02fa02447ae4039807201ec430810880f7036c4598037083a409c31f84fb20520dc4222805705aa04d47f5807b08e904d645980db0c7e13ec814844505aa015c5b1860709424594141828b15210426280803706da042201cc501006e0db401c88610213042418e81c6821300dc31f841d02fa14041a1854d1bf637e40828109258a0d141b4813501d900e6459863f01b6111402b801900720b54430803702fa1074306831721fd183623a877b20d511d6145915880730064459844500ae036c01c88b308ea1834837803704ce107447d91028073036c01c8cf319aa0a0c0dd87c304ce11d4306c8b30c7e05f488046079166006c804460593721e3a2f3c5730979177e54b8ecb003a40222e7cf2b00223c622dbc0191fe9164e7f3801d1d5507d600d80171d55036e1b881f501b5140e00c85028b07006c00b8e748aeb3c440108f268ad724e401088a28ad3006400d8f148ab7006c81f4547802e3ae22a0c0171d0514be00d90108a07006c7f344ff802e3a9a274c2470009128e0cf916f034106ce6e486050365126e37f838081b7119423a80da8613015473840db8936036a104c0310c3d036e31f80db0d761832093c209256d036e04880db1e7e024406d83d900b206cc85581272115036e04880db07b206cc1848f1d01b6) (ReplayFast.packedGroup 6 0x4fa263c7c10d5218f43f383b716ae1b341088707266d05c6322800708a201e437a8db71b6a408459c843f00b2219c36e86111a5216242d88887227a11dc28984ec80f31afc29f8545098e01e40b89023087e19942bb903c80f318444439023087e01644f180788a8b1afc29f902a898f40ec3f9902488a3001c2288ffd098e0db47ff86210d523fdc8008e97096e007c4128f79172a2c942d5867b0cfa10040f5838310ee1fe419e44c79ff6001c2268ffc88d7404c3f9900888a33ff42268fff01b63fea226c7f320090fe622e86a90c4204fc5ad853316ba27d495188e6879f172428a42e5929634d430542a18fe640f2084c0db1ffd01e64e4903c800f001c50c8078800f00e4003828900f1001e03c85e1000e00e480f90150c8a3fa480e80390211001e00385ef00f10a2639f82e481b71aa4226400780f218ac8ca864500f218ac02380db000e3fac81384cf0562088674e80510b0a21d2003c0790c56011c06d8645044205c4332903d051a016421f862b0056133c00383f711be18642008429085a0edc89e8a09110608448cb83ef0a7224cc2a28d4c8443114403c40db80f218ac8ca8ffb01b6199480240db80b210fc15086dd10ce34a426f84010a7212a46bf8ffe812b476c430933680f300e43228079200e088406d901d0d760a2404a40db80723fa41e7828d0072036c7be8879133a007c49a40db8ae64cbc06d8934879f00e47fc422180f2088401c83118d7a0dd496a9018844301e401c9015200e407c3328059084904262748ff880f301e43ad807904420422111c2d3059e0a0c325864d2235042603c86bd06ea042496a900c8213042432280790d7a088c1ba86bd25aa3fbc18888bd07972674146852e862310fc1ba86bd25aa038c222805708961a4444a903509be0a34678899d0a72227c1f7410980f20dd435e92d51ffd01e603c86bb06ea46e4084899683c3131c6eb41098c8a0dd403c86bb25aa46e431e933502120db47ff809502e617ec2b3801f07661f343008a0507f20a0c3dd410980f204241ba86bb25aa46e40f08a9e82e33fd43328fea82130dd403c86bb2372265c32f807980f205c41888ff72022404c33290090f9e0422188c17106ea0c4481e8665204e40d431a92d50fd22d5449b88471d490c460b880790622185435b83cb051a11ac354823d079e0f141088229223620fc45e8de7076e1b345ad82c3043208045ac81e6879f0f3c21f86651d4e132620489b288d701e41e5817103c2408c3e788bd01223a821e7c5df01223a721e5c3110d6e01e40b88039200a3ffc332823d1ff63a5c1e28211079620fc0d481bb027e2d6c29983b30be60f3a1e5c01f12490f168ed933708ba1322188c07902e20dd496a8fff03c2088c3e788bd0622187c048817286231f3c503863b10e9088e1ba92d520450786332903682e3088c80990111fee05c435b807903c240245aa810982123dec2b983ff25e62c9422e8b1d0c150786111901100f23fdc14681710d6e1854322803903c221b4188422382e21adc03c82270446409c5aa8611126e1f3475242238d6e0f1411e8223051a1dcc1889129224206ec88d8b5b04220edc89391da84473fec74b801f04450f160708ffe83c30f6435481e10802090c33d820108d507861e284af111a0edc0f0423d8d52185456f8203086608f2113c43f100105c603c84dd1fee4044809817120121f3c08482271ef5042674c8051117a042203cc6451fea3f9c03c86651fd60f2c322836d036613bc38943cb86ea1adc1e540798c8a3f9c03c8feb0a06088a2fdc37507974b547f74079887e01647f7863500f21b7469483cb10cd17be39f803905c911ae2d585ef0bf611ac0be48a780a63c0a090c88912020482451c02b113108e60158238913f2cec811423985ea08e23a2c74507fa46cc22e841a913b015c0288e869133002c1da47eb8316184211cc41f0fd612c411c488f804e10c46bf87ea90e30edc19843cb8802137c29c83ca876b22241da486185ba26a238dc71b05d11016202808082e310fc02c86dd02e234a2357c6af066d04862738e150242360a42ec059087e212e2a786650b15211e028871290870614691483980a2127241bc41f07ed20964e18d229047133c158481383d60b244e04803887e270c44a85910aa212c41f789890d491fa61ba92508fc33c1c0298e7a85470a8c31b47dd876e06f23e9c0550939176e40b91450fa5154e04290ac882f1d243bf841686b71adc1ad8d8486a7015c3d588150aa6176c1a9808c8577097c15d460d8e9218323eac53507a91f4e8bd847b85aa154c96b847b15211f462a786650959077601881dc88f711ec098408780a2021a3e7ce3d0c520db211cd18b09ae14e411c47cb88a638b2043c0bf010d1f0e20087348f73403400f8ea08f5f0aac00687148f43015c1b4479980a2015c744478380a229da3b8c02109390de625880f101de0514086807106f2012a36dc09d0db601ba3aac165027513662048796883b020426a84d9083a09c23a9c00b06311c8627388ec8e270eec49787968e2310c442d470f80b6101a1f8c54f07e11bb6583878a8bff102402a85fe8da31b447fe41698b8e05a2209c6ed04ee104a376c4d501da1bb408b83628bd31e2c8a282d5152217a43b546f98c5a082c33f445f8afa17cc22f8e2e8bb71f2c2ed46db828a))) (q (ReplayFast.packedGroup 6 0x230c18e41c3a01e3fdc8088d9b08ea0a342728de50d8e0a9c13282d103860aa438041b7907e0dc48f082d304460a0c5028ffe82ff22f402c82e11cc207ac057817f039211fc2ac40af8d721ea405791e082ff3fdc43a901082e3008c483407b845e478203cc6a90c7210e2034c06900f201ec332805902e222f437d417180ba01a403c807b0cca184445780590f02272421d84410d1a1bec8a7837b0b1e14446d28da3241901ee81d9013096e404c03d81c8821310b426b88ea80f31c34034803b00b202b480f406980d23fec1b68109007622cc03c901a821304240348ffa82130424034c069007605c480a90250c7e402400d84b7006e0ae45698a05048e002c141902700a2142c398917d15ce3a7497d864f1bf610cc3054171807622cc80d836d00f3401c74d88bd108501a6162902300764054003835907561afa01dc0070c8a01a401d8fed00f201041a1812f8c461e54354867d04060b2c0d340799fda3ff403c900b025e408459c902b02fe05c4257417fa0561aa41db833716b640bc0dd81b6825f01e480586c114da1744817828d140a2b6c1018e9f13f21f3203cc36f0c5e01e48108b391b2620fc42b885f0ca640ba03cc62f0ba240bc1468a05110e07641db8a1d086e17f474f823b0f9900ee03c843f025e00ec0348645052e05fc7f942978c8a00ec034812f00f21ea421f808109622f1c26f868b1fdd04be01d86451fea01e4322803b07723fcc034885d023a140a03cc645007601a403c8ff31fd623f418c87cf0c8a1a1c277800a80f33fac36084810ba100ee034803b00f204bc14b417f89ce05fa14bc43f02020a5c8d090110a5e0aba150c3d90a72154438c82e10806075214bc3d90a72154438c81a585c24bc2097c069007601e421f83d904962ca4167873d05a60a5c925821880f3113403c85bb054101e608e80790fe613fa03cc11d07b211aa01dc06900f201047fd80410d6a00ec81384e7051a408c31a8a05048e2b6c44388af120238543908705086e077c585403b808204743d481a51d3a177c02887c1082a06ec811812f00761a2a0d2c7a90c7a1ad42d981ff01361cf4149872280f301a403c81a506623ffc7fd86231fee0d3419f8e96869b400c028801f0ea50cc61989029204e139c14682471162240424f87050eba1d8439643318f9e0cc219fc6a90f350cc653d893707423a920d2c069034a3ffc31185d11ff5069631e80690d6601e40d283310b660cfc311873b01f61aa44ce8203027e19fc33e828323be203c21587270b7e24b219fc1a520450cc6804863d0d663a742ef80510f9a002c44490230e76281414185bd0e4d069631e83af00d104b616c923e80f301a408e80791ff623f4801407980d204743178079204e0a341238a05076a005401387cd1d3901e6034862f067e29ec752805103b20edc49485c119fe06945024069800e191403c8069025a3fb4805804120420164198902f1ffa0a342ee43319fda01040f68342825b01a403c864506623fc41a68fe7025a0abc1c78686825b04b47f9438f83fe16cc04d8347071e1ce21a6cfeb1fce3fc42758f770a062092198c45109160cc41a684e70fee4002228c07900820d342289002891701a41a68ff688a307b47ff43cb822216d21a6c069066210fc1a6848b055e007c1e584508917403c2bb9010869b0cc421f80790082092c3eb84df05a6492c245424b8a7215441258542866301e403480411ff601048129009096e36bc3a78331204e139c146892317f62f1c55888a90886448447c8de522361c1410989a0866301040f680412045051e3c5858111b2243426f814680d301e4198800706de19147f6804120420d0c312927900d208ec43886a4866319141988079069a19147f5815b1fe6139c28b862b0e06005c74a434d89d63ddc0ad8ff309ce195400b87931d290cc603c833b00f201041988ffb09da400c02c843f00f2010427389e3110622148da917b11ea1c640ea8e9704220d32276c15b00f10cc603c8331067718ac034433180f20104198805100b23a72198c33b0016222403c84ed0d4a278c1db815b066240d2276c04106de408c31292791146409a228cea30aee3a9219dc07900820dbc2c2843f08a218ac8f08929051a278c051912906763a8a228c0410b0a03fc0ad892887c3006c389439b887e115203cc3e100f2001c1cd836d1d3e014480589f90e250e6e03c836d07c201e4322839b1fce3fc434384ef10d10e6e03c83e108a222f41cd83a180a21f340058a05034a26ea1cdc8bd0a11069626f82830f6e1fb43d591b5017e0e841cd81a500990f861628078834b012c0d2810d123602721d0c28300a2005c3db87ed017e115404f81a502b2307c0244079800e01e41d09021204a40a41f08adf0406408c54f86a909d90f8680484b70bbe3a7402887cd0df6002c47b88b110fa462c3e38757076e408c1f086ca874310fc02c83a108d6272427fc07b055d13b6121867d05fe48a21d0d00b1672219c81581718802102412182031d3d01e632281711fd6114400380790c7a058431580891d3a13b41d040898c5602221d0d02302e311440b88645000e01e421f805913923fd428986250742223c27f84c68113009c2188adf04060e5c04486830b4e0bf42d5451382e210fc02c89c9206d13b6028858519fe20fc26384370a2a476c38382111b2a) (q (ReplayFast.packedGroup 6 0x34c0a190f9012e42720a1c0d3052a050c0ec885b0912136c1cc802b07aa17e429a87111bae0a5e5ca80ef04ee08644d58e58852b034c1b781430c5e217c386829521ca424c27490e2852b216c20090eb0e220d9c76d42658c5608be03282228287034c11080890d9e42ac8898ef500aa1bf2069c0d30442136c0ec83b700560f240328233048e08440e080191b8606a412f883f06be03ba069c22101a6050c87a802b00ca08bc11982470422370c133909a848f476c2e993368287034c11086cf0a7e1afc015910d214e099c6e18211052a0194091c22f0465034e29f82210d7e034c29f8123048e0dbc015912f0a7e1894032822f0d52223c11981b30f620a5428a84370b8e17540a1884511a2131a04bc2670382006404b4247a1224364015837706de44bc7a886fd00a2154c76b40d38a7e088435f80d30c4a00ac1b7912f00ca08bc354888f04661ec414a85150422171c2ea814305f22bf2091c02b23ae134c26b8453073e1414384812305e1034e29f82210d7e189401580d30cca019411786a9046600643d88295079a145442285c70baa050e5ca81430b5645e2069c36f005644bc069909921de3d6411fc0590df908ee02a8410846700ac172422f88520f24402400789b6333c0ec8d1f10b609fc33b8679000d088e01b863f0daa1f2c96291d484430dbc109c02b225e000a0f7c22b00ca18ac01591db266e11a436f893f0dc5070e00c823a810f005c04341b78d461ee20d9c0190b09069601c86d0832f19142ba41878c8a173a0bfc1b30b2504b635b842e81fb19141a240f5831203f2056c6451fd9028e46e857a8123008407a405f82f2017a01dc179133d001e299823e8007000c0038f1b01220dd435e803a8123000c04880071e360dd435b803a8123000c78e80030c8a028c78c8f131e2202b4790828d078a084488d8091107d02b600180071e360f9478e40918006001c78d80391e2e17bc04840a380063c8c3328f130146000c78a87730c22448443d8f1d0c8a000c0038f1b06ea3c441f292d5047a3c847388de50b9a0c72051c0031e46001c78d80391e2e02241fb84cf00560c2420088df076e199428c403ba5aa3c72003c03b0c8a000c78880070082173c0518f150ad21012051c007020200ee05680031e3e028c78a803b1e2e001c79084e7183a0edc0d38f1c815b000c3228f11000e01040f68f1c8147000c01d8f170c8a3c4478f80070082173c3a78d3d06de18ac8f08f2109ce00ac789828d11a6028c41f885711fe10f40d5911b222e2a4411987048077000c78f80ad1e2a12dc3228f11000e010401d85ce815b001c00184f11e39001e0018f23000e04b4056417b89ce091c1e1412d80061914788812d1e320dcc7898a7b266a3c82096c00302fe3c543228f110a9e199459f814f0c221e3c77e8f21112621646af8f131ce2026401185b3025a054425880f104be09dc12d8363135605ec16481670f660cd20bfc64500063c440ec811d076e3c846c184cd111102b60018f17015a000c3868f230cca153c0018f150c22224c6af81711ce1001e0018f1f000e3c640bf81871e2a12dc1b6856b0bc9061e0018007058a3c620bfc003000e02b64988f18800f000c79186650a9e001c0568089061102b600180ad1e4502460018f150ad2249201dc5690391001e0018f15164e3c7a001c007000600ec80b809111664082048c0070076000c80b83d90da1000e0018645012205fc01d886b1fd105fe048864500063fc40bf8feb09d63ddc7f282c51fce12dc281818682ff000c3228ff100763fa402c81971fce12dc2818add081205fa0cbc645000600ec084c70d1fd1024601d864500063fa40848645000602447fa803b1fd201642a781970a06023442584df086e18fc90f41978cca01647f4885b08020fcc44a800b002e05fe0b88e9481231914001803b1fd20244084c8b31fd5024600186451fe23fd42a7866501222c9c7f340918c8a000c7fa8387002e01a60448e9480cb18ac0844003807601a403280030082405402c8101200e006c0209015001622c404084b10b22462c7be85390349000e80f8ff90006405404882c502fd024600190150f9e3a6c1b9805110ea1a4c80e400380b2153c0488197200e007c74d80150cca153c00191571efa0fcc0a88adf232e0b2442941978cca016442d811d080240741f9828d11262812048c6650a9e01646d38dab0f56002c046884b232e22c4220843b07e64a3c2c7851101c21302034c06510d6019403488b31ff60244353902681230a344ce822080d30194034809102e222f2048c0650c5e216c0ec8489078204243e5406980b20dc40cb8665266a401443a903c80cb019401d809100d205fe00d900680d300ec048806900ca3fe40ad901d16a2005c74d4065807602447fc803b00d20104048901500b2406c0329007096e2b742f586fa80cb00ec0348041012240543bf88ff107e016480d8da70e9e0dbc0bf8f7d0b221df40ad901d08ea0a3447d84e51bca446c363821300c905fe1708e61015e1b4a093c1ef08620544041812705dd02463868069008205fc804902500363fec31f809100361c6401b87a081230dc402082e11cc205c40578e9d0122409a0bfc06900821c3402c83710e9e05c445e877f00161e8c41f885711fe22c443e881702fe1c642c888f50e9a156426f81b70386) (ReplayFast.packedGroup 6 0x1864150849f134a22a203ec0e1000a18fc320861300fa4194061905d0d1a12c433282b08187190431f800501c201f40c28fe901863ab420f92bd068a007400588b1047101f600281cb083e18fc309802b10b601f20f8c0511101072e002802b01c218f431a86410c36083c0e590830fe644bc79941cba0fa0ee48978f2e832b11742b791b2830b2894002417b803202b2070c2bb012e001203fc465200e004485b400580fe0014232863f0c7a18d486090cb2162403400890cd211605ec137407f800a18f431a807f030a00448849107032a43cc33280e12145065631a807f0c7e437c002887f030b01fc2328635205501fe03f84650c7a18d481a80050022061403f863d0c6a186c0ca911521f61fcc332832919b207c20cac00510fe061603f863f0c7a18d4874407f800a06140ca863f0c6a072c07090d70cca01fa0e5c63f0c6a42520cac005030a05b423280030c7e18d40ca9094830b001423286350c32061400880410006408c98082a1059223347ff41858c6a19a42328185000640dc0b686652045061631a80050cd200840c2816d14f63cfc3e7835d1d85061601081850cca139c358909c830b42ac53d887507d643f20a7c16d000501fe2329019002243aa002c0b10576001431e8641029e01fc82c816d1e4e0c643e78b471d5605fc0c2407f8c8218d40b68f2f0c7a18d4320807f0a721f3c83d8eb309ce007c501407f8c7a18d432091b3086e117434a81e500fe41ec75984e7003e32fa03fc3fd0046106c03f9186829f053c0e5420f8c6a1904834414f8c6a190483482bb0c7a19041078635029e0a7e273907a829f0e3431e86350c82184c1df80d70c8e053c7f782e100420a7a1dfc63d0c6a1904323814f1d660b8400f829fa602145c797420f8c7a190415d80050c6a415430c861320d2083c0a7c14f20f5083e1dd805b0aa20464040829f0f2a12c41648a8f15b244dc454815904be44a43758855227a26b41078f2e839718d43209046829f053c83e416d84564c041df816c800b00140e582bb8c8218d483841cb800a072c15d838d8c8218d482a42bb8c7a18d432082bb003641ec27383e30b2a41a215dc6410c6a41e20e5c0050163190431f863520c1001631f8635000a42c405880050c6a4322058c0050c7a18d486084652196403400890cd0162199485d8a7b211502c631a8465201a18f4865878f10b2201c84540058c6a001488280050c6a18fc873863d0c6a02c423290330022444a058d111029e43e453d90a8800b119431f8635039640ac86f8011221207041dd80b121e6001433288350c221dcc90a82ba816318d431f90df08ca40ac1dd80210f9e119431a902b0382004477680b11eca02fc02687f11321072e232863f0c7a18d40e5838d2031072e31a863d0396119481a801107810e3687481c1071a42521e0d115152a21fc87d43bfa57a1184998822b12e21de445643b590be03d21d5c94907f90e8679588391d5d08960c4817f069608921cfc039008a419a1cbc01908950e56133849120d50e3e13380190c090e1e25884b706f50ac601582b107e201547564385810241aa1bec4b106f7418c040906486bf3ccc0288eb686b30144208434d9d623cb40288cfe86973aac0288f26868b3ab40288f28867f0b141f0903e8127116c049433986723bfc0288e828673014c4e343379d121f34782433588ca025c8094331896e344215dc1c107760aec362431b8d52476c99b87370b960cda059c00b11121aa419b831b076e06ec50e8c9d01650c5e04b8ff684e31aa431a87410a6e1432058c02f01610816138855d11cd074610e8728839f2a3419392f083431b5c370419d8cca0d2a0bad33521a5009601281d10c6208140ce81a1039e05d20edc6ad03b50c260b282ae860f19947a142c1803e33fa0cdc2c103350c0e2b38cca85f3185406b42f786c61ab437c42f5872a1dbc34f419d804a0672173c5510261036e02a80da840f18b425c40db80b63a32058c0db26624af40b6859d0162117a0abc02502ae081a06dc461012501f620f82f501b614ec1cb83d500fa35e20f8d12f1edd02d60b2803303e2119c05a427b8c72209c1df883b084609ea172c409001621f41be409381260fea167c2cf23650b4e230817c85a3176c3d140938832024a167c56f02f90b2e76386651d7d07862fc81e084e710fc692419f805209cc17b819e8573234417c80f2855f02ec19c87e2855310241b342a782222d120b4c055062d054e439802f0eaa054c0b48578852f2e643a44295881205ca144c89d114e39d20cec205033909f601486e884df29ec85d4255896e06c2119c4b70909083e0178102840f18cc218820f04de49fc33f820703b5025e1d6809682cf059c95a4157886216b204bc097002228940014097944a025a096c38504a9028e1a78dd702ae0af4078409780560dbc8978233012e1244267803900560a24173812d00ca0fdc21488df07aa17c458e81130a4e028c181810701d62e549874233875a025c41083c900ca08cc8d48619099e236c01c86a90a6e24cc40883ce812f289404b422180561ba204bc2c5012d050e3c187e081df04cc08340d38d4e03d204bc0970286034c11081d910b6122426d802b052a0e641ea8535230e03bc13b827d1356079414b8306852b0dbc015912f06ee1c347a880191322154c20b40978442))))) (q (q (q (ReplayFast.packedGroup 6 0x8ac10880b90b0e03bc0878085026e05761838f3a826f02fc89e8ebe821f3cdc89e908681df079411580d102b23cdc05f8eba81bb0a840ac903e81730e6493d8159014b42ac332909c813b079432280b902b204dc07790550c8a02e4459813701de4184232864503ca08440f382c9077e08ac05c80d11166056409b8357053a0444077809d07a2075c06681950006006449283bb1066273c5178b6503220bb412f80dd174a246447788f1014a2124087815d0a1e27d45cd409d88ca000c00c886d1d664184797847d00a202fc04e907082b318ac20f818123ed04de0f2821108ca39840f383bf0456000c0e081a9107a45146e1826704be02e45928645172a044407781d702b216ac06e80310cf903761b9822b0d561a3c8d9836b026e03a4076800d11c603720acc195164a079c16481e51cc22e542f3800502b21aac347860b236613548d141598c520dcc33e91c304ba0b1a077c3bf022239840f382dd032a2c941b98357172a188435486350472090c3a180fb02fa196c32c89f508261c5c15a80ee817311941df8357053a39840f281e7059202e4332822b000608445ca8159038206a441e9145012e25fc17381750d5218d411c82430e8618dc244865882eb1194115800304563d744658ee482b311941df8357053a079405c8665045619140ac897f1d5d05660f28e6103ce0b241df822b08ca19141ae8357053a02e433280030032084402880bf022202741cf906720ba034e00c849d050e41ac1ca86b707da414204ec00b0f821e8c14388b11aca451412f809d152205641418103020e003426f8cde817307941158003003208447308645017205d41ae906f00b225fc75c849d08aa420421f80d306c905d600c8e61012226440e086671ec61fc4405897f1dd602fc0248521009902e600c81e50456079c16482111cc22e5406888b30782370c4c881c104ce06a441e9121228a05d405c85e707fe1b646e79229251902e605c83a921c905d63e0915902ea3b840288f5882eb22bc4438373075206640ba90d087833cd475c906500a20b141f0905a877f07945ca89aa838b18b40e243b9a0ee1994833438da0b626cc83243858566365a1bcc8e925522d821b2d0650cca41721aecf2b0cca3cd20dcc3bb037102f621f80590aa2270c2c886a5112a02f21a1c1e703d208044d54335812e177a199c44500130014004432786e6002c69183270ea641ec99a9078864f22cc83043199d72007c82d431186ca079a173c91d00610b6e1fd86710d390b4e1148621043208040e881e6859b27ac76e42bf81560fea068c7bf0b66034215dc0150e2a22f2068c42701a23572158d33706360a9e193821285434134332904280831194020429f85b6351a124d24b049109e612f828684df200c79942638c2e411212dc267011908fe81f833320ad08f6821833320d5082e31080472662159c16941c5838a082c13c41dd896212dc1c241b78d7a0f1c25541a7812206dc065c01108ca069c1ec80030456075442680cb0f524cdc1a1855103b9032e008846500060f6411581d5109a032c04b801108ca000c980897104060b243958936834f12540d341b7812e1d3c11e4091812206dc3328097047b1194008800307b20fa44b8822b00fe080c0ea8e9b109a08f41889016847b102400f855112b60a2c37b41b7847a02440d3c09708ca0f64008800304560754426805b12e2080c0db8621034e476c8a483b7086e3a7c805801f19f906de232902b201a3a840db81b110ea12c48ff9034847b024411e801108ca000c1ec822b26020754164884d0aa2233404b901103da403211ec09106ee0044232800307b225c411593010402080c0ea82c905be213402d8551119a07747528937081240d43ee855683bb08ac0ea8971092a001435c87a9137e07b4350866f086e11a448587d70af6137c2fc859b0102118a059c3eb09ce20742a540918166077404842398dc248a41214213848e1e7c99b41dd8cca11940ee8003042625c41159301003e01542048201206e155c99b83b7064e06f2109c00315463a9a048c0b301221194332901f004226443a4877f00aa3d645518ee08167024433280b3012e42da059c6650166016402a80971e9e2a8c76a40b38cca084c04b90d3219a025c3328465202608e48688019016508e63328465012e1bf48094213851a199443a8335003a025c4ce8ed483bb008415f824081230fa41b88465008a199404b820f01ea006401c800507324cd40488f4f047e4342048d3350cca0f8c7ba809103b9083e23281cb87d2000a048c0590122097c01087ab0ff21f043f7862106ee0f6400890ef1c1208f477c80bf0fb206c41bc81eb001a0a8a0c2c22b12e24c045b0802f24ba0b74126836305260a9a070c2cd04c6096a05cc097218d0016002809700f902c6875866521ad0236980881312e101f60c2807d000a186c109407d800a190403e82c50c6a41a203ec6410c6a18f4002807d01c202c419d80b9011a0a7c28b408d800a190431e861b011a0d8479940c3800a040403e40b9803a3aca046c641011a18d4797408d81c202c40c2807d011a139c30c82a10ec9023607080b109ce00140c2807d07b218641f580c3076e0a84115930112e2127c0ea82c911561c6440a919705ce056405c8805002a023205cc4010bee02e41f740c381c202c40c2807d09ce) (ReplayFast.packedGroup 6 0x4ac0688339047e0c9c13140c788ba01bc01886710d2e27d458e8113000a040c956869a8173077c1fd91b30ce20732055c12b006207940f3821d0b6a044408983230166108c1c980ab091a042a059c1e508ae0fea037c031025609241a380b302de02e4316830f03fa01bc1c29295020502e61b9875b000a32d401880410c06191409583391166000c15d80b92606031c306822504ce1c4c83140c780620104301864502560ce4459833f208102e6322812b008200c430183390576002c45883730eb6001465a800304c609241a380b302de492c29c8563261a462c24f80ef0962137c08a8107052603f407640b38ada332a037c2bd033500d601a821f045a0d8c148806e81431cbc33e409d800a22cc08581030a56143429b867108d901ce19c83e120c101be320815e806300c4275809d0062028405980e100de031c03981eb0032063c4179121035208440f482dd0fde080c5ca88b301723ce475e80bf026e425205cc8b303d600640c7882f224220cc10183731bca02e43e68f570cba4cd47a989eb1ea902e645983731dbe197499a82cd1db101ce063809d03d6028403780f705060064070818f1066080c059803100e622cc05c87cd1d91031e0188b25032a03bc059809d03d6028403780f7050602e400c80e1031e20cc1d48073105e44840d4821103d20b748948b95018e15cc58e40c78406001416d8437143a0edc0de87cd1d9d01ce01880e100de02740f580a10032063c4179121035208440f482c901ee0a0c418914501660dcc05c8f371bca3d3499a891d1e9501be04e81eb01420064070818f10661fec41787ef040600c41ec8645116601cc0638eb90cce419402880bf067a01bc44b83a9009a11dc2cb840e80e700c404e81eb0c8a02840598203003203840c7883311661fec08d83a9019a100420f81331e4e3aac0288072819b02740f580a1003203840c78833006219140598203105e22cc08d83a9164a06540778b95019a07a416e8219022a44a41fd83fd086e04e41d28a1d09be0edc08281bd04ae415208dcf2906b23ab2066c645016600c404e81eb0142080c00c80e1031e20cc45980cd058a04ca066c229013a077c5ca8031032a07ac050801901c2063c41787ef040602cc0fb80cd08ca191408d81d7026f14f40de411b939a1d8c3ac875f13aa275c4ec86750f1a046a099c133124a3ca405f8eac82673c9c05f8eaa81df27d415f40e1813a080c05980a1003200c4232864503d607040dd88b3032a037479790611d66038436c907101de07c443640ef80a20f82070c401083e0cf443687f9077621dc2c640dd8c421aa45ad866307f214cc13040c7813a07ac0508019031e20bc8908833006222cc05986451eb23cd41d481ab1e9e0a0c05cd1f7083e4c0c38a844f0aca0034055864f1912238c298404986f209345b04031806202740f58b95040607dc05080190022070457c8991163e20bc44387f1050644840d4821103d20de416e836300920b2c048828d1cf23ba404b811122fa3b2c3998ed6809302740fb8b95006202840e081eb15f220bc89081a9042207a416e8363053a080c1bc8831228a006458f80b9012e012205cc315002205e406380bf02ba085404886f31ec635540708840809302740fb8203006202840e081eb15f220bc89081a904220de406681e905ba006458f828313221fc40088b9508ca191408c8049009a04341db81bd03ae02e401b863f22fa040c19282530266275434d89d9136a19bc3ae814d13ad02e693d8091217602c61dd80b081431194050403188ca00c4050c0b3000500c600c8645013a07ac0508031040602cc1ae80dd1626199407781e905ba1f2412f8267210202e483e40ef84063ae405f8b95003207ac10889ab03be03bc0c781930376099c83e813f0e86420206ec0310c8a02cc1ae809d04062e54050801903d63abc05f80dd042226ac0ef80ef031e064c0dd826720d204fc3a1906a81df014441788331aca1fec36d40dd8c8a00c4059809d03ee2e5400c81eb03d20b2416e8363047a07a416e827720d202e610991db05621a9c8a140b3813a080c057c22b061100c605084650c8a006404e81eb015e080c0ea822b1d5e061c39a83a1080241a4018906b0d522f4a057c0a10c8a0274057807b86e221ac03d80f4815f02bc10181d5045608448308f2f07363aca057c621229200645ca820303aa08ac11481ed025e2c4c0de83b7015e3ca479680b31e6502be00c849d0d4a418a050c645013a410c1508b950406038c0ea82e11d52411410893010452015479280bf015e410421f80a1208e19840f68121209502be05f8645013a0dc443580af208e07ac07281bd207e0edc28d409d88ca2e543228e6103ca0efc1ab822b0006006404e80a50c421aa431a82390dc2090c3a1865b0cb216a420081bb056a0edc24487a701720a844c887f110f6013443280ee8173090c200801903ca084473088b3059e10dc05c80dd01de161a05cc01906fe26cc43d8991208102960f2822b000619140eb8b4301720ddc09b80a501a222cc1e8927b16ca05644c88f25017e3aa20acc87b075216340358ebc826f0ddc05280d1116603341e8927b139d02e600c81e5045603744c88887017204dc4598159210904de0ae810f010a0a5a077c1e5045603bc0ae80bf021e0214165410fa11e199484340b983ca)) (q (ReplayFast.packedGroup 6 0xc403880731d2a1c640e580531fd23fac26c8fe680e700d4016806f006218b40cf81fd03f226ac16b82df053e0bdc356903105e9012e322802d006a07d403783bb0f2e1f9c1ee8eaf1ba637540258f2a80e301bc01881890e321914016803503ea492c124811100e2016c039903f093a2acc82b86b51036030c13b89bd1c3901ce037803103121c64038805b0c8a00b401a81f5037201bc01881890e321914016803503ea01cc8208039006e0fa431f886b208a3c943d0904880e701c4037803103121c64322802d006a07d403d8ead00b61d3c0d8849d06f901c6037803103121c643a78645005a00d40fa8eaf1ba6375482888c72086014c450803f20ba0fa443583a120d500fe1dd879700961f9c2e0840b0b72112201ac645005a01bc018826b040605c456f82c9007e03cc03985031fd6414482e8071208625c47958057006a034c833407384d601c41018072807f080c135803f00e201ce0088971000501c656f8203004600c4038403f95be080c0118031007e01c62d9897112ba055469d403f807e006c56f82c902e2080c135864500de00c438c8971000601c47929041017a41141ba86bd25aa411a038c05b00361dec00581b51e6222243739062807f199456f82c904d61914016806f006200fc7f38f8d20b6016c81f877b20ae04bc82a403f8cca09ac0168091211e00447fb403583ba1c6a016c06f005a10b4214808d0166025c01a803f0c8a419a01fc03100de00d4079802b012e0234039802d086218ac1b786451d5e417400b80531132478483640358c8a00ac1b7912f005a10b4214808d0166025c018836f0c56001430f91e1007e00d401580730862100419c87ab232e01c47c78ead1e5215442c8873507de12c40f584371bae237c05086a90fa901c644c826f1f3100fe01a802b012e00b42168429011a02cc3a7807308621004315836f0062036c01f864520be376489791e10f6e1eac79690750fea465c05f843f0a2e1a9404f807107de13841de811e807f025c016842d0852023405984310c8a3ac201ac02b012e00b42168429011a02cc218862b0062005c01f81c3006a3ac201fc62b005a10c403980970032005c05c803100de02340638551007d02e675680b91d35031e38c8541017308b418f403f8056025c046802d08621004315836f0c8a44bc8f08e731d6e139c01f4035833e00d2059c55f09ea06da046c0970119028e03780310665023632280a3011902ae037803101e619947cd40a383fa18ac00381f90472081a046c06f005a10c4322809d06de10040188333005644bc1ae80bf00a6005c3db87350fea07ac038808d028a453407883b91646229204eceaf0cca3ae2046c08d00de191431580850a7e068411c408d80de19143158301060a1b84042d07d0cca41a2039c02d085210b431582230f960e2427b854c805b18ac475802d012e12c4037808d0c8a02147f583f700560064037836f00620ee4591912f00e61c7a046c02d09e50216332802d012e12c40378031066619147fa801907ee16441dc402d805612c404b8a19010a00b4002862b0c8a01bc018871901460584402852d011a0272051c05b06de001465a85490456000c00c859104c50276402826507a9023624784830ea100b61b7862b005a02740fe92a5029249fc12181da810b0dbc50c862b23c2025c037803101e60214016809d20ce055c8368eaf002e014c44c822f20b90216037836f1432001465a862b23c2025c25886451fd6419c836906b2086099c00c803100de0cec04682b9082204d2039c06f0062021415c40358c5a08b40398034813b18b401a8e45041a37fa039c1c524e9012e05f83bb0f82002c3cb80870fce1fbc43e840b081a110c02583810a3a0ab406a406f813a371c141812b01a209f415d800300de00c43228073056e0d0c10c82c906a2080492e82d3014a2a444288857109e4484416878706721d22039c031025602746e38073014601bc055845d2366257c68b8104815700c40378645025602746e38073014602ac13e88b306e627d407788e70656207c2cf85a10a1a02cc07693350526472a055c5f90be215f4195891f09f20a6c1a782b31b61028e18183b302de13d42914073858a028c0398303076501ce04e82830256034413e82bb000622cc01880731322090407b828903d6249456d87991e71028e04e80f9001a0b1409580d104fa0aec001806f006217e40f083ab1bae100425880731322090443d838305110276095809d001a1c54068827d0576000c4598031014626441208289124a0cdc3cc8a011ced028e095809d001a1c54068827d057622cc018864506721edc416807306060ecc05c81bb0156028a05cc00d0256034413e82bb000601bc018818f032207ac12f81e70c1e0bf408980e8814721b4389906080e704ac068827d057600c432283390f6e20b40068715000622cc05181eb031e06ec055807320a902ae1fc80dd079e46ca051c12b01a209f415d803100de191419c800d03ca079c055862104861b840e8842305fe044405186e51c3902ae095800d0e2a41c41939054813b04ac018809d03d20f2c1a1409d815607dc0f5812b01a209f415d8003116600c432283730592077c05c844f018e0ff429c83250206042c6b784df0a56238c1fc886f07aa027464493350256034406689910fb222bc24f8142819b) (q (ReplayFast.packedGroup 6 0x417400785b32302080c115897f017a04bc834400f805a12540028eaf017e41441dd8c9520da1acc1dd82a520d2003c31486b30e7604fc19081bb03a6021c13b80250f6a08ac18d40bf805a076408e83b7192a41b205ed06f092a2c8c016904301e60b5405e89150ed21e1442b839104be417405f830b20d902fe58a9068817b00b4079904320ba125445792d709be139c83686b3000a17a205cc053006902de30e861b065a1c9a04dc1ff0b66026a059c02d0761028e0168182813b00b459f4091805a089a046c02d0295020e016842480ef00b422c4067805a1dca01fc02d1051009601f802d1e5a020c795809f1e4e3c9403b8f35004a019c04684b71e5220a40a38f32804b00b403b8f35010212c4314803f1e5a027c79380831e56027401281cf0a72462c45591971abe2c62012c09d1e5e024479480771e6a0204258809f1e4e020c79580251ce62c4c2c183bb05c9027603b8f35010212c401f8f2d013e3c9c0418f2b032e0722048c0771e6a06fc79740779e4a027c79380831e5602441b8809d011a01dc57b80a28123020c795809f1e4e02440168f29007e3cb40418f2b0a9e3c9404f8f2706163ccc05984b1096e019c57b86b3005a153c11b878a816700b401f8f2d0106068c79540b182e22c4a055c00508e5020e3d780831e4d029619c8034814300b43c4409f805a028404f803f1e5a00ac1b7862b058a3cac3878eff23c2049c79a8b1307e1028e1da8002814306bc797409f9e663ca4797802b005a189401f870b1e590276360808d0e1a3c9a046c067007e3cb425b809d011a3cba04ec02d0a0239ca046cf25011a03d44fb8002811b019c0468f3506e20d0479740919ce600fc7968b13094101de016808d00ce00fc796854f012239cc589801f0812357c44588910fea45ec13f8ccf03d601dc0a282692315024604681fb00cd023601f8a951e59020e0168611010a3ca40418643003600fc7968ad7075e019a044c02d0c210216016823081073ccc459802d007e3cb43348f2880ff00b42ec407b805a1a02039c465000501c6016866c80cf119401686451e621a04001404b805a149201fc02d009600e4794803f000608841188f26807f00b402580391e5200fc79a80670d6e3c9479882670f1e21641c88eff0ae60ffc981843710023c9a033c06700960dd40388f2f0c42187c503836d067101c602587e9140e1f3c19c4067831200e47948067032e01be016806c80cf14fc797404b80de012c7938067007e0222037c02d1ce6005c7958b130df5012e0168f2b00723ca4308804b1ce62c4c160404b805a01bc30a80391e5200fc0338611110e012c77f83bb00362c3422c849b09be008c0a88401096212a492280830926168a037c02d007213747944067805a00e4794806700d717d426f813c80cf1adc3608375155e376c797404b9e4a00b4795803f1e6a0b542aa804b1e621adc26887e90c261bb2025c02d05aa15543bb84991222000c3d2876908021e149484043805a1af426e403f8c8a00b401c803d1e521af450c84dd1e4d00f62328011000500d601686fa8063413c1f48f26805b00fc025803d006a26440378031057200b423288bd0e9100fe025803d002200d40188072807b00c4037803d01e6119401a8e9d00a636bc01690091b66000c45e83e904564054157816b00861d3c46388a1007d010e001897104020b8c980403d8096119401a802d012200f4001802f07d225c411581eb00063fe47fb8e970776102428d923b136500f602584650146016c1d3804b0022024401a803d086e010c332802d00de0b2c08784c92131010e01680710096119400880a30cca00d445e80391322016c72a9108807b01c40258011005a00f41e880370c7e24f491384f70a0e0f5c2478354807b012c232864500e2075c4b881c10022199401a802d00de00f430981731bde010c335869d042206a441f887b219a02c418e40438c2637bc0e080110cca00b4037804307ba2e6c058807f087e3d3a021c1c100222ea414a90cc807b012c232864500e2075c0e08035006201ec341867f0182085c355803d008616bc0338ba916d2274c55c8bb7173a01ac23c82f30b2e1ef428f88e080cf0704008866507ba27445b38ab700ce3bd2021c07b0cfe1aac01a821700961194322807103ae0704008806f00620214305857f0226010c1ee83e7175d021603d803500621a0c060804b0f3a16940f282111356370c08892dc80f701c402580110122119401a802d00de01ec21a85a90cfa1ab4052407b8be61aac33e807b03c61a7434f863d0cad01ee01a804b08ca028c02d81c1005a22f410880b680e3119401a8645005a01bc31086a9048618dc818848923b62d6c366821d0586074a025c0350c8a00b4037803100e2027403d804b0cca3fd404f81eb011a18a404286a9048618dc81885f309121abc0be409f805a199482d840900de021404f835d07d208ac64c838c813f02fc14c408d8c8a00d4038806f005a021431082430dc218dc11c848919722d6a025c0310c8a00d4038806f00f6012c7f5407b8c5a067c0148b47029207f40fc823907a6128a025c071006a00c4025807392e24c041158201090e0aba025c18900e201bc322906f005a41440558035013a014c0fa835d0542112c02583590f4622c41b28857102e00dc23d839e80e300d4322802d00de) (ReplayFast.packedGroup 6 0x2ba493c84370692130c82c834b09ce07d4348408d8c8a02ac01e80dd00ca40fc03a8ea9003e02341b98acb0802038c9009048811b019401e903f00ea3aa400f8151001d01fe01e808d00ca191481f80dd00fe06fc03680ab00ea156c75480e3081209ec00740ab807a191405580dd0c42191401e91492089038e25b80f881bb00f432290470c8a00f4055c4eb007d00f66f4803c807f01d4606803e81330374036403f811a01940bf803f01c63ac40078de9004a2c4c21f80ff022a092c75b403f801e01940bf80e5007e1f4c036403f815602042588795011a019440d9053007e026439290588157020425880aa81cb003c02a806502fe02c60748fe6811b019407283710c8a01d404686b909760d0432192f90c3e01b40b984eb001e0e7c02a825520a9023607288b300ea0394322806506e2042465a806d001e03d4091808d08ca0692046c1f5096e02c4019808c816312dc0fa80b1051e04441b441238c8a01942328fe6821318fc072c64500ff01fc2328fe880ff01fc071905e80ff0194827874f01ca003c1c3807e81cb0194827919b1cc237a475681eb08fe0092055c4090199019604b815502b6286432280ab00ca4104072904680cb055404b815b021219142e2800f01ea418403a802b00ca048c0c68ead0f5a091c01286990a29042604b8155144a19140844155812e05520abc3610049055631586450b8a05540074135826a00920aac135075a00920a8c05501d1027e04f862b026903be07780c6827f002c09f414d85aa03ba0a5c00f0293015401a4111806e3ab203ac1110406469c0bb82ef23020c4c03a802f05662d12088c1490222052c16c85b306c5052e0888149247e25941b1414985ba059a0a3c05b162d04161dd81048287102403b413f912a02fa016c02d0651032e01680ca827b00b43284139805a09ca09bc02d02d104d60168244826700b4203412f805a1c3a094c02d0fd5049e01684ac824b00b426e4121805a049208fc02d0ae10476016849a823700b443140df805a037a08cc02d079903fe01680fe815300b40544115805a162a089c02d03e5043e016830c821700b46af4107805a19ca082c02d1929040e016876a81fb00b459040f9805a12fa07bc02d0ecd03be0168b0681db00b42f140e9805a2b82070c02d166503760168b2681b700b445c40d9805a447a069c02d0bad03360168446813300b404c40c7805a1e2a061c02d0eed02fe01683f2817b00b41fa4079805a1da2038c02d0e5501b6016806d004a01e4007807120e600e483180bd044e415a05ec02d00e241cc01c9063154a01b40128079048a003a038c02d00f2003c036802500b212540028071017a002c05f906301863e5c60690810a9e0c3c25640c3805a01e4007830f04e902fe0168079001e01b40128059017a002c444843f10ba278c054858b210241fc7cb853904a102f6038801b002e415c1ce8eb480e302fc0388eb5092a001405e90811fe24124036802523360e5c7cb40bf80e23ad424a8005017a420404d83471fe201e40078889116202fc12580d90e7101c67f8801d092a001405e908100f2003c036802500b2002c44480bf0d72092c0b0807120ad02fe0368025209201e4007907f01ea278c83140bd805a3fc403c800f00da00942a780bd20c6006401b84ac817b01e4007806d004a006442e406d805a0eb482b8aa31d6a01e4007801f00aa0fa40369062816b2a8c01240878a9e338c0ce407986da021c83980b500f23e5a05ac02d1d6a021c839803920c620dc82b8a010ce5021e1b68eb5058a415c00f88b320c641e424a83bb02da009402880870aae06ec20083f907f5023e016879080f320dc82b803908fa418a035c02d1001003e03c9067007241740079051104601e4833803920ba003c82890431d5e005c2328feb072a01aa03cc02d208611947f58079071e41aa03cc079011e03ca03cc07920a241a4061853e811f01e4828906908ca0dbc312885f20da1c440d98eaf092a023c82e8271038e0094028800b0241023e5ca86a905e2023c3a1882b03a501e62328feb00f241ac007905d017e02d40794079a0d2003c82e83710c460ddc097885f07d21aa401280bd0d0a3abc01b80790546114c0f587c30e9502d601b8371117e3abc05a802500a2028c0699068816b0dc401b88bf016902fe25b80bf0036410c01b8ad30896009427e8a111d5d030e821802d0186417430e8615019a3abc0118d1b004a015c063905101b61ae4385906c81b718740668eaf1a360094011906f01aa006406d40d585aa015c13c8352819b00b414240c38232030c06a906e8187410c01b80c30bb60b446cf80190199036e17c8fea8187187445f80c281ab03cc01690430d6a41ac06a838f1fd5035601682f9050a3aba069c1af20a103367f582f91d5d030e757805107d20092041c26700d700b4302406384ce012a021c02d0dfd003e01683bb0732010c83380c303e612dc007906a808700b41dd801b1baa374c02181f30f1e18444008459106a221c2c7846f074616e428888c52086226c035906b04ce2a4c0948063010501ae016806a818f028c061c0c31fd5010e7f58b4720d6010c83380c3805a0eec5a3906b0036132a060c02d0f1d010e021802d0d820eec00d8feb00520ec424d845909be12c420084a9101a4a4205fc63920d102f60b8800f968e)))) (q (q (ReplayFast.packedGroup 6 0x3c20480230d82000482f80a1226a0e0c258836706f50076000905f0046216c20084db0d820034007807f000e0dec7568fe90a9e015400e813e8047000482f800d001e01b40118ead00aa08cc04280290802015c031803d004e153c452927080c7000482f8f8f001a003c03680231d5a08cc042862b00aa00ac09940578046005c756402980463ab400b800d001e000482f802901a63e3a014c00d001e000482f806d00463ab4119808500ae00ac258805500c6398417081d5005204ec07580f1065e245a031c00d001e000482f80231d5a0154055802680af003400780231d5a0154000905f00ae021c01340578002417c006800f01c23e3c0118ead00aa39841708029028214e48c591bd017d00a60f581450fc9008e000905f001a01fa000c00d001e00e40118057092200a40008eac8053005c0144057804600e482780631d5a007c006800f00ae04240124063804600e4006800f00ea3e3c00084d1097a14e407280230072003400780010d6e410402b802500b2413c010808d0f4618a40a6837a80af008c01c930104564184029c6350ffe0f94023c2a7266d008e029804720aa008c02b862722920262011c0530a06011c7f38057004601b202bc053008e1b0455986b700a6011c1ba8ddb20a9014e006800f075a027a023c00d001e011c012930112e20b240f583bb0036030c060806b024a01dc08e8911106a0f6c35e86b70812012c0c9802700da1b2403c404b840607f474a4047801a024400740298296003600686450052011c459905e808f0034322827d005202b4083816d01a23ac400e834c8053191401480470bce3e2c322883704fa00a43e7817f1d52014c01c806f208100a6322875b004e20dc02580290d6e0d6c2f386290a72159c7c682d507661314077404b80ca1d6c044887b009607ac02b81e70d6e179c32482ff124e1bc2025c0650c8a012c031825f00da0d6c314856707661adc26286ef0a5212aa032c27d00a304ac001404780a2011c322904700ae1d6c01480c1106a09f4032914703761d6c18183f902f90196001820b1ffd015e1b9805725aa07ac03280570846079c064812c80af191413e875b004e01b401480511fde015c133904680cb01941fe405783d6015c12c86bb018e244c0f382c901ee0794044887b06da1d6c4b88303076608742fc86010a1e033c064928d0d0646cc1ff84010a721294253864910ca033403c834f124e0bf436187470b3227945688c530b7211c4892405783ce079448486090d1219f2028c61500ae1ff4028406587f60c440f240578ace086c8d940519b9e191441b827d06da05fc10280a480531914036883704fa3f9c1b6817f0047020c81f400d8c8a09f40118029004200341b988b3208204f4036808f209603ec8234029801a0b1481f400d8052003420083fb237e4a92014c00d00a208840144051801a006c0718b4700d900a600681890066413c0148373002609ac0448eab005e0d2c3b6402980520036011800d058a12540b6802511660dcc02b805100ea0d2c1a289eb011e01b475980fb06bd015e011800d058a02a401a4023892a053a006c07d092a05b401288b3001a3e3c02b80a2801b27ac0368373011e00347cc80fb1f29003624a816d004a008402b89c30f4618342e1825f0962008c032802701aa00342ed4023892a05b401280230f8a03540138745022e026a03ec2c511663e3403e904e810b049c827402d80ea3ac2013c02720b600b40078085005a003c0b880b520c9021675c805501d100b60428eb9005a00940288122805b021475c8e19005a416a042c08502e24192042c027010a416a074c377063203a2097c07502a504b631086e08233119419a410f88ca2132045c08b0005037e32281c68173062401940b580360eec05a81431d7102d600d83bb016a4604101822b004a037c200824320f902d621f80b4804f41f409780b9021e41dc7cd800f0c4a009c2a3802b0231009e01380d70b6e0462087c03920ca02e40078625021e07bc01240b9825e02e483b80c1025a3e6c75c854709f502e60978625092a02e48c68421103e0eaa05cc12f1f363ae42a380b8825f01d4097800f0a8e052475c412f825e09b4832412f80ea3ae41b780890ac2055a016c01f005a003c074805102560092039c02101a500ce0398cd70052049c039812f001e335c0118e9500663fbc31c8136825f01cc4908fee824f22cc018c00f0072414c01b903f00620e2c7f341238a8e00d2090c465202d04465a080a082131dfc04440ff80b6048207cc0751d5503d601280ff20b210fc054805907b2212c08a824b20b502a603a817e80fb01f400780a9004a25c4101817f025102a67f38019015101f67f3849500fa05b401280d100ae05fc24e865500da0ebc82c403181ea190c1ec8019031200e41cc8031024e092c140404580720114822409983fa18b43708239069e0bfc1a1407f81ba003c03a8f8f0aa201fc04c904e81bb0374072c1fb1fd1037603a80e51f1d01fe411905f00fe0b1406e800e81cb1f3c007811b209e0376013862b025d02ae005889503390006036904104d63fa4046800100b2096c794408da082208c3b8904e80ff01d47c7406586ee07d401e803f00da03a401e8339028e1074007403f81d20ce40a38331001d00f603280dd0c4200f4055807f011a191401f837313e2) (q (ReplayFast.packedGroup 5 0x482004c00500021194004901f034e010480a400988ca3a6c00f8009055240541b9901901f604f480d40098002119400781a70012000c74d901f081217fc02a84df033a037c01788910bb63df2004c001001e069c01080c30112465c3bf801300123d640088e76802743c476f80118a9e042a004c0070002030c8cb800f034e002c03882c900123b84085812f1eb5002604488af001e002c8a782d509be037c004400f800e002c00084651dae046486d90150022437404480710f9a0b2416a8f51025e03ca005c465001500362328005200d002600384650011001e00280070002003c00980cb08ca000c980822b24ba003421b801791d2121c05d400d8112224c000801308ca000c0078007019600344b8822b07b20dd404b901305d6346c024810e802700340008465062d00360038465001e000c115930100a60ddc00688bd07762cec03b400f88ca000c1ba8d1b007200042328e9b012e22f404480e7000d00362328aa30005001e2328007001700140284007800a119400193010456014c811400580f600063228465000e00040098005001a003c00b80250006006428b8025087e016400180190016212c08a887d004e125c08082e901e9005e003801582ca08ac8c082ae800f005400c8017000e140c00180a71d29001e00981fb000e07d200ac013001a003c01a805b028e07ec19940018026000400a801d004607ec7584023803e001c829401d802a00040bd40138026000423280ad0032004c00ac00108ca02b4006800f011203044048f93047600b2009c015002601b400e800d001e000c7bb897100463f9c1b781ad0251008e006800f0aa20a2c025401d802a01b400e862d01ae00a47c68e83003e008a014c00d001e154400281fd12e204e40124023807e3e3200ec0050c66003400781fd12e204d200ac01d00260054512805d015e000a00ec00d001e005402a801308ca02a40584015802601b400a80f9144a00f40344015801a003c0258e61152a009a009c01903120034007801302520cca009c03d00da0624002800d001e009c2a78013027204a40128333002a047c01782ab01f1005621b822b11d1004e25b918905d1001600e8037003a004c0068023000a181c00a80310236003a00ac00d001e008c00286070052007401580fe802700741558032800b001401e8026800b0034007801d00520fa40128001000a0dc400980150fa100a6006800f0046011400e4023803a289405c401d8046000482f800d001e00748278029081203747564029801a003c0148f8f0002417c00e904f0046015c75681fb00e63fa202bd05f02c6036a014c01d209e01d4756801f001a) (ReplayFast.packedGroup 4 0x8ac0358437000e1194007401180d6019c1dd8001001a004402188650b1e11bc0e0801b22521fbc89083a30e66013c026871d0356137c28885b9021a08d41418013007601840514013800e44ec6ac40118776044c003800d08ca000c1158209000e1194001822b001a053c81083bb00aa102406c8437001f476c815400d8776006c08e8001001a070425a84b309620eec00d80b30112030403b806b0222138c3f88749106a1f7c200843708de37341ef825f009e01348a383fb021a018402f87c51a4100360038465000605b4007809d021e0614006400f88ca000c00a8007001a12dc232800302da4094359800f12e24c0417d822b1bfa2a2c811801723721cec1718437165202da007c00708ca000c4b8930105f608ac0b6800d096e12c44df82e105be093c0878363013a40943ed9022801b001c008810500021194001816d204e08ac980800f096e12c404e800d1f0e069c04a4011820a12d425983bb003600043ba81c101660224060807700d6138c3f888350fbe11bc6e680ed01fa01348a38e5100bd003e082800508ca40d2006c46520021194001822b2602020402340098002025c003800f001a002400880050112119480a801b00ea062c7be401186e6002468d8465000a000a004c00d001200142328ff880130024003800f800a))) (q (ReplayFast.packedGroup 2 0x404b8007001d000e0028001012e1194004800d1ef611940c280028013001c006800108ca025c002800320163dec8088ff700ea004480481a72026153c1078009136e2332008c007001a00042328ff72016000c53d80930011003e232800d000a402a006c00d0012119400281ca801b119400680110006) (q (ReplayFast.packedGroup 1 0x1c04488af1126030440c808b0006069c02d855101b602f447a8a8f202611bc2c785b90a220b542f68103018a04c2004c00d000211940028316800f) (ReplayFast.packedGroup 0 0x1012e002c002800d08ca4024006800108ca00146d28da30012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37333 : (runProg 6 (evenMask 217) (s37333,get4 s37333 0) p37333).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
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
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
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
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2787 := (m.sepC 54 (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4129 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 44] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [28, 37] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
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
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [63] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 51] [15] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 51] [63] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 57] [63] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [63] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 40] [63] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6297 := (m.poolC false [12, 18] [15] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6299 := (m.poolC false [12, 18] [63] 0 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6337 := (m.poolC false [12, 57] [15] 0 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6339 := (m.poolC false [12, 57] [63] 0 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 36] [63] 0 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6375 := (m.poolC false [17, 40] [63] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6419 := (m.poolC false [18, 36] [63] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6423 := (m.poolC false [18, 40] [63] 0 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6499 := (m.poolC false [24, 34] [63] 0 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6545 := (m.poolC false [33, 51] [15] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 51] [63] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6605 := (m.poolC false [36, 51] [15] 0 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 51] [63] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6617 := (m.poolC false [36, 57] [15] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 57] [63] 0 0 (by decide))
  have Z6621 := (m.poolC false [36, 58] [15] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 58] [63] 0 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6663 := (m.poolC false [51, 57] [63] 0 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6701 := (m.poolC false [57, 58] [15] 0 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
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
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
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
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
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
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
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
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  intro h3 h4 h9 h50 h51 h52 h57 h68 h69 h74 h75 h85 h89 h117 h118 h119
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u75 (R u74 (R u65 Z434 65) 74) 75)
  have u10 := (R u74 Z459 74)
  have u11 := (R u75 Z512 75)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u55 := (R u119 Z2787 119)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s37333 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3385,(R Z7519 u89 89),(R u1 Z4 1)⟩,⟨(R u118 (R u85 Z1130 85) 118),Z4869,(R u118 (R u85 Z1130 85) 118),(R u118 (R u85 Z1130 85) 118)⟩,⟨Z1924,Z5498,Z1924,Z1924⟩,⟨(R u112 Z2481 112),(R Z6532 u89 89),(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨(R Z294 u69 69),Z3644,Z7631,(R Z294 u69 69)⟩,⟨(R Z1355 u89 89),Z5013,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u112 Z2058 112),Z5697,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u118 (R Z2784 u117 117) 118),Z6932,(R u118 (R Z2784 u117 117) 118),(R u118 (R Z2784 u117 117) 118)⟩⟩,⟨⟨(R u75 Z558 75),Z3857,Z7816,(R u75 Z558 75)⟩,⟨(R u96 Z1556 96),Z5173,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u75 Z2230 75),(R Z5930 u52 52),(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨(R (R Z3021 u51 51) u57 57),(R Z7071 u89 89),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4480,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R Z1736 u50 50),Z5344,(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨Z2346,Z6318,Z2346,Z2346⟩,⟨(R Z3156 u117 117),Z7404,(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3456,Z7539,(R u1 Z45 1)⟩,⟨(R u85 Z1185 85),Z4926,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨Z1957,Z5576,Z1957,Z1957⟩,⟨(R u118 (R u113 Z2549 113) 118),Z6569,(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩⟩,⟨⟨(R Z323 u3 3),Z3682,(R Z7710 u89 89),(R Z323 u3 3)⟩,⟨(R u32 Z1418 32),Z5063,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2110,Z5729,Z2110,Z2110⟩,⟨(R u119 (R Z2839 u117 117) 119),(R Z6953 u52 52),(R u119 (R Z2839 u117 117) 119),(R u119 (R Z2839 u117 117) 119)⟩⟩,⟨⟨Z627,Z3878,Z627,Z627⟩,⟨(R u96 Z1599 96),Z5225,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2260 48),Z6071,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3046,Z7093,Z3046,Z3046⟩⟩,⟨⟨(R Z934 u81 81),Z4729,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R (R Z1788 u3 3) u51 51),Z5376,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R u112 Z2378 112),(R Z6359 u89 89),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3211,(R Z7436 u89 89),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3506,(R Z7579 u89 89),(R u4 Z158 4)⟩,⟨(R u32 Z1221 32),Z4956,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1992,Z5616,Z1992,Z1992⟩,⟨(R u119 (R u113 Z2614 113) 119),Z6604,(R u119 (R u113 Z2614 113) 119),(R u119 (R u113 Z2614 113) 119)⟩⟩,⟨⟨Z357,Z3756,(R Z7748 u52 52),Z357⟩,⟨(R u96 Z1456 96),Z5092,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R Z2162 u10 10),Z5785,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z2946,(R Z6985 u89 89),Z2946,Z2946⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z4019,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u32 Z1638 32),Z5267,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨Z2305,Z6116,Z2305,Z2305⟩,⟨Z3092,(R Z7126 u89 89),Z3092,Z3092⟩⟩,⟨⟨(R u4 Z992 4),Z4767,(R u4 Z992 4),(R u4 Z992 4)⟩,⟨Z1846,Z5403,Z1846,Z1846⟩,⟨(R u48 Z2410 48),Z6393,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7458,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨Z251,Z3596,(R Z7599 u52 52),Z251⟩,⟨Z1309,Z4981,Z1309,Z1309⟩,⟨(R u119 Z2019 119),Z5654,(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨Z2679,(R Z6664 u52 52),Z2679,Z2679⟩⟩,⟨⟨(R u74 Z502 74),Z3806,Z7779,(R u74 Z502 74)⟩,⟨(R u85 Z1512 85),Z5138,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨Z2197,Z5842,Z2197,Z2197⟩,⟨Z2989,Z7008,Z2989,Z2989⟩⟩,⟨⟨Z748,Z4199,Z748,Z748⟩,⟨(R u96 Z1657 96),Z5311,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2328,Z6160,Z2328,Z2328⟩,⟨Z3121,Z7150,Z3121,Z3121⟩⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z4828,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨Z1879,Z5454,Z1879,Z1879⟩,⟨(R u48 Z2462 48),Z6440,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3331,Z7487,Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3397,Z7523,(R u1 Z14 1)⟩,⟨(R u118 Z1137 118),Z4893,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨Z1931,Z5511,Z1931,Z1931⟩,⟨(R u112 Z2485 112),Z6542,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨(R Z298 u69 69),Z3651,(R Z7690 u89 89),(R Z298 u69 69)⟩,⟨Z1371,Z5020,Z1371,Z1371⟩,⟨(R u112 Z2067 112),Z5705,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u119 Z2820 119),Z6937,(R u119 Z2820 119),(R u119 Z2820 119)⟩⟩,⟨⟨(R u75 (R Z562 u73 73) 75),Z3863,(R Z7822 u52 52),(R u75 (R Z562 u73 73) 75)⟩,⟨(R u96 Z1560 96),Z5185,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u75 Z2234 75),Z6032,(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨Z3028,(R Z7076 u52 52),Z3028,Z3028⟩⟩,⟨⟨Z883,Z4535,Z883,Z883⟩,⟨Z1751,Z5351,Z1751,Z1751⟩,⟨(R u48 Z2350 48),(R Z6326 u52 52),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3165,Z7410,Z3165,Z3165⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3465,Z7545,(R u74 (R u65 Z69 65) 74)⟩,⟨(R u119 (R u85 Z1189 85) 119),Z4938,(R u119 (R u85 Z1189 85) 119),(R u119 (R u85 Z1189 85) 119)⟩,⟨(R u118 Z1962 118),Z5588,(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨(R u118 (R u113 Z2553 113) 118),Z6574,(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩⟩,⟨⟨Z333,Z3699,(R (R Z7720 u52 52) u89 89),Z333⟩,⟨(R u32 Z1425 32),Z5068,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R Z2131 u73 73),Z5742,(R Z2131 u73 73),(R Z2131 u73 73)⟩,⟨(R u119 (R u118 Z2867 118) 119),(R Z6960 u89 89),(R u119 (R u118 Z2867 118) 119),(R u119 (R u118 Z2867 118) 119)⟩⟩,⟨⟨Z634,Z3885,Z634,Z634⟩,⟨(R u96 Z1603 96),Z5248,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2274 112),(R Z6078 u52 52),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3050,Z7098,Z3050,Z3050⟩⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z4741,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨Z1798,Z5382,Z1798,Z1798⟩,⟨(R u112 Z2388 112),Z6366,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨(R u119 Z3248 119),(R Z7442 u89 89),(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩⟩,⟨⟨⟨(R u4 (R Z162 u3 3) 4),Z3534,(R Z7585 u89 89),(R u4 (R Z162 u3 3) 4)⟩,⟨(R u96 Z1236 96),Z4960,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R Z2001 u55 55),Z5629,(R Z2001 u55 55),(R Z2001 u55 55)⟩,⟨Z2664,(R Z6608 u52 52),Z2664,Z2664⟩⟩,⟨⟨(R u4 Z372 4),Z3761,(R Z7756 u52 52),(R u4 Z372 4)⟩,⟨Z1466,Z5105,Z1466,Z1466⟩,⟨Z2167,Z5797,Z2167,Z2167⟩,⟨Z2965,Z6992,Z2965,Z2965⟩⟩,⟨⟨(R Z692 u10 10),Z4032,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u96 Z1645 96),Z5276,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2309,Z6130,Z2309,Z2309⟩,⟨Z3101,(R Z7131 u52 52),Z3101,Z3101⟩⟩,⟨⟨Z1019,Z4776,Z1019,Z1019⟩,⟨Z1856,Z5416,Z1856,Z1856⟩,⟨(R u112 Z2430 112),(R Z6406 u89 89),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3317,(R Z7462 u52 52),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z262,Z3616,(R Z7606 u52 52),Z262⟩,⟨Z1322,Z4985,Z1322,Z1322⟩,⟨(R u119 Z2023 119),Z5661,(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨(R u118 Z2771 118),Z6704,(R u118 Z2771 118),(R u118 Z2771 118)⟩⟩,⟨⟨(R u74 (R Z506 u73 73) 74),Z3828,(R Z7785 u52 52),(R u74 (R Z506 u73 73) 74)⟩,⟨(R u32 Z1522 32),Z5143,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2206,Z5852,Z2206,Z2206⟩,⟨Z2993,Z7014,Z2993,Z2993⟩⟩,⟨⟨Z765,Z4223,Z765,Z765⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5319,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2333,Z6294,Z2333,Z2333⟩,⟨(R Z3130 u57 57),Z7156,(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z4839,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨Z1887,Z5464,Z1887,Z1887⟩,⟨(R u48 Z2468 48),(R Z6498 u89 89),(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3339,Z7492,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3437,Z7529,(R u65 Z27 65)⟩,⟨Z1148,Z4904,Z1148,Z1148⟩,⟨Z1946,Z5537,Z1946,Z1946⟩,⟨(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R Z6547 u52 52),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57)⟩⟩,⟨⟨Z308,Z3666,(R Z7697 u89 89),Z308⟩,⟨(R u75 Z1394 75),Z5053,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨(R u112 Z2074 112),Z5712,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u119 Z2830 119),Z6943,(R u119 Z2830 119),(R u119 Z2830 119)⟩⟩,⟨⟨(R u75 (R u74 Z594 74) 75),Z3869,(R Z7840 u52 52),(R u75 (R u74 Z594 74) 75)⟩,⟨(R u32 Z1575 32),Z5192,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2243 48),Z6048,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3032,Z7082,Z3032,Z3032⟩⟩,⟨⟨(R Z907 u50 50),Z4596,(R Z907 u50 50),(R Z907 u50 50)⟩,⟨Z1760,Z5356,Z1760,Z1760⟩,⟨(R u48 Z2360 48),Z6339,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R Z3182 u54 54),Z7415,(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3493,Z7551,(R u65 Z126 65)⟩,⟨(R u32 Z1203 32),Z4943,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u118 Z1969 118),Z5598,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R u113 Z2557 113),Z6592,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z346,Z3706,(R Z7735 u52 52),Z346⟩,⟨(R u32 Z1432 32),Z5072,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2136,Z5746,Z2136,Z2136⟩,⟨(R u118 Z2879 118),Z6964,(R u118 Z2879 118),(R u118 Z2879 118)⟩⟩,⟨⟨(R Z644 u9 9),Z3983,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u96 Z1607 96),Z5258,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2281 112),Z6091,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3068,Z7104,Z3068,Z3068⟩⟩,⟨⟨Z968,Z4750,Z968,Z968⟩,⟨Z1814,Z5389,Z1814,Z1814⟩,⟨(R u48 Z2402 48),Z6370,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨(R u119 Z3254 119),Z7446,(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3555,Z7589,(R u1 Z195 1)⟩,⟨(R u96 Z1245 96),Z4968,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2007,Z5638,Z2007,Z2007⟩,⟨Z2671,Z6623,Z2671,Z2671⟩⟩,⟨⟨(R Z404 u68 68),Z3765,Z7767,(R Z404 u68 68)⟩,⟨Z1478,Z5124,Z1478,Z1478⟩,⟨(R u74 Z2172 74),Z5820,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨(R (R Z2971 u50 50) u57 57),Z6998,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R u74 Z702 74),Z4129,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u96 Z1649 96),Z5293,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2313,Z6136,Z2313,Z2313⟩,⟨Z3107,Z7137,Z3107,Z3107⟩⟩,⟨⟨Z1030,Z4790,Z1030,Z1030⟩,⟨(R Z1867 u68 68),Z5442,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R u112 Z2434 112),Z6416,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3321,(R Z7468 u52 52),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z269,Z3620,(R Z7612 u52 52),Z269⟩,⟨(R Z1333 u10 10),Z4996,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u48 Z2035 48),Z5667,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u118 Z2776 118),Z6887,(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨(R u74 (R Z510 u73 73) 74),Z3832,Z7796,(R u74 (R Z510 u73 73) 74)⟩,⟨(R u32 Z1532 32),Z5147,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2217,Z5865,Z2217,Z2217⟩,⟨Z2997,(R Z7024 u52 52),Z2997,Z2997⟩⟩,⟨⟨Z777,Z4333,Z777,Z777⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5330,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2338,Z6299,Z2338,Z2338⟩,⟨Z3137,(R Z7162 u52 52),Z3137,Z3137⟩⟩,⟨⟨(R Z1121 u54 54),Z4851,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨Z1894,Z5468,Z1894,Z1894⟩,⟨(R u112 Z2473 112),(R Z6506 u89 89),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3357,Z7498,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3449,(R Z7533 u52 52),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u85 Z1175 85),Z4911,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u118 Z1953 118),Z5550,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨(R u113 Z2512 113),Z6562,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z316,Z3672,(R Z7704 u89 89),Z316⟩,⟨(R u75 Z1406 75),Z5058,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨(R Z2105 u9 9),Z5720,(R Z2105 u9 9),(R Z2105 u9 9)⟩,⟨(R u119 (R Z2834 u117 117) 119),Z6949,(R u119 (R Z2834 u117 117) 119),(R u119 (R Z2834 u117 117) 119)⟩⟩,⟨⟨Z618,Z3874,Z618,Z618⟩,⟨(R u32 Z1579 32),Z5210,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2253 48),Z6062,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3038,Z7087,Z3038,Z3038⟩⟩,⟨⟨Z927,Z4627,Z927,Z927⟩,⟨Z1765,Z5368,Z1765,Z1765⟩,⟨(R u48 Z2364 48),Z6350,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u118 Z3201 118),Z7421,(R u118 Z3201 118),(R u118 Z3201 118)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3500,Z7564,(R u65 Z130 65)⟩,⟨(R u32 Z1215 32),Z4951,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1978,Z5608,Z1978,Z1978⟩,⟨(R u113 Z2604 113),Z6600,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z350 u69 69),Z3719,Z7741,(R Z350 u69 69)⟩,⟨(R u96 Z1446 96),Z5080,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2150,Z5762,Z2150,Z2150⟩,⟨(R u113 Z2930 113),Z6970,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z660,Z4007,Z660,Z660⟩,⟨(R u32 Z1628 32),Z5263,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2295,Z6100,Z2295,Z2295⟩,⟨(R Z3078 u52 52),(R Z7119 u89 89),(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨(R Z988 u81 81),Z4757,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1820,Z5396,Z1820,Z1820⟩,⟨(R u48 Z2406 48),(R Z6377 u52 52),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7452,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3561,Z7595,(R u1 Z207 1)⟩,⟨(R (R Z1278 u9 9) u57 57),Z4972,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨(R u119 Z2015 119),Z5649,(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨Z2675,Z6650,Z2675,Z2675⟩⟩,⟨⟨(R u74 Z498 74),Z3773,Z7773,(R u74 Z498 74)⟩,⟨(R u85 Z1500 85),Z5134,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨(R u74 Z2181 74),Z5834,(R u74 Z2181 74),(R u74 Z2181 74)⟩,⟨Z2982,Z7002,Z2982,Z2982⟩⟩,⟨⟨Z724,Z4148,Z724,Z724⟩,⟨(R u96 Z1653 96),Z5304,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2318,Z6143,Z2318,Z2318⟩,⟨Z3114,Z7144,Z3114,Z3114⟩⟩,⟨⟨(R Z1039 u68 68),Z4798,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨Z1871,Z5447,Z1871,Z1871⟩,⟨(R u48 Z2456 48),Z6423,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3325,(R Z7476 u52 52),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z287,Z3637,(R Z7620 u52 52),Z287⟩,⟨(R u74 Z1350 74),Z5006,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u48 Z2045 48),Z5684,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u118 Z2780 118),Z6893,(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨(R u75 Z546 75),Z3852,(R Z7805 u52 52),(R u75 Z546 75)⟩,⟨(R u96 Z1546 96),Z5156,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u75 Z2225 75),Z5871,(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨Z3006,Z7035,Z3006,Z3006⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4399,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1723,Z5334,Z1723,Z1723⟩,⟨Z2342,Z6310,Z2342,Z2342⟩,⟨Z3147,(R Z7400 u89 89),Z3147,Z3147⟩⟩,⟨⟨(R u85 Z1126 85),Z4861,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R Z1919 u69 69),Z5480,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u112 Z2477 112),(R Z6525 u89 89),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3375,(R Z7513 u89 89),Z3375,Z3375⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3390,(R Z7520 u89 89),(R u1 Z6 1)⟩,⟨(R u118 (R u85 Z1131 85) 118),Z4878,(R u118 (R u85 Z1131 85) 118),(R u118 (R u85 Z1131 85) 118)⟩,⟨Z1925,Z5502,Z1925,Z1925⟩,⟨(R u112 Z2482 112),Z6533,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨(R Z295 u69 69),Z3645,Z7632,(R Z295 u69 69)⟩,⟨Z1360,Z5014,Z1360,Z1360⟩,⟨(R u112 Z2061 112),Z5700,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u118 (R Z2785 u117 117) 118),Z6933,(R u118 (R Z2785 u117 117) 118),(R u118 (R Z2785 u117 117) 118)⟩⟩,⟨⟨(R u75 (R Z559 u73 73) 75),Z3859,Z7817,(R u75 (R Z559 u73 73) 75)⟩,⟨(R u96 Z1557 96),Z5177,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u75 Z2231 75),Z5942,(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨(R (R Z3023 u51 51) u57 57),Z7072,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4496,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1737 u50 50),Z5345,(R Z1737 u50 50),(R Z1737 u50 50)⟩,⟨Z2347,Z6320,Z2347,Z2347⟩,⟨(R Z3157 u117 117),(R Z7405 u52 52),(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3458,(R Z7540 u52 52),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u85 Z1186 85),Z4927,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u118 Z1958 118),Z5583,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u113 Z2550 113),Z6570,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z326 u3 3),Z3684,(R (R Z7712 u52 52) u89 89),(R Z326 u3 3)⟩,⟨(R u32 Z1419 32),Z5064,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2112,Z5733,Z2112,Z2112⟩,⟨(R (R Z2864 u54 54) u55 55),Z6956,(R (R Z2864 u54 54) u55 55),(R (R Z2864 u54 54) u55 55)⟩⟩,⟨⟨Z628,Z3879,Z628,Z628⟩,⟨(R u96 Z1600 96),Z5230,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2261 48),Z6074,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3047,Z7094,Z3047,Z3047⟩⟩,⟨⟨Z936,Z4731,Z936,Z936⟩,⟨(R (R Z1789 u3 3) u51 51),Z5377,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R u112 Z2385 112),Z6361,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3234,(R Z7437 u89 89),Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u4 Z159 4),Z3528,(R Z7580 u89 89),(R u4 Z159 4)⟩,⟨(R u96 Z1229 96),Z4957,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z1995,Z5619,Z1995,Z1995⟩,⟨(R u113 Z2615 113),(R Z6605 u52 52),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u4 Z359 4),Z3758,Z7751,(R u4 Z359 4)⟩,⟨(R u96 Z1457 96),Z5097,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2164,Z5787,Z2164,Z2164⟩,⟨Z2958,(R (R Z6986 u52 52) u89 89),Z2958,Z2958⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z4023,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u32 Z1642 32),Z5269,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2306,Z6118,Z2306,Z2306⟩,⟨Z3093,(R Z7127 u89 89),Z3093,Z3093⟩⟩,⟨⟨(R u4 Z995 4),Z4772,(R u4 Z995 4),(R u4 Z995 4)⟩,⟨Z1847,Z5407,Z1847,Z1847⟩,⟨(R u48 Z2411 48),Z6396,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7459,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨Z257,Z3613,Z7602,Z257⟩,⟨Z1312,Z4982,Z1312,Z1312⟩,⟨(R u119 Z2020 119),Z5656,(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨Z2680,(R Z6668 u52 52),Z2680,Z2680⟩⟩,⟨⟨(R u74 Z503 74),Z3823,Z7780,(R u74 Z503 74)⟩,⟨(R Z1515 u89 89),Z5139,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨Z2200,Z5846,Z2200,Z2200⟩,⟨Z2990,Z7009,Z2990,Z2990⟩⟩,⟨⟨(R Z749 u11 11),Z4208,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R u96 Z1658 96),Z5312,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2329,Z6162,Z2329,Z2329⟩,⟨Z3125,Z7151,Z3125,Z3125⟩⟩,⟨⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z4833,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨Z1880,Z5455,Z1880,Z1880⟩,⟨(R u48 Z2464 48),Z6444,(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3333,Z7488,Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u9 9),Z3432,Z7524,(R (R (R u1 Z18 1) u3 3) u9 9)⟩,⟨Z1138,Z4900,Z1138,Z1138⟩,⟨Z1937,Z5526,Z1937,Z1937⟩,⟨(R u112 Z2487 112),Z6543,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z300,Z3661,(R (R Z7691 u52 52) u89 89),Z300⟩,⟨Z1373,Z5022,Z1373,Z1373⟩,⟨(R u112 Z2070 112),Z5706,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u119 Z2821 119),Z6938,(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨(R u75 (R Z564 u73 73) 75),Z3864,Z7830,(R u75 (R Z564 u73 73) 75)⟩,⟨(R u96 Z1561 96),Z5186,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u75 Z2235 75),Z6042,(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨Z3029,Z7079,Z3029,Z3029⟩⟩,⟨⟨Z894,Z4536,Z894,Z894⟩,⟨Z1755,Z5352,Z1755,Z1755⟩,⟨(R u48 Z2351 48),(R Z6328 u52 52),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R Z3179 u54 54),(R Z7412 u89 89),(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3467,(R Z7546 u52 52),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u119 (R u85 Z1190 85) 119),Z4939,(R u119 (R u85 Z1190 85) 119),(R u119 (R u85 Z1190 85) 119)⟩,⟨(R u118 Z1966 118),Z5589,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R u118 (R u113 Z2554 113) 118),Z6576,(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩⟩,⟨⟨Z336,Z3701,(R (R Z7722 u52 52) u89 89),Z336⟩,⟨(R u32 Z1426 32),Z5069,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R Z2133 u73 73),Z5743,(R Z2133 u73 73),(R Z2133 u73 73)⟩,⟨(R u119 (R u118 Z2869 118) 119),Z6961,(R u119 (R u118 Z2869 118) 119),(R u119 (R u118 Z2869 118) 119)⟩⟩,⟨⟨Z638,Z3886,Z638,Z638⟩,⟨(R u96 Z1604 96),Z5249,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2275 112),(R Z6079 u52 52),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3051,Z7099,Z3051,Z3051⟩⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z4743,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨Z1799,Z5383,Z1799,Z1799⟩,⟨(R u112 Z2389 112),Z6367,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3250,(R Z7443 u89 89),Z3250,Z3250⟩⟩⟩,⟨⟨⟨(R u4 (R Z163 u3 3) 4),Z3536,(R Z7586 u89 89),(R u4 (R Z163 u3 3) 4)⟩,⟨(R u96 Z1238 96),Z4965,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R Z2002 u55 55),Z5630,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨Z2665,Z6617,Z2665,Z2665⟩⟩,⟨⟨Z377,Z3762,(R Z7757 u52 52),Z377⟩,⟨Z1472,Z5110,Z1472,Z1472⟩,⟨(R u74 Z2169 74),Z5799,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨(R (R Z2967 u50 50) u57 57),Z6993,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨(R Z693 u10 10),Z4075,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨(R u96 Z1646 96),Z5278,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2310,Z6132,Z2310,Z2310⟩,⟨Z3103,Z7134,Z3103,Z3103⟩⟩,⟨⟨Z1022,Z4779,Z1022,Z1022⟩,⟨Z1858,Z5417,Z1858,Z1858⟩,⟨(R u112 Z2431 112),(R Z6408 u89 89),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3318,Z7465,Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z263,Z3617,Z7609,Z263⟩,⟨Z1325,Z4990,Z1325,Z1325⟩,⟨Z2025,Z5662,Z2025,Z2025⟩,⟨(R u118 Z2772 118),Z6708,(R u118 Z2772 118),(R u118 Z2772 118)⟩⟩,⟨⟨(R u74 (R Z507 u73 73) 74),Z3829,(R Z7786 u52 52),(R u74 (R Z507 u73 73) 74)⟩,⟨(R u32 Z1523 32),Z5144,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R Z2211 u11 11),Z5859,(R Z2211 u11 11),(R Z2211 u11 11)⟩,⟨Z2994,Z7015,Z2994,Z2994⟩⟩,⟨⟨(R u75 Z767 75),Z4231,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5320,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2334,Z6296,Z2334,Z2334⟩,⟨(R Z3131 u57 57),Z7157,(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨Z1095,Z4844,Z1095,Z1095⟩,⟨Z1891,Z5465,Z1891,Z1891⟩,⟨(R u48 Z2469 48),(R Z6499 u89 89),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3341,Z7493,Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),Z3439,Z7530,(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81)⟩,⟨Z1154,Z4907,Z1154,Z1154⟩,⟨(R Z1948 u54 54),Z5542,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u113 Z2506 113),(R Z6548 u52 52),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z309,Z3668,(R Z7698 u89 89),Z309⟩,⟨(R u75 Z1396 75),Z5055,(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨(R u112 Z2076 112),Z5716,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u119 Z2831 119),Z6944,(R u119 Z2831 119),(R u119 Z2831 119)⟩⟩,⟨⟨(R u75 (R u74 Z595 74) 75),Z3870,(R Z7841 u52 52),(R u75 (R u74 Z595 74) 75)⟩,⟨(R u32 Z1576 32),Z5197,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2247 48),Z6050,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3034,(R Z7084 u89 89),Z3034,Z3034⟩⟩,⟨⟨(R Z908 u50 50),Z4604,(R Z908 u50 50),(R Z908 u50 50)⟩,⟨Z1761,Z5357,Z1761,Z1761⟩,⟨(R u48 Z2361 48),Z6342,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R Z3184 u54 54),Z7416,(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3495,(R Z7554 u52 52),(R u65 Z127 65)⟩,⟨(R u32 Z1206 32),Z4944,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u118 Z1970 118),Z5602,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R u113 Z2558 113),Z6594,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z347 u69 69),Z3708,Z7738,(R Z347 u69 69)⟩,⟨(R u96 Z1440 96),Z5077,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2138,Z5751,Z2138,Z2138⟩,⟨(R u113 Z2921 113),(R Z6965 u52 52),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z647,Z3989,Z647,Z647⟩,⟨(R u96 Z1608 96),Z5259,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2285 112),Z6092,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R Z3074 u52 52),Z7105,(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨Z979,Z4751,Z979,Z979⟩,⟨Z1815,Z5390,Z1815,Z1815⟩,⟨(R u48 Z2403 48),Z6371,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨(R u119 Z3255 119),(R Z7447 u52 52),(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3557,Z7590,(R u1 Z199 1)⟩,⟨(R u96 Z1247 96),Z4969,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u119 Z2009 119),Z5640,(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨Z2672,(R Z6630 u52 52),Z2672,Z2672⟩⟩,⟨⟨(R Z405 u68 68),Z3767,Z7768,(R Z405 u68 68)⟩,⟨Z1482,Z5127,Z1482,Z1482⟩,⟨(R u74 Z2177 74),Z5821,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z2973,Z6999,Z2973,Z2973⟩⟩,⟨⟨(R u74 Z704 74),Z4135,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u96 Z1650 96),Z5297,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2314,Z6138,Z2314,Z2314⟩,⟨Z3108,Z7138,Z3108,Z3108⟩⟩,⟨⟨(R Z1036 u68 68),Z4791,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨(R Z1868 u68 68),Z5443,(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R u112 Z2435 112),Z6417,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3322,Z7471,Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z270,Z3632,Z7615,Z270⟩,⟨(R u74 Z1347 74),Z4997,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u48 Z2038 48),Z5671,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u118 Z2777 118),Z6888,(R u118 Z2777 118),(R u118 Z2777 118)⟩⟩,⟨⟨(R u75 Z543 75),Z3842,(R Z7797 u52 52),(R u75 Z543 75)⟩,⟨(R u32 Z1533 32),Z5148,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2218,Z5867,Z2218,Z2218⟩,⟨Z2998,(R Z7025 u52 52),Z2998,Z2998⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4375,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5331,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2339,Z6300,Z2339,Z2339⟩,⟨Z3138,Z7170,Z3138,Z3138⟩⟩,⟨⟨(R u85 Z1122 85),Z4854,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z1896,Z5472,Z1896,Z1896⟩,⟨(R u112 Z2474 112),(R Z6508 u89 89),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3359,Z7499,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3451,Z7536,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u85 Z1177 85),Z4916,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z1954,Z5561,Z1954,Z1954⟩,⟨(R u113 Z2513 113),Z6564,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z320,Z3675,(R Z7705 u89 89),Z320⟩,⟨(R Z1408 u89 89),Z5059,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R (R Z2107 u9 9) u57 57),Z5724,(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨(R u119 (R Z2835 u117 117) 119),Z6950,(R u119 (R Z2835 u117 117) 119),(R u119 (R Z2835 u117 117) 119)⟩⟩,⟨⟨Z620,Z3875,Z620,Z620⟩,⟨(R u32 Z1580 32),Z5211,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2254 48),Z6066,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3041,Z7088,Z3041,Z3041⟩⟩,⟨⟨(R Z931 u81 81),Z4700,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1770,Z5373,Z1770,Z1770⟩,⟨(R u112 Z2375 112),Z6352,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨(R u118 Z3202 118),Z7422,(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3501,Z7565,(R u4 Z152 4)⟩,⟨(R u32 Z1216 32),Z4952,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1981,Z5609,Z1981,Z1981⟩,⟨(R u113 Z2605 113),Z6601,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z352 u69 69),Z3724,(R Z7742 u52 52),(R Z352 u69 69)⟩,⟨(R u96 Z1450 96),Z5083,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2153,Z5767,Z2153,Z2153⟩,⟨(R u113 Z2933 113),(R Z6982 u89 89),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z4011,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u32 Z1629 32),Z5264,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2300,Z6110,Z2300,Z2300⟩,⟨Z3080,(R Z7120 u89 89),Z3080,Z3080⟩⟩,⟨⟨Z989,Z4758,Z989,Z989⟩,⟨(R u4 Z1822 4),Z5397,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u48 Z2407 48),(R Z6380 u52 52),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7453,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3564,Z7596,(R u1 Z212 1)⟩,⟨(R (R Z1279 u9 9) u57 57),Z4978,(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨Z2016,Z5651,Z2016,Z2016⟩,⟨Z2676,Z6652,Z2676,Z2676⟩⟩,⟨⟨(R u74 Z499 74),Z3774,Z7774,(R u74 Z499 74)⟩,⟨(R u85 Z1501 85),Z5135,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u74 Z2182 74),Z5835,(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z2984,(R Z7003 u52 52),Z2984,Z2984⟩⟩,⟨⟨Z739,Z4153,Z739,Z739⟩,⟨(R u96 Z1654 96),Z5305,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2319,(R Z6146 u52 52),Z2319,Z2319⟩,⟨Z3115,Z7145,Z3115,Z3115⟩⟩,⟨⟨(R Z1040 u68 68),Z4803,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨Z1873,Z5449,Z1873,Z1873⟩,⟨(R u48 Z2457 48),Z6424,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3326,(R Z7477 u52 52),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z288,Z3639,(R Z7621 u52 52),Z288⟩,⟨Z1351,Z5007,Z1351,Z1351⟩,⟨(R u48 Z2047 48),Z5692,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u118 (R Z2781 u117 117) 118),Z6894,(R u118 (R Z2781 u117 117) 118),(R u118 (R Z2781 u117 117) 118)⟩⟩,⟨⟨(R u75 Z547 75),Z3854,(R Z7806 u52 52),(R u75 Z547 75)⟩,⟨(R u96 Z1547 96),Z5158,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2226,Z5872,Z2226,Z2226⟩,⟨Z3009,Z7036,Z3009,Z3009⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4403,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1730,Z5339,Z1730,Z1730⟩,⟨Z2343,Z6312,Z2343,Z2343⟩,⟨(R Z3152 u117 117),Z7401,(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨(R u85 Z1127 85),Z4862,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R (R Z1920 u69 69) u117 117),Z5483,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R u112 Z2478 112),(R Z6526 u89 89),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3378,(R Z7514 u89 89),Z3378,Z3378⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3392,(R Z7521 u89 89),(R u1 Z7 1)⟩,⟨Z1133,Z4882,Z1133,Z1133⟩,⟨Z1928,Z5505,Z1928,Z1928⟩,⟨(R u112 Z2483 112),Z6534,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨(R Z296 u69 69),Z3647,(R Z7688 u89 89),(R Z296 u69 69)⟩,⟨Z1362,Z5015,Z1362,Z1362⟩,⟨(R u112 Z2064 112),Z5701,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u119 Z2818 119),(R Z6935 u89 89),(R u119 Z2818 119),(R u119 Z2818 119)⟩⟩,⟨⟨(R u75 (R Z560 u73 73) 75),Z3860,(R Z7820 u52 52),(R u75 (R Z560 u73 73) 75)⟩,⟨(R u96 Z1558 96),Z5183,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2232,Z5943,Z2232,Z2232⟩,⟨(R (R Z3025 u51 51) u57 57),Z7073,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4512,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1749,Z5346,Z1749,Z1749⟩,⟨Z2348,Z6322,Z2348,Z2348⟩,⟨Z3158,Z7408,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3460,Z7543,(R u65 Z67 65)⟩,⟨(R u119 (R u85 Z1187 85) 119),Z4932,(R u119 (R u85 Z1187 85) 119),(R u119 (R u85 Z1187 85) 119)⟩,⟨Z1959,Z5585,Z1959,Z1959⟩,⟨(R u113 Z2551 113),Z6571,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z331,Z3688,(R Z7716 u89 89),Z331⟩,⟨(R u32 Z1420 32),Z5065,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2115,Z5737,Z2115,Z2115⟩,⟨(R (R Z2865 u52 52) u55 55),Z6957,(R (R Z2865 u52 52) u55 55),(R (R Z2865 u52 52) u55 55)⟩⟩,⟨⟨Z632,Z3880,Z632,Z632⟩,⟨(R u96 Z1601 96),Z5242,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2269 112),Z6076,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3048,(R Z7096 u89 89),Z3048,Z3048⟩⟩,⟨⟨Z941,Z4732,Z941,Z941⟩,⟨(R (R Z1791 u3 3) u51 51),Z5378,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R u112 Z2386 112),Z6363,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨(R Z3235 u55 55),(R (R Z7438 u52 52) u89 89),(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩⟩,⟨⟨⟨(R u4 Z160 4),Z3531,(R Z7581 u89 89),(R u4 Z160 4)⟩,⟨(R u96 Z1232 96),Z4958,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R Z1998 u55 55),Z5624,(R Z1998 u55 55),(R Z1998 u55 55)⟩,⟨(R u113 Z2616 113),(R Z6606 u52 52),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u4 Z360 4),Z3759,Z7752,(R u4 Z360 4)⟩,⟨(R u96 Z1458 96),Z5100,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2165,Z5788,Z2165,Z2165⟩,⟨Z2959,(R Z6989 u89 89),Z2959,Z2959⟩⟩,⟨⟨Z671,Z4027,Z671,Z671⟩,⟨(R u96 Z1643 96),Z5271,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2307,Z6120,Z2307,Z2307⟩,⟨Z3099,Z7128,Z3099,Z3099⟩⟩,⟨⟨Z1016,Z4773,Z1016,Z1016⟩,⟨Z1850,Z5411,Z1850,Z1850⟩,⟨(R u112 Z2428 112),Z6398,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7460,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨Z258,Z3614,Z7604,Z258⟩,⟨Z1314,Z4983,Z1314,Z1314⟩,⟨Z2021,Z5657,Z2021,Z2021⟩,⟨(R u49 Z2698 49),(R Z6672 u52 52),(R u49 Z2698 49),(R u49 Z2698 49)⟩⟩,⟨⟨(R u74 Z504 74),Z3826,Z7781,(R u74 Z504 74)⟩,⟨(R u32 Z1520 32),Z5140,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2201,Z5849,Z2201,Z2201⟩,⟨Z2991,(R Z7010 u52 52),Z2991,Z2991⟩⟩,⟨⟨(R u75 Z761 75),Z4211,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨Z1659,Z5317,Z1659,Z1659⟩,⟨Z2330,Z6164,Z2330,Z2330⟩,⟨(R Z3126 u57 57),(R Z7152 u52 52),(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩,⟨⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z4835,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨Z1881,Z5459,Z1881,Z1881⟩,⟨(R u48 Z2465 48),Z6448,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3335,(R Z7490 u89 89),Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3433,(R Z7525 u52 52),(R u65 Z19 65)⟩,⟨(R u118 Z1139 118),Z4902,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨Z1942,Z5529,Z1942,Z1942⟩,⟨(R u49 Z2500 49),(R Z6545 u52 52),(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z302,Z3663,(R Z7695 u89 89),Z302⟩,⟨Z1375,Z5035,Z1375,Z1375⟩,⟨(R u112 Z2071 112),Z5707,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u119 Z2822 119),Z6939,(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨Z565,Z3866,Z7831,Z565⟩,⟨(R u32 Z1573 32),Z5189,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2236,Z6044,Z2236,Z2236⟩,⟨Z3030,Z7080,Z3030,Z3030⟩⟩,⟨⟨(R Z905 u50 50),Z4587,(R Z905 u50 50),(R Z905 u50 50)⟩,⟨Z1756,Z5353,Z1756,Z1756⟩,⟨(R u48 Z2352 48),Z6337,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R Z3180 u54 54),Z7413,(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3488,Z7549,(R u65 Z71 65)⟩,⟨(R u119 Z1192 119),Z4940,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨(R u118 Z1967 118),Z5590,(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R u118 (R u113 Z2555 113) 118),(R Z6578 u52 52),(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩⟩,⟨⟨Z344,Z3703,Z7733,Z344⟩,⟨(R u32 Z1430 32),Z5070,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R Z2134 u73 73),Z5744,(R Z2134 u73 73),(R Z2134 u73 73)⟩,⟨(R u119 (R u118 Z2870 118) 119),Z6962,(R u119 (R u118 Z2870 118) 119),(R u119 (R u118 Z2870 118) 119)⟩⟩,⟨⟨(R Z640 u9 9),Z3977,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u96 Z1605 96),Z5250,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2279 112),(R Z6080 u52 52),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3052,Z7100,Z3052,Z3052⟩⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z4744,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨Z1812,Z5384,Z1812,Z1812⟩,⟨(R u112 Z2390 112),Z6368,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨(R u119 Z3251 119),Z7444,(R u119 Z3251 119),(R u119 Z3251 119)⟩⟩⟩,⟨⟨⟨(R u4 (R Z164 u3 3) 4),Z3540,(R Z7587 u89 89),(R u4 (R Z164 u3 3) 4)⟩,⟨(R u96 Z1241 96),Z4966,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2004,Z5633,Z2004,Z2004⟩,⟨Z2668,Z6619,Z2668,Z2668⟩⟩,⟨⟨(R Z400 u68 68),Z3763,(R Z7758 u52 52),(R Z400 u68 68)⟩,⟨Z1473,Z5116,Z1473,Z1473⟩,⟨Z2170,Z5815,Z2170,Z2170⟩,⟨(R (R Z2968 u50 50) u57 57),Z6994,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨(R Z694 u10 10),Z4104,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u96 Z1647 96),Z5280,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2311,Z6134,Z2311,Z2311⟩,⟨Z3104,Z7135,Z3104,Z3104⟩⟩,⟨⟨Z1024,Z4788,Z1024,Z1024⟩,⟨Z1865,Z5433,Z1865,Z1865⟩,⟨(R u112 Z2432 112),Z6410,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3319,Z7466,Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z267,Z3618,Z7610,Z267⟩,⟨(R Z1328 u10 10),Z4992,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨Z2030,Z5665,Z2030,Z2030⟩,⟨(R u118 Z2774 118),Z6712,(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z3830,Z7794,(R u74 (R Z508 u73 73) 74)⟩,⟨(R u32 Z1530 32),Z5145,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R Z2212 u11 11),Z5861,(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨Z2995,(R Z7016 u52 52),Z2995,Z2995⟩⟩,⟨⟨(R u75 Z768 75),Z4236,(R u75 Z768 75),(R u75 Z768 75)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5321,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2335,Z6297,Z2335,Z2335⟩,⟨Z3132,(R Z7160 u52 52),Z3132,Z3132⟩⟩,⟨⟨Z1107,Z4848,Z1107,Z1107⟩,⟨Z1892,Z5466,Z1892,Z1892⟩,⟨(R u48 Z2471 48),(R Z6500 u89 89),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3351,Z7494,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3445,Z7531,Z35⟩,⟨(R (R Z1172 u21 21) u55 55),Z4909,(R (R Z1172 u21 21) u55 55),(R (R Z1172 u21 21) u55 55)⟩,⟨(R Z1950 u54 54),Z5543,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R u113 Z2508 113),Z6560,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z310,Z3670,(R (R Z7699 u52 52) u89 89),Z310⟩,⟨(R u75 Z1403 75),Z5056,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨Z2083,Z5718,Z2083,Z2083⟩,⟨(R u119 Z2832 119),Z6946,(R u119 Z2832 119),(R u119 Z2832 119)⟩⟩,⟨⟨(R u75 Z601 75),Z3871,(R Z7842 u52 52),(R u75 Z601 75)⟩,⟨(R u32 Z1577 32),Z5198,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2248 48),Z6052,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3035,Z7085,Z3035,Z3035⟩⟩,⟨⟨Z920,Z4617,Z920,Z920⟩,⟨Z1762,Z5362,Z1762,Z1762⟩,⟨(R u48 Z2362 48),Z6344,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u118 Z3189 118),(R Z7417 u52 52),(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z3496,(R Z7555 u52 52),(R u75 (R u65 Z128 65) 75)⟩,⟨(R u32 Z1209 32),Z4945,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1972,Z5603,Z1972,Z1972⟩,⟨(R u119 (R u113 Z2602 113) 119),Z6596,(R u119 (R u113 Z2602 113) 119),(R u119 (R u113 Z2602 113) 119)⟩⟩,⟨⟨(R Z348 u69 69),Z3710,Z7739,(R Z348 u69 69)⟩,⟨(R u96 Z1444 96),Z5078,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2141,Z5752,Z2141,Z2141⟩,⟨(R u113 Z2924 113),Z6968,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z648,Z3995,Z648,Z648⟩,⟨Z1624,Z5260,Z1624,Z1624⟩,⟨(R u112 Z2286 112),Z6094,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3075,Z7106,Z3075,Z3075⟩⟩,⟨⟨(R Z985 u81 81),Z4752,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1817,Z5391,Z1817,Z1817⟩,⟨(R u48 Z2404 48),Z6373,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3260,Z7450,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3559,(R Z7591 u52 52),(R u1 Z201 1)⟩,⟨Z1255,Z4970,Z1255,Z1255⟩,⟨Z2010,Z5642,Z2010,Z2010⟩,⟨Z2673,(R Z6632 u52 52),Z2673,Z2673⟩⟩,⟨⟨(R u74 Z496 74),Z3769,Z7769,(R u74 Z496 74)⟩,⟨Z1485,Z5129,Z1485,Z1485⟩,⟨(R u74 Z2178 74),Z5830,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z2978,Z7000,Z2978,Z2978⟩⟩,⟨⟨(R u74 Z714 74),Z4144,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u96 Z1651 96),Z5298,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2315,Z6139,Z2315,Z2315⟩,⟨Z3109,Z7142,Z3109,Z3109⟩⟩,⟨⟨Z1037,Z4794,Z1037,Z1037⟩,⟨(R Z1869 u68 68),Z5444,(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R u112 Z2436 112),Z6419,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3323,Z7472,Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z271,Z3633,Z7616,Z271⟩,⟨Z1348,Z5001,Z1348,Z1348⟩,⟨(R u48 Z2039 48),Z5675,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u118 Z2778 118),Z6891,(R u118 Z2778 118),(R u118 Z2778 118)⟩⟩,⟨⟨(R u75 Z544 75),Z3847,Z7800,(R u75 Z544 75)⟩,⟨(R u32 Z1534 32),Z5151,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u75 Z2219 75),Z5868,(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨Z2999,(R Z7026 u52 52),Z2999,Z2999⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4387,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5332,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2340,(R Z6306 u89 89),Z2340,Z2340⟩,⟨Z3141,Z7171,Z3141,Z3141⟩⟩,⟨⟨(R u85 Z1124 85),Z4859,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z1897,Z5474,Z1897,Z1897⟩,⟨(R u112 Z2475 112),(R (R Z6510 u52 52) u89 89),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3372,Z7500,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3452,Z7537,(R u1 Z41 1)⟩,⟨(R u119 (R u85 Z1178 85) 119),Z4920,(R u119 (R u85 Z1178 85) 119),(R u119 (R u85 Z1178 85) 119)⟩,⟨Z1955,Z5565,Z1955,Z1955⟩,⟨(R u113 Z2518 113),Z6566,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z321 u3 3),Z3677,(R (R Z7706 u52 52) u89 89),(R Z321 u3 3)⟩,⟨Z1413,Z5061,Z1413,Z1413⟩,⟨(R (R Z2108 u9 9) u57 57),Z5727,(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨(R u119 (R Z2836 u117 117) 119),Z6951,(R u119 (R Z2836 u117 117) 119),(R u119 (R Z2836 u117 117) 119)⟩⟩,⟨⟨Z621,Z3876,Z621,Z621⟩,⟨(R u32 Z1581 32),Z5217,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2255 48),Z6068,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3044,(R Z7089 u52 52),Z3044,Z3044⟩⟩,⟨⟨(R Z932 u81 81),Z4720,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R Z1786 u51 51),Z5374,(R Z1786 u51 51),(R Z1786 u51 51)⟩,⟨(R u112 Z2376 112),(R Z6357 u89 89),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨(R u118 Z3204 118),(R Z7434 u89 89),(R u118 Z3204 118),(R u118 Z3204 118)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3503,Z7566,(R u4 Z155 4)⟩,⟨(R u32 Z1218 32),Z4953,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1988,Z5610,Z1988,Z1988⟩,⟨(R u119 (R u113 Z2612 113) 119),Z6602,(R u119 (R u113 Z2612 113) 119),(R u119 (R u113 Z2612 113) 119)⟩⟩,⟨⟨Z353,Z3735,Z7745,Z353⟩,⟨(R u96 Z1451 96),Z5090,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R Z2158 u10 10),Z5773,(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨(R u113 Z2936 113),(R Z6983 u89 89),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z4013,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u32 Z1632 32),Z5265,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z2302,Z6113,Z2302,Z2302⟩,⟨Z3082,(R Z7121 u89 89),Z3082,Z3082⟩⟩,⟨⟨Z990,Z4760,Z990,Z990⟩,⟨(R u4 Z1825 4),Z5398,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u48 Z2408 48),Z6390,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7454,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨Z247,Z3572,Z7597,Z247⟩,⟨(R (R Z1280 u9 9) u57 57),Z4979,(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨(R u119 Z2017 119),Z5652,(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨Z2677,(R Z6662 u52 52),Z2677,Z2677⟩⟩,⟨⟨(R u74 Z500 74),Z3801,Z7775,(R u74 Z500 74)⟩,⟨(R u85 Z1506 85),Z5136,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨Z2183,Z5836,Z2183,Z2183⟩,⟨Z2985,Z7006,Z2985,Z2985⟩⟩,⟨⟨Z740,Z4171,Z740,Z740⟩,⟨(R u96 Z1655 96),Z5306,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2326,(R Z6148 u52 52),Z2326,Z2326⟩,⟨Z3119,(R Z7146 u52 52),Z3119,Z3119⟩⟩,⟨⟨(R Z1041 u68 68),Z4816,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨Z1874,Z5451,Z1874,Z1874⟩,⟨(R u48 Z2458 48),(R Z6425 u52 52),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3327,(R Z7478 u52 52),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z289,Z3641,(R Z7622 u52 52),Z289⟩,⟨(R u74 Z1352 74),Z5011,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u48 Z2048 48),Z5693,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u118 (R Z2782 u117 117) 118),(R Z6895 u52 52),(R u118 (R Z2782 u117 117) 118),(R u118 (R Z2782 u117 117) 118)⟩⟩,⟨⟨(R u75 Z548 75),Z3855,(R Z7807 u52 52),(R u75 Z548 75)⟩,⟨(R u96 Z1548 96),Z5160,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u75 Z2228 75),Z5879,(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨Z3018,Z7068,Z3018,Z3018⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4419,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1734,Z5342,Z1734,Z1734⟩,⟨Z2344,Z6314,Z2344,Z2344⟩,⟨(R Z3153 u117 117),Z7402,(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨(R u118 (R u85 Z1128 85) 118),Z4863,(R u118 (R u85 Z1128 85) 118),(R u118 (R u85 Z1128 85) 118)⟩,⟨(R (R Z1922 u69 69) u117 117),Z5489,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R u112 Z2479 112),(R Z6528 u89 89),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3380,(R Z7515 u89 89),Z3380,Z3380⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3395,Z7522,(R u1 Z13 1)⟩,⟨(R u118 Z1134 118),Z4888,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z1929,Z5507,Z1929,Z1929⟩,⟨(R u112 Z2484 112),Z6535,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨(R Z297 u69 69),Z3649,(R Z7689 u89 89),(R Z297 u69 69)⟩,⟨Z1364,Z5016,Z1364,Z1364⟩,⟨(R u112 Z2065 112),Z5704,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u119 Z2819 119),Z6936,(R u119 Z2819 119),(R u119 Z2819 119)⟩⟩,⟨⟨(R u75 (R Z561 u73 73) 75),Z3861,(R Z7821 u52 52),(R u75 (R Z561 u73 73) 75)⟩,⟨(R u96 Z1559 96),Z5184,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u75 Z2233 75),Z6030,(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨Z3026,Z7075,Z3026,Z3026⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4519,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1750,Z5347,Z1750,Z1750⟩,⟨(R u48 Z2349 48),Z6324,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3164,Z7409,Z3164,Z3164⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3462,Z7544,(R u65 Z68 65)⟩,⟨(R u85 Z1188 85),Z4937,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u118 Z1960 118),Z5587,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u113 Z2552 113),Z6572,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z332,Z3697,(R Z7717 u89 89),Z332⟩,⟨(R u32 Z1424 32),Z5066,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2121,Z5738,Z2121,Z2121⟩,⟨(R (R Z2866 u52 52) u54 54),Z6958,(R (R Z2866 u52 52) u54 54),(R (R Z2866 u52 52) u54 54)⟩⟩,⟨⟨Z633,Z3881,Z633,Z633⟩,⟨(R u96 Z1602 96),Z5247,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2273 112),(R Z6077 u52 52),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3049,Z7097,Z3049,Z3049⟩⟩,⟨⟨(R Z958 u51 51),Z4738,(R Z958 u51 51),(R Z958 u51 51)⟩,⟨Z1797,Z5381,Z1797,Z1797⟩,⟨(R u112 Z2387 112),Z6365,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨(R Z3236 u55 55),(R Z7441 u89 89),(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩⟩,⟨⟨⟨(R u4 Z161 4),Z3533,(R (R Z7582 u52 52) u89 89),(R u4 Z161 4)⟩,⟨(R u96 Z1235 96),Z4959,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z1999,Z5625,Z1999,Z1999⟩,⟨(R u113 Z2617 113),(R Z6607 u52 52),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u4 Z365 4),Z3760,Z7753,(R u4 Z365 4)⟩,⟨Z1463,Z5104,Z1463,Z1463⟩,⟨(R u74 Z2166 74),Z5791,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z2962,(R Z6991 u89 89),Z2962,Z2962⟩⟩,⟨⟨Z680,Z4031,Z680,Z680⟩,⟨(R u96 Z1644 96),Z5272,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2308,(R Z6126 u89 89),Z2308,Z2308⟩,⟨Z3100,Z7129,Z3100,Z3100⟩⟩,⟨⟨Z1017,Z4774,Z1017,Z1017⟩,⟨Z1852,Z5414,Z1852,Z1852⟩,⟨(R u112 Z2429 112),Z6400,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7461,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨Z261,Z3615,Z7605,Z261⟩,⟨Z1316,Z4984,Z1316,Z1316⟩,⟨(R u119 Z2022 119),Z5658,(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨(R (R (R Z2705 u21 21) u54 54) u55 55),Z6701,(R (R (R Z2705 u21 21) u54 54) u55 55),(R (R (R Z2705 u21 21) u54 54) u55 55)⟩⟩,⟨⟨(R u74 Z505 74),Z3827,(R Z7784 u52 52),(R u74 Z505 74)⟩,⟨(R u32 Z1521 32),Z5141,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2203,Z5851,Z2203,Z2203⟩,⟨Z2992,Z7013,Z2992,Z2992⟩⟩,⟨⟨(R u75 Z762 75),Z4212,(R u75 Z762 75),(R u75 Z762 75)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5318,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2332,Z6168,Z2332,Z2332⟩,⟨(R Z3127 u57 57),Z7155,(R Z3127 u57 57),(R Z3127 u57 57)⟩⟩,⟨⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z4838,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨Z1885,Z5463,Z1885,Z1885⟩,⟨(R u48 Z2466 48),(R Z6494 u89 89),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3337,Z7491,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3434,Z7528,(R u65 Z23 65)⟩,⟨(R u118 Z1140 118),Z4903,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R Z1945 u54 54),Z5534,(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨(R u49 Z2501 49),(R Z6546 u52 52),(R u49 Z2501 49),(R u49 Z2501 49)⟩⟩,⟨⟨Z303,Z3665,(R Z7696 u89 89),Z303⟩,⟨(R Z1381 u11 11),Z5041,(R Z1381 u11 11),(R Z1381 u11 11)⟩,⟨(R u112 Z2073 112),Z5711,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u119 Z2823 119),(R Z6940 u52 52),(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨(R (R Z588 u10 10) u11 11),Z3868,Z7832,(R (R Z588 u10 10) u11 11)⟩,⟨(R u32 Z1574 32),Z5191,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2242,Z6046,Z2242,Z2242⟩,⟨Z3031,Z7081,Z3031,Z3031⟩⟩,⟨⟨(R Z906 u50 50),Z4588,(R Z906 u50 50),(R Z906 u50 50)⟩,⟨Z1759,Z5354,Z1759,Z1759⟩,⟨(R u48 Z2359 48),Z6338,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3181,Z7414,Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z3489,Z7550,(R u75 (R u65 Z125 65) 75)⟩,⟨(R u119 Z1193 119),Z4942,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨Z1968,Z5597,Z1968,Z1968⟩,⟨(R u113 Z2556 113),(R Z6580 u52 52),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z345,Z3704,Z7734,Z345⟩,⟨(R u32 Z1431 32),Z5071,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R Z2135 u73 73),Z5745,(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨(R u119 Z2872 119),Z6963,(R u119 Z2872 119),(R u119 Z2872 119)⟩⟩,⟨⟨(R Z643 u9 9),Z3979,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u96 Z1606 96),Z5253,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2280 112),Z6090,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3055,(R Z7101 u52 52),Z3055,Z3055⟩⟩,⟨⟨Z967,Z4746,Z967,Z967⟩,⟨Z1813,Z5385,Z1813,Z1813⟩,⟨Z2401,Z6369,Z2401,Z2401⟩,⟨(R u119 Z3252 119),Z7445,(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩⟩,⟨⟨⟨(R u4 (R Z165 u3 3) 4),Z3553,Z7588,(R u4 (R Z165 u3 3) 4)⟩,⟨(R u96 Z1242 96),Z4967,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u119 Z2006 119),Z5637,(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨Z2670,Z6621,Z2670,Z2670⟩⟩,⟨⟨Z403,Z3764,Z7766,Z403⟩,⟨Z1476,Z5122,Z1476,Z1476⟩,⟨(R u74 Z2171 74),Z5816,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z6995 u52 52),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R Z697 u10 10),Z4124,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u96 Z1648 96),Z5287,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2312,Z6135,Z2312,Z2312⟩,⟨Z3105,Z7136,Z3105,Z3105⟩⟩,⟨⟨Z1028,Z4789,Z1028,Z1028⟩,⟨(R Z1866 u68 68),Z5434,(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R u112 Z2433 112),Z6414,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3320,Z7467,Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z268,Z3619,Z7611,Z268⟩,⟨(R Z1330 u10 10),Z4995,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u48 Z2032 48),Z5666,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u118 Z2775 118),Z6886,(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨(R u74 (R Z509 u73 73) 74),Z3831,Z7795,(R u74 (R Z509 u73 73) 74)⟩,⟨(R u32 Z1531 32),Z5146,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R Z2214 u11 11),Z5862,(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨Z2996,Z7019,Z2996,Z2996⟩⟩,⟨⟨Z774,Z4276,Z774,Z774⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5328,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2336,Z6298,Z2336,Z2336⟩,⟨Z3135,(R Z7161 u52 52),Z3135,Z3135⟩⟩,⟨⟨(R (R Z1119 u21 21) u54 54),Z4849,(R (R Z1119 u21 21) u54 54),(R (R Z1119 u21 21) u54 54)⟩,⟨Z1893,Z5467,Z1893,Z1893⟩,⟨(R u112 Z2472 112),(R Z6502 u89 89),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3352,(R Z7495 u52 52),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3446,Z7532,(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z1173 u55 55),Z4910,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨Z1951,Z5544,Z1951,Z1951⟩,⟨(R u113 Z2509 113),Z6561,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z314,Z3671,(R Z7702 u89 89),Z314⟩,⟨(R u75 Z1405 75),Z5057,(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨Z2084,Z5719,Z2084,Z2084⟩,⟨(R u119 Z2833 119),(R Z6948 u89 89),(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨(R u74 Z607 74),Z3873,(R u74 Z607 74),(R u74 Z607 74)⟩,⟨(R u32 Z1578 32),Z5203,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2249 48),(R Z6058 u89 89),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3037,Z7086,Z3037,Z3037⟩⟩,⟨⟨Z925,Z4619,Z925,Z925⟩,⟨Z1763,Z5363,Z1763,Z1763⟩,⟨(R u48 Z2363 48),Z6346,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3190,Z7420,Z3190,Z3190⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z3498,(R Z7556 u52 52),(R u75 (R u65 Z129 65) 75)⟩,⟨(R u32 Z1212 32),Z4946,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1977,Z5607,Z1977,Z1977⟩,⟨(R u113 Z2603 113),Z6598,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z349 u69 69),Z3716,Z7740,(R Z349 u69 69)⟩,⟨(R u96 Z1445 96),Z5079,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2144,Z5760,Z2144,Z2144⟩,⟨(R u113 Z2927 113),Z6969,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z654,Z4003,Z654,Z654⟩,⟨(R u32 Z1627 32),Z5261,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2287 112),Z6098,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R Z3077 u52 52),(R Z7118 u89 89),(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨(R Z986 u81 81),Z4756,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1818,Z5394,Z1818,Z1818⟩,⟨(R u48 Z2405 48),Z6375,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3264,Z7451,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3560,Z7594,(R u1 Z205 1)⟩,⟨(R Z1275 u9 9),Z4971,(R Z1275 u9 9),(R Z1275 u9 9)⟩,⟨Z2014,Z5646,Z2014,Z2014⟩,⟨Z2674,Z6648,Z2674,Z2674⟩⟩,⟨⟨(R u74 Z497 74),Z3771,(R Z7770 u52 52),(R u74 Z497 74)⟩,⟨(R Z1490 u21 21),Z5133,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u74 Z2180 74),Z5831,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z2979,Z7001,Z2979,Z2979⟩⟩,⟨⟨Z721,Z4147,Z721,Z721⟩,⟨(R u96 Z1652 96),Z5303,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2317,Z6142,Z2317,Z2317⟩,⟨Z3113,Z7143,Z3113,Z3113⟩⟩,⟨⟨(R Z1038 u68 68),Z4797,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨(R Z1870 u68 68),Z5445,(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨(R u112 Z2437 112),Z6422,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3324,Z7473,Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z272,Z3635,Z7617,Z272⟩,⟨(R u74 Z1349 74),Z5004,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R u48 Z2041 48),Z5679,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u118 Z2779 118),Z6892,(R u118 Z2779 118),(R u118 Z2779 118)⟩⟩,⟨⟨(R u75 Z545 75),Z3848,Z7801,(R u75 Z545 75)⟩,⟨(R u32 Z1535 32),Z5152,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u75 Z2224 75),Z5870,(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨Z3005,Z7034,Z3005,Z3005⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4391,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1712,Z5333,Z1712,Z1712⟩,⟨Z2341,(R Z6308 u89 89),Z2341,Z2341⟩,⟨Z3144,Z7398,Z3144,Z3144⟩⟩,⟨⟨(R u118 (R u85 Z1125 85) 118),Z4860,(R u118 (R u85 Z1125 85) 118),(R u118 (R u85 Z1125 85) 118)⟩,⟨Z1899,Z5476,Z1899,Z1899⟩,⟨(R u112 Z2476 112),(R (R Z6512 u52 52) u89 89),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3373,(R Z7512 u89 89),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3455,Z7538,(R u1 Z42 1)⟩,⟨(R u119 Z1181 119),Z4921,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R u118 Z1956 118),Z5574,(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u117 117),Z6568,(R (R u113 (R Z2521 u81 81) 113) u117 117),(R (R u113 (R Z2521 u81 81) 113) u117 117)⟩⟩,⟨⟨(R Z322 u3 3),Z3680,(R Z7709 u89 89),(R Z322 u3 3)⟩,⟨(R u32 Z1414 32),Z5062,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R (R Z2109 u9 9) u57 57),Z5728,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨(R u119 (R Z2837 u117 117) 119),Z6952,(R u119 (R Z2837 u117 117) 119),(R u119 (R Z2837 u117 117) 119)⟩⟩,⟨⟨Z622,Z3877,Z622,Z622⟩,⟨(R u32 Z1582 32),Z5224,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2259 48),Z6070,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3045,Z7092,Z3045,Z3045⟩⟩,⟨⟨(R Z933 u81 81),Z4728,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R Z1787 u3 3),Z5375,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R u112 Z2377 112),(R Z6358 u89 89),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3207,(R Z7435 u89 89),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3505,(R Z7578 u89 89),(R u4 Z157 4)⟩,⟨(R u32 Z1219 32),Z4954,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1990,Z5611,Z1990,Z1990⟩,⟨(R u119 (R u113 Z2613 113) 119),Z6603,(R u119 (R u113 Z2613 113) 119),(R u119 (R u113 Z2613 113) 119)⟩⟩,⟨⟨(R u4 Z354 4),Z3741,Z7746,(R u4 Z354 4)⟩,⟨(R u96 Z1452 96),Z5091,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R Z2159 u10 10),Z5778,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R Z2942 u89 89),(R Z6984 u89 89),(R Z2942 u89 89),(R Z2942 u89 89)⟩⟩,⟨⟨(R Z668 u69 69),Z4015,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u32 Z1636 32),Z5266,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2303,Z6114,Z2303,Z2303⟩,⟨Z3086,(R (R Z7122 u52 52) u89 89),Z3086,Z3086⟩⟩,⟨⟨Z991,Z4763,Z991,Z991⟩,⟨Z1845,Z5402,Z1845,Z1845⟩,⟨(R u48 Z2409 48),Z6392,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7455 u52 52),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨Z250,Z3595,Z7598,Z250⟩,⟨Z1307,Z4980,Z1307,Z1307⟩,⟨Z2018,Z5653,Z2018,Z2018⟩,⟨Z2678,(R Z6663 u52 52),Z2678,Z2678⟩⟩,⟨⟨(R u74 Z501 74),Z3803,(R Z7776 u52 52),(R u74 Z501 74)⟩,⟨(R u85 Z1507 85),Z5137,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨Z2189,Z5837,Z2189,Z2189⟩,⟨Z2988,Z7007,Z2988,Z2988⟩⟩,⟨⟨(R Z747 u11 11),Z4172,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R u96 Z1656 96),Z5309,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2327,Z6158,Z2327,Z2327⟩,⟨Z3120,Z7149,Z3120,Z3120⟩⟩,⟨⟨(R u85 Z1070 85),Z4821,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1875,Z5453,Z1875,Z1875⟩,⟨(R u48 Z2461 48),(R Z6428 u52 52),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3328,Z7486,Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z293,Z3642,Z7630,Z293⟩,⟨(R u74 Z1353 74),Z5012,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u48 Z2050 48),Z5696,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u118 (R Z2783 u117 117) 118),Z6898,(R u118 (R Z2783 u117 117) 118),(R u118 (R Z2783 u117 117) 118)⟩⟩,⟨⟨(R u75 Z556 75),Z3856,Z7815,(R u75 Z556 75)⟩,⟨(R u96 Z1549 96),Z5167,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2229,Z5895,Z2229,Z2229⟩,⟨(R (R Z3020 u51 51) u57 57),Z7069,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4431,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R Z1735 u50 50),Z5343,(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨Z2345,Z6316,Z2345,Z2345⟩,⟨(R Z3155 u117 117),Z7403,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨(R u85 Z1129 85),Z4867,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R (R Z1923 u69 69) u117 117),Z5493,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R u112 Z2480 112),(R Z6530 u89 89),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3384,(R (R Z7516 u52 52) u89 89),Z3384,Z3384⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37333 ok37333)
