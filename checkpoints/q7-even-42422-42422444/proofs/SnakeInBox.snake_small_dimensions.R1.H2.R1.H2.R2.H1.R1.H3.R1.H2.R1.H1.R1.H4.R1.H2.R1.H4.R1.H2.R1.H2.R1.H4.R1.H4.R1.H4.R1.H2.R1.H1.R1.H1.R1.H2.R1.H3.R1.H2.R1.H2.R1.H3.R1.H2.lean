import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1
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
private def s41264 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 3244315) (lf 9224416946743304585224) (lf 286731)) (node (lf 1035927981128999046) (lf 7896026197850478526480) (lf 1044943972181000242) (lf 1035927981128999046)) (node (lf 1630279) (lf 8855274917277769089064) (lf 1630279) (lf 1630279)) (node (lf 778321) (lf 1157502079175065608) (lf 778321) (lf 778321))) (node (node (lf 9887652997286160605194) (lf 3227975) (lf 9224479999337111142412) (lf 9887652997286160605194)) (node (lf 1450159) (lf 7822194189957278826520) (lf 1450159) (lf 1450159)) (node (lf 1679437) (lf 7600977387255553949740) (lf 1679437) (lf 1679437)) (node (lf 128108474212521) (lf 1157540562485264398) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 14295441555) (lf 3309943) (lf 1125984577425457174) (lf 14295441555)) (node (lf 135252682408119) (lf 6862945485923151052828) (lf 135252682408119) (lf 135252682408119)) (node (lf 48933972369477) (lf 7822338320538517733428) (lf 48933972369477) (lf 48933972369477)) (node (lf 66528440148023) (lf 1157560355171254308) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 10537361549) (lf 963865983540641827) (lf 8560181047596826542106) (lf 10537361549)) (node (lf 4228309023) (lf 6863008537417445982238) (lf 4228309023) (lf 4228309023)) (node (lf 67626341195859) (lf 8043735281518988918842) (lf 67626341195859) (lf 67626341195859)) (node (lf 2089087) (lf 7231754255613330292744) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1351813) (lf 3326245) (lf 891789696731103244) (lf 1351813)) (node (lf 92919941079177) (lf 9372026932528314974224) (lf 9076843027138708570180) (lf 92919941079177)) (node (lf 1646665) (lf 7896134297435675148328) (lf 1646665) (lf 1646665)) (node (lf 1810641) (lf 1157533965012746248) (lf 1810641) (lf 1810641))) (node (node (lf 25840603766799) (lf 3359055) (lf 7748326143371455447054) (lf 25840603766799)) (node (lf 3288702993) (lf 7822230218754297856024) (lf 3288702993) (lf 3288702993)) (node (lf 12322848423588720590862) (lf 9371927868729675431980) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 16174915757) (lf 108862456250390) (lf 16174915757) (lf 16174915757))) (node (node (lf 30238650343447) (lf 3441021) (lf 107756703334422) (lf 30238650343447)) (node (lf 12416639129) (lf 8043600157037493141532) (lf 12416639129) (lf 12416639129)) (node (lf 65427317907539) (lf 9298276004821570879540) (lf 65427317907539) (lf 65427317907539)) (node (lf 140204310192311) (lf 1157560355305472038) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 86441664369572614550798350) (lf 963883575726948387) (lf 882795691481907236) (lf 86441664369572614550798350)) (node (lf 516153) (lf 9371846796239801221150) (lf 516153) (lf 516153)) (node (lf 999920078253867162) (lf 9150512912042392404040) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 2105599) (lf 693629111150755848) (lf 2105599) (lf 2105599)))) (node (node (node (lf 1188989886728896521) (lf 3359023) (lf 7231862344203410636812) (lf 1188989886728896521)) (node (lf 12483674284) (lf 9371648634557661675544) (lf 12483674284) (lf 12483674284)) (node (lf 119310502125765) (lf 9372080988917983051816) (lf 119310502125765) (lf 119310502125765)) (node (lf 1990851) (lf 76969169657868) (lf 1990851) (lf 1990851))) (node (node (lf 113811198713999) (lf 3440993) (lf 8560036925811680657422) (lf 113811198713999)) (node (lf 11289668611578937106466) (lf 7822320290746845429784) (lf 11289668611578937106466) (lf 11289668611578937106466)) (node (lf 7583965257) (lf 7600959373956556062766) (lf 7583965257) (lf 7583965257)) (node (lf 17114652879) (lf 891801247240732698) (lf 17114652879) (lf 17114652879))) (node (node (lf 119309428007049) (lf 927820693310300176) (lf 1108000964973576214) (lf 119309428007049)) (node (lf 11585104751533025091610) (lf 7822338307344378200092) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 9076798002144061571270) (lf 9371846809433940754486) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1153058410315186392) (lf 141304022384690) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 1319057) (lf 6641512492847125954576) (lf 9076743930354720194596) (lf 1319057)) (node (lf 2105535) (lf 7379472340983537303592) (lf 2105535) (lf 2105535)) (node (lf 14832853197) (lf 9372026965513663807564) (lf 14832853197) (lf 14832853197)) (node (lf 3449251) (lf 6125057697579801018376) (lf 3449251) (lf 3449251)))) (node (node (node (lf 7379454313395251101828) (lf 3350935) (lf 1044912086343630860) (lf 7379454313395251101828)) (node (lf 11611185293) (lf 6715371531134182948888) (lf 11611185293) (lf 11611185293)) (node (lf 8560262142083443753096) (lf 7822239236948668891180) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16577781927) (lf 141296773808142) (lf 16577781927) (lf 16577781927))) (node (node (lf 82209907429036952849072140) (lf 3285391) (lf 9076689875064563744782) (lf 82209907429036952849072140)) (node (lf 31339772796967) (lf 9372080980121890029592) (lf 31339772796967) (lf 31339772796967)) (node (lf 185823237144659) (lf 9150404814656219037748) (lf 185823237144659) (lf 185823237144659)) (node (lf 16175145169) (lf 90168610930724) (lf 16175145169) (lf 16175145169))) (node (node (lf 120407194837147) (lf 878304192388087836) (lf 7748380193164053757978) (lf 120407194837147)) (node (lf 8389107741) (lf 9372062967922403770396) (lf 8389107741) (lf 8389107741)) (node (lf 8120901657) (lf 9372026953419035902006) (lf 8120901657) (lf 8120901657)) (node (lf 140204713140411) (lf 1157540566243360838) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 1026919682362613892) (lf 6346391609265000529936) (lf 7748524314949199642662) (lf 1026919682362613892)) (node (lf 46734412161093) (lf 7896017203845363302440) (lf 46734412161093) (lf 46734412161093)) (node (lf 6376054815) (lf 9372081014206750490710) (lf 6376054815) (lf 6376054815)) (node (lf 3375377) (lf 891787497708077064) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1597573) (lf 3391773) (lf 6124958620587021942796) (lf 1597573)) (node (lf 22542605918217) (lf 7600896307069098344464) (lf 1108000964973576242) (lf 22542605918217)) (node (lf 179226167279687) (lf 7527172394363048755240) (lf 179226167279687) (lf 179226167279687)) (node (lf 761889) (lf 141296371154952) (lf 761889) (lf 761889))) (node (node (lf 95118293082253) (lf 3408201) (lf 78068681195534) (lf 95118293082253)) (node (lf 1433767) (lf 6715398552731947221016) (lf 1433767) (lf 1433767)) (node (lf 114912724033677) (lf 9150503889449974857772) (lf 114912724033677) (lf 114912724033677)) (node (lf 136904835670185) (lf 1107963582316724238) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 12147957893) (lf 3424633) (lf 891802890870751254) (lf 12147957893)) (node (lf 1515577) (lf 6715389547731715719196) (lf 1515577) (lf 1515577)) (node (lf 6241820741) (lf 7822347327737772490804) (lf 6241820741) (lf 6241820741)) (node (lf 1684412239320891446) (lf 91270270042150) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 14832345229) (lf 1144014369366392867) (lf 9076743924857162055706) (lf 14832345229)) (node (lf 8523341855) (lf 8043600158137004769310) (lf 8523341855) (lf 8523341855)) (node (lf 8255135827) (lf 8855419042361449857082) (lf 8255135827) (lf 8255135827)) (node (lf 14093889002893308837950) (lf 9224002615577585745928) (lf 14093889002893308837950) (lf 14093889002893308837950)))) (node (node (node (lf 11208302727) (lf 3260711) (lf 1125976880844029964) (lf 11208302727)) (node (lf 101716168335497) (lf 6198808653873847435288) (lf 9076743949046417866822) (lf 101716168335497)) (node (lf 57729796874311) (lf 7896161319033439420456) (lf 57729796874311) (lf 57729796874311)) (node (lf 2105561) (lf 1044923633363648520) (lf 2105561) (lf 2105561))) (node (node (lf 43432789794827) (lf 3227987) (lf 6125057700878335901710) (lf 43432789794827)) (node (lf 7583703057) (lf 7527091320773662916632) (lf 7583703057) (lf 7583703057)) (node (lf 14966972615) (lf 9372062976718496792620) (lf 14966972615) (lf 14966972615)) (node (lf 16980222125) (lf 127554154201110) (lf 16980222125) (lf 16980222125))) (node (node (lf 1252030385236410391) (lf 3359103) (lf 135247849472022) (lf 1252030385236410391)) (node (lf 16711622837) (lf 9371765730346996776988) (lf 16711622837) (lf 16711622837)) (node (lf 65427317907527) (lf 7527109351664846848054) (lf 65427317907527) (lf 65427317907527)) (node (lf 9372063017957968232630) (lf 108862456250418) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 999887088878043278) (lf 1144031961552699427) (lf 1107975676205875236) (lf 999887088878043278)) (node (lf 499761) (lf 8043699237328807100446) (lf 499761) (lf 499761)) (node (lf 1126021967331868826) (lf 9371909869724328706120) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3162371) (lf 891787497707847688) (lf 3162371) (lf 3162371)))) (node (node (node (lf 110510650499207) (lf 3162419) (lf 9076536751577721241612) (lf 110510650499207)) (node (lf 1523886) (lf 6715326495137909162008) (lf 1523886) (lf 1523886)) (node (lf 114912455614601) (lf 7600842279266732589100) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638241445) (lf 891801246301208588) (lf 15638241445) (lf 15638241445))) (node (node (lf 783713206245908614) (lf 3539297) (lf 891790796242960398) (lf 783713206245908614)) (node (lf 1482805) (lf 7822338305145354944536) (lf 1482805) (lf 1482805)) (node (lf 14027448521) (lf 7822347324439237607470) (lf 14027448521) (lf 14027448521)) (node (lf 139654084739278) (lf 1044919782924886042) (lf 139654084739278) (lf 139654084739278))) (node (node (lf 32437673631771) (lf 878288798956634136) (lf 1126035154961088534) (lf 32437673631771)) (node (lf 16845889723) (lf 8043708243428550230044) (lf 16845889723) (lf 16845889723)) (node (lf 1108007568621101254) (lf 8043708257722201391158) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 1153058409375531192) (lf 1157533969039278148) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 1351717) (lf 7822104113566684741648) (lf 9224480012531250675748) (lf 1351717)) (node (lf 2105533) (lf 7895981175048344272936) (lf 2105533) (lf 2105533)) (node (lf 16980353237) (lf 9371927887421373104206) (lf 16980353237) (lf 16980353237)) (node (lf 3383707) (lf 7748371176069194350600) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1006739467) (lf 3473729) (lf 7748515293456293724172) (lf 1006739467)) (node (lf 1417357) (lf 7822176175558769311768) (lf 1417357) (lf 1417357)) (node (lf 7181393997) (lf 7379535393577343860780) (lf 7181393997) (lf 7181393997)) (node (lf 66528037642281) (lf 738668412871671822) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 114908697059469) (lf 3457393) (lf 9224317870850037137422) (lf 114908697059469)) (node (lf 34638307680295) (lf 6641539521041959993372) (lf 34638307680295) (lf 34638307680295)) (node (lf 133605092925651) (lf 7600896326860307644468) (lf 133605092925651) (lf 133605092925651)) (node (lf 137455464243410) (lf 882795695575695396) (lf 137455464243410) (lf 137455464243410))) (node (node (lf 120409073901723) (lf 878304192522305566) (lf 882790193923768346) (lf 120409073901723)) (node (lf 16980091067) (lf 7379454321087469649950) (lf 16980091067) (lf 16980091067)) (node (lf 14564384921) (lf 8043681238323460374586) (lf 14564384921) (lf 14564384921)) (node (lf 140204578660539) (lf 1157560357452955718) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 10846928735012546469922) (lf 7895918111459421437968) (lf 8560235097389424853030) (lf 10846928735012546469922)) (node (lf 178126521466949) (lf 9371756729744811786280) (lf 178126521466949) (lf 178126521466949)) (node (lf 14967070935) (lf 9298276025712291807322) (lf 14967070935) (lf 14967070935)) (node (lf 3522833) (lf 1125974681821003784) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 106662426886276) (lf 3522845) (lf 7748272099076415275020) (lf 106662426886276)) (node (lf 57728185999399) (lf 7822320286348798918672) (lf 1126035154961088562) (lf 57728185999399)) (node (lf 113812943986823) (lf 8043681228427855724584) (lf 113812943986823) (lf 113812943986823)) (node (lf 663585) (lf 1157515273314795528) (lf 663585) (lf 663585))) (node (node (lf 774704907479523460) (lf 3162443) (lf 1044913185855029262) (lf 774704907479523460)) (node (lf 105015105872015) (lf 7600842268271616311320) (lf 105015105872015) (lf 105015105872015)) (node (lf 13758931085) (lf 9371873825534146887724) (lf 13758931085) (lf 13758931085)) (node (lf 9150634525732254580904) (lf 90170758299670) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 14295670941) (lf 3187075) (lf 1125990074983677974) (lf 14295670941)) (node (lf 3825639465) (lf 6862972507520915324956) (lf 3825639465) (lf 3825639465)) (node (lf 121510330785989) (lf 9371900851529957670964) (lf 121510330785989) (lf 121510330785989)) (node (lf 136905775538359) (lf 1157532867514368038) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 34636696870935) (lf 981894683016511560) (lf 9224480007033692536858) (lf 34636696870935)) (node (lf 17114325179) (lf 7600896314765679738910) (lf 17114325179) (lf 17114325179)) (node (lf 138003542139091) (lf 9150666026733141884986) (lf 138003542139091) (lf 138003542139091)) (node (lf 17114783967) (lf 6124958618387998687240) (lf 17114783967) (lf 17114783967)))) (node (node (node (lf 13356032135) (lf 3457321) (lf 7231817308207136849932) (lf 13356032135)) (node (lf 128105521160329) (lf 6715317487938654404632) (lf 9224480031222948347974) (lf 128105521160329)) (node (lf 57729796874309) (lf 9371909852132142661672) (lf 57729796874309) (lf 57729796874309)) (node (lf 9445732885817342951584) (lf 1125988426656464904) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 9961593097067841052682) (lf 3391829) (lf 7748371179367729233934) (lf 9961593097067841052682)) (node (lf 16174686383) (lf 8043600154838469885976) (lf 16174686383) (lf 16174686383)) (node (lf 999913480378695822) (lf 7600869301964008489006) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 138554572898476) (lf 137449758998550) (lf 138554572898476) (lf 138554572898476))) (node (node (lf 1253401) (lf 3473791) (lf 1044942872669356054) (lf 1253401)) (node (lf 1531963) (lf 7822257242551085383708) (lf 1531963) (lf 1531963)) (node (lf 103367511432038939215052822) (lf 9297996782744185028662) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2039929) (lf 115457378631730) (lf 2039929) (lf 2039929))) (node (node (lf 1318945) (lf 1144046259834699888) (lf 8560172045895129923620) (lf 1318945)) (node (lf 1056825) (lf 8855419026968287068190) (lf 1056825) (lf 1056825)) (node (lf 6241869853) (lf 9372026963314640552008) (lf 6241869853) (lf 6241869853)) (node (lf 3227907) (lf 6125012661583527231496) (lf 3227907) (lf 3227907)))) (node (node (node (lf 110510650499205) (lf 3309875) (lf 7305658327697637818380) (lf 110510650499205)) (node (lf 1351112876781576228) (lf 7895918115857467949080) (lf 1351112876781576228) (lf 1351112876781576228)) (node (lf 128107132035269) (lf 7527082324569524437036) (lf 128107132035269) (lf 128107132035269)) (node (lf 1908967) (lf 1044923633632083980) (lf 1908967) (lf 1908967))) (node (node (lf 927837191354310790) (lf 3260771) (lf 1125977980355887118) (lf 927837191354310790)) (node (lf 3557187621) (lf 9371873814539030609944) (lf 3557187621) (lf 3557187621)) (node (lf 16174948557) (lf 9371900848231422787630) (lf 16174948557) (lf 16174948557)) (node (lf 139653413453998) (lf 1107974029354909722) (lf 139653413453998) (lf 139653413453998))) (node (node (lf 50029859659787) (lf 927825091356811288) (lf 7305649328194964455450) (lf 50029859659787)) (node (lf 4094124077) (lf 8043744272225569259548) (lf 4094124077) (lf 4094124077)) (node (lf 5973401673) (lf 8043744286519220420662) (lf 5973401673) (lf 5973401673)) (node (lf 68727731871803) (lf 1044942876494856260) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 1315079681179164706) (lf 9150269686876188377104) (lf 1044926379994791974) (lf 1315079681179164706)) (node (lf 1450145) (lf 7527055300772736909352) (lf 1450145) (lf 1450145)) (node (lf 16980353181) (lf 9372081009808703979598) (lf 16980353181) (lf 16980353181)) (node (lf 3326217) (lf 747672308289945608) (lf 3326217) (lf 3326217)))) (node (node (node (lf 122891) (lf 3178821) (lf 7748524300655548481548) (lf 122891)) (node (lf 1433647) (lf 9371702677753190219800) (lf 1433647) (lf 1433647)) (node (lf 6107553803) (lf 8043618180232095678508) (lf 6107553803) (lf 6107553803)) (node (lf 1621361844068098088) (lf 1157516373229092878) (lf 1621361844068098088) (lf 1621361844068098088))) (node (node (lf 7674638256168252850316) (lf 3178869) (lf 738675003700232214) (lf 7674638256168252850316)) (node (lf 65424633258007) (lf 7526983236581629083676) (lf 65424633258007) (lf 65424633258007)) (node (lf 120410953375891) (lf 9371783757939645825076) (lf 120410953375891) (lf 120410953375891)) (node (lf 8389304373) (lf 945846087204503585) (lf 8389304373) (lf 8389304373))) (node (node (lf 981886983952629915) (lf 954870333990141982) (lf 1107970178647736346) (lf 981886983952629915)) (node (lf 12684992669) (lf 6715389548831227346974) (lf 12684992669) (lf 12684992669)) (node (lf 16711885001) (lf 9371846811632964010042) (lf 16711885001) (lf 16711885001)) (node (lf 1135045111048782010) (lf 1157562557281550418) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 100617059377319) (lf 8043537100045640073232) (lf 9224416963235979001894) (lf 100617059377319)) (node (lf 125908377215173) (lf 7600878305864728363048) (lf 125908377215173) (lf 125908377215173)) (node (lf 14967038159) (lf 9372063014101892137072) (lf 14967038159) (lf 14967038159)) (node (lf 3326231) (lf 7748524298456525225992) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 13221568645) (lf 3178789) (lf 693631310174011404) (lf 13221568645)) (node (lf 89464347826477860678582280) (lf 8043708236831480463376) (lf 9224263857341322543172) (lf 89464347826477860678582280)) (node (lf 8486466157489772093634) (lf 7822338313941447966760) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1827025) (lf 88519813251080) (lf 1827025) (lf 1827025))) (node (node (lf 918828892453707908) (lf 3293515) (lf 6125012664882062114830) (lf 918828892453707908)) (node (lf 3288719401) (lf 6862999526919656341528) (lf 3288719401) (lf 3288719401)) (node (lf 5436465223) (lf 8043744281021662281772) (lf 5436465223) (lf 5436465223)) (node (lf 16980517093) (lf 10804936726) (lf 16980517093) (lf 16980517093))) (node (node (lf 954862087519273106) (lf 3309947) (lf 945847186716147734) (lf 954862087519273106)) (node (lf 8120639529) (lf 8043591149838238384156) (lf 8120639529) (lf 8120639529)) (node (lf 14832804037) (lf 9371927873127721943092) (lf 14832804037) (lf 14832804037)) (node (lf 136905775440055) (lf 1044926379994693665) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 34636696838159) (lf 963882483530252364) (lf 7748380198661611896868) (lf 34636696838159)) (node (lf 12819226783) (lf 9150422816960100646942) (lf 12819226783) (lf 12819226783)) (node (lf 122610245066907) (lf 9372080998813587701818) (lf 122610245066907) (lf 122610245066907)) (node (lf 1056895) (lf 7748272096877392019464) (lf 1056895) (lf 1056895)))) (node (node (node (lf 40133852274697) (lf 3440941) (lf 9076491715581447454732) (lf 40133852274697)) (node (lf 8560118005452542083208) (lf 7600761203478323494936) (lf 9224480049914646020200) (lf 8560118005452542083208)) (node (lf 99135164195684672269221896) (lf 9298239969427482083368) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1990885) (lf 725164211797442572) (lf 1990885) (lf 1990885))) (node (node (lf 96216999387271) (lf 3539287) (lf 747675606824828942) (lf 96216999387271)) (node (lf 11879653521) (lf 8043618169236979400728) (lf 11879653521) (lf 11879653521)) (node (lf 5436465169) (lf 7600896323561772761134) (lf 5436465169) (lf 5436465169)) (node (lf 16175128751) (lf 1157516374034399258) (lf 16175128751) (lf 16175128751))) (node (node (lf 10330573028833030774806) (lf 711647908310794256) (lf 1044943972181000214) (lf 10330573028833030774806)) (node (lf 34638576115739) (lf 9297996768450533867548) (lf 34638576115739) (lf 34638576115739)) (node (lf 122609976631495) (lf 7896107283534492270646) (lf 122609976631495) (lf 122609976631495)) (node (lf 113643749955258445145505848) (lf 135247849472033) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 270353) (lf 5756068777307456864272) (lf 8560181053094384680996) (lf 270353)) (node (lf 1564861) (lf 9372026940224896368670) (lf 1564861) (lf 1564861)) (node (lf 8389369933) (lf 8043708269816829296716) (lf 8389369933) (lf 8389369933)) (node (lf 3318163) (lf 7748326140072920563720) (lf 3318163) (lf 3318163)))) (node (node (node (lf 110512261177481) (lf 3391803) (lf 9224119711366920847372) (lf 110512261177481)) (node (lf 11879686309) (lf 9297870665461944008728) (lf 11879686309) (lf 11879686309)) (node (lf 128107668906121) (lf 9371756731943835041836) (lf 128107668906121) (lf 128107668906121)) (node (lf 2023655) (lf 1157560353560641548) (lf 2023655) (lf 2023655))) (node (node (lf 26939175854089) (lf 3211625) (lf 9076680867865308987406) (lf 26939175854089)) (node (lf 12416622757) (lf 9150566928849641881624) (lf 12416622757) (lf 12416622757)) (node (lf 16174948497) (lf 7379517383576880857140) (lf 16174948497) (lf 16174948497)) (node (lf 13577380161131920359472) (lf 747687708901818404) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 10404368998033204142090) (lf 1144021517937393688) (lf 9224110711864247484442) (lf 10404368998033204142090)) (node (lf 4094074909) (lf 9371927859933582409756) (lf 4094074909) (lf 4094074909)) (node (lf 8120901717) (lf 9150566945342316298294) (lf 8120901717) (lf 8120901717)) (node (lf 13946297033705294348346) (lf 1126007669787672644) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 125906229502117) (lf 6715317483540607893520) (lf 7748515307749944885286) (lf 125906229502117)) (node (lf 1614019) (lf 7379508369780556333096) (lf 1614019) (lf 1614019)) (node (lf 8523604059) (lf 9372062998708729348180) (lf 8523604059) (lf 8523604059)) (node (lf 3162383) (lf 8560036922513145774088) (lf 3162383) (lf 3162383)))) (node (node (node (lf 24740957921293) (lf 3293509) (lf 8560235083095773691916) (lf 24740957921293)) (node (lf 1360121175547961358) (lf 6862963498122637312024) (lf 1360121175547961358) (lf 1360121175547961358)) (node (lf 1486237360290627594) (lf 7822320301741961707564) (lf 1486237360290627594) (lf 1486237360290627594)) (node (lf 136905372803301) (lf 1157532865903755278) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1728659) (lf 3162487) (lf 891797393312530454) (lf 1728659)) (node (lf 135802102669479) (lf 8855148809891132719132) (lf 135802102669479) (lf 135802102669479)) (node (lf 8929188018558074372242) (lf 7896107282434980642868) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 204517484953652) (lf 1044925280483049505) (lf 204517484953652) (lf 204517484953652))) (node (node (lf 33537051025421) (lf 1144021518340046878) (lf 8560172040397571784730) (lf 33537051025421)) (node (lf 4228341815) (lf 6862972508620426952734) (lf 4228341815) (lf 4228341815)) (node (lf 6241869907) (lf 9371864826031473524794) (lf 6241869907) (lf 6241869907)) (node (lf 8389615677) (lf 5239505895649074839560) (lf 8389615677) (lf 8389615677))) (node (node (lf 127005875364007) (lf 8043591143241168617488) (lf 1044942872669356082) (lf 127005875364007)) (node (lf 7822338331541218279556) (lf 9150404808059149271080) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 14966972575) (lf 10805583894) (lf 14966972575) (lf 14966972575)) (node (lf 3473689) (lf 8560235080896750436360) (lf 3473689) (lf 3473689)))))) (node (node (node (node (node (lf 17314365450) (lf 3277083) (lf 9224479997138087886856) (lf 17314365450)) (node (lf 1035927981531652230) (lf 8043600150440423374864) (lf 1107994367903711282) (lf 1035927981531652230)) (node (lf 47834058006599) (lf 9150422822457658785832) (lf 47834058006599) (lf 47834058006599)) (node (lf 778273) (lf 725157614459142152) (lf 778273) (lf 778273))) (node (node (lf 9887797121270329483274) (lf 3260743) (lf 693632409685639182) (lf 9887797121270329483274)) (node (lf 11879702695) (lf 7895981166252251250712) (lf 11879702695) (lf 11879702695)) (node (lf 5167947789) (lf 7822338316140471222316) (lf 5167947789) (lf 5167947789)) (node (lf 136905372803273) (lf 1044923633766301710) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 12147990675) (lf 3342711) (lf 747687700647411734) (lf 12147990675)) (node (lf 135252279746726) (lf 7527028272577902870556) (lf 135252279746726) (lf 135252279746726)) (node (lf 6241820755) (lf 7896125296833490157620) (lf 6241820755) (lf 6241820755)) (node (lf 69826975031351) (lf 1125990074983677985) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 12684861595) (lf 981891933230809140) (lf 9076689881661633511450) (lf 12684861595)) (node (lf 8523341879) (lf 7527091324072197799966) (lf 8523341879) (lf 8523341879)) (node (lf 8255168603) (lf 9371900854828492554298) (lf 8255168603) (lf 8255168603)) (node (lf 69827243728991) (lf 7305541231908302716936) (lf 69827243728991) (lf 69827243728991)))) (node (node (node (lf 1613957) (lf 3162407) (lf 945832893064855564) (lf 1613957)) (node (lf 128104447402149) (lf 9372062961325334003728) (lf 9224416979728653418564) (lf 128104447402149)) (node (lf 48933166964805) (lf 8855364989270316662824) (lf 48933166964805) (lf 48933166964805)) (node (lf 2105565) (lf 945844441561317384) (lf 2105565) (lf 2105565))) (node (node (lf 43432789811215) (lf 3457359) (lf 8559982882616152113166) (lf 43432789811215)) (node (lf 7583703085) (lf 7896017195049270280216) (lf 7583703085) (lf 7583703085)) (node (lf 14027448519) (lf 9298239971626505338924) (lf 14027448519) (lf 14027448519)) (node (lf 16980418765) (lf 141300532297750) (lf 16980418765) (lf 16980418765))) (node (node (lf 47830836387863) (lf 3473789) (lf 108856349179926) (lf 47830836387863)) (node (lf 16711622839) (lf 8855256896282189807644) (lf 16711622839) (lf 16711622839)) (node (lf 65426781003847) (lf 9372062981116543303732) (lf 65426781003847) (lf 65426781003847)) (node (lf 135805189939383) (lf 1125991177113255974) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 86441664369572614550765582) (lf 963886881576763476) (lf 891802890870865956) (lf 86441664369572614550765582)) (node (lf 516145) (lf 7600977379558972555294) (lf 516145) (lf 516145)) (node (lf 9224371956933029675162) (lf 9371873840927309676616) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105597) (lf 738665108095549448) (lf 2105597) (lf 2105597)))) (node (node (node (lf 1188989886728962057) (lf 3440943) (lf 7305649320498383061004) (lf 1188989886728962057)) (node (lf 12483674284) (lf 6198817661073102192664) (lf 12483674284) (lf 12483674284)) (node (lf 128106595147973) (lf 6641611587432091074604) (lf 128106595147973) (lf 128106595147973)) (node (lf 133056343867586) (lf 88520081686540) (lf 133056343867586) (lf 133056343867586))) (node (node (lf 96217938911367) (lf 3473761) (lf 9076545759876487626766) (lf 96217938911367)) (node (lf 1378131176279400482) (lf 7896107267041817853976) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 5436416017) (lf 7822320302841473335342) (lf 5436416017) (lf 5436416017)) (node (lf 17114652847) (lf 1157533966220705818) (lf 17114652847) (lf 17114652847))) (node (node (lf 972878685320454280) (lf 963849490866135056) (lf 1126015363751493654) (lf 972878685320454280)) (node (lf 12685107355) (lf 8043699236229295472668) (lf 12685107355) (lf 12685107355)) (node (lf 999917878962176198) (lf 8043699250522946633782) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 1153058410315186360) (lf 891820483057057825) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 303139) (lf 6862873421732043227152) (lf 9224317882944665042980) (lf 303139)) (node (lf 1548473) (lf 7527046293573482151976) (lf 1548473) (lf 1548473)) (node (lf 16980353243) (lf 9372062994310682837068) (lf 16980353243) (lf 16980353243)) (node (lf 3482023) (lf 738665109035188232) (lf 3482023) (lf 3482023)))) (node (node (node (lf 7379454317793297612932) (lf 3375425) (lf 1107962482066341900) (lf 7379454317793297612932)) (node (lf 1417381) (lf 7379454317788934766616) (lf 1417381) (lf 1417381)) (node (lf 6107553869) (lf 8043600165833586163756) (lf 6107553869) (lf 6107553869)) (node (lf 15503777959) (lf 725164211931660302) (lf 15503777959) (lf 15503777959))) (node (node (lf 82209907429036952849072136) (lf 3375473) (lf 9224263827654508593166) (lf 82209907429036952849072136)) (node (lf 65424767508531) (lf 6198817663272125448220) (lf 65424767508531) (lf 65424767508531)) (node (lf 185823505580115) (lf 9371765743541136310324) (lf 185823505580115) (lf 185823505580115)) (node (lf 16846348531) (lf 141298250432548) (lf 16846348531) (lf 16846348531))) (node (node (lf 102814874558611) (lf 918820090991108124) (lf 8560036932408750424090) (lf 102814874558611)) (node (lf 12685107381) (lf 9372080982320913285148) (lf 12685107381) (lf 12685107381)) (node (lf 14564384981) (lf 9372062982216054931510) (lf 14564384981) (lf 14564384981)) (node (lf 139105067229403) (lf 1044943976006484038) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 1026919682631049348) (lf 6715326490739862650896) (lf 8560181054193896308774) (lf 1026919682631049348)) (node (lf 1459212463857270853) (lf 8043591156435308150824) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 8523604047) (lf 9150666044325327929434) (lf 8523604047) (lf 8523604047)) (node (lf 3440913) (lf 945830694041829384) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 1204359) (lf 3440925) (lf 639588116256112652) (lf 1204359)) (node (lf 57727112241189) (lf 8043618164838932889616) (lf 1126015363751493682) (lf 57727112241189)) (node (lf 179226167328839) (lf 7600959370658021179432) (lf 179226167328839) (lf 179226167328839)) (node (lf 729169) (lf 725164211529007112) (lf 729169) (lf 729169))) (node (node (lf 112710479126669) (lf 3424585) (lf 882783596853772302) (lf 112710479126669)) (node (lf 12819226767) (lf 6862972505321892069400) (lf 12819226767) (lf 12819226767)) (node (lf 14027432077) (lf 9371864818334892130348) (lf 14027432077) (lf 14027432077)) (node (lf 9150666052579048063176) (lf 1157560353694859278) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 14295441541) (lf 3449251) (lf 945846087204503574) (lf 14295441541)) (node (lf 3825655861) (lf 6862963500321660567580) (lf 3825655861) (lf 3825655861)) (node (lf 12544200349672429731908) (lf 8043708256622689763380) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 1684415537855774774) (lf 141298384650278) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 8117414157133615939724) (lf 1144021519950659638) (lf 9224317877447106904090) (lf 8117414157133615939724)) (node (lf 12819325111) (lf 9150404802561591132190) (lf 12819325111) (lf 12819325111)) (node (lf 6107586587) (lf 9150566947541339553850) (lf 6107586587) (lf 6107586587)) (node (lf 17114816759) (lf 639585915353808904) (lf 17114816759) (lf 17114816759)))) (node (node (node (lf 13355786375) (lf 3309863) (lf 6051225687487578062860) (lf 13355786375)) (node (lf 128105521160359) (lf 6346382606463792283672) (lf 9224317901636362715206) (lf 128105521160359)) (node (lf 44535120453641) (lf 8043735271623384268840) (lf 44535120453641) (lf 44535120453641)) (node (lf 1777825) (lf 1157552656710696968) (lf 1777825) (lf 1777825))) (node (node (lf 43433863536651) (lf 3277139) (lf 738668407570071566) (lf 43433863536651)) (node (lf 11879702701) (lf 7600878297068635340824) (lf 11879702701) (lf 11879702701)) (node (lf 122609439662223) (lf 9372080991117006307372) (lf 122609439662223) (lf 122609439662223)) (node (lf 138554573095116) (lf 141302814277654) (lf 138554573095116) (lf 138554573095116))) (node (node (lf 1252047977422454807) (lf 3383707) (lf 137447141163030) (lf 1252047977422454807)) (node (lf 12416524441) (lf 7379535384781250838556) (lf 12416524441) (lf 12416524441)) (node (lf 65427317907479) (lf 7822257256844736544822) (lf 65427317907479) (lf 65427317907479)) (node (lf 9150697582724241866934) (lf 141300532297778) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 999903581619609754) (lf 1144031966183538774) (lf 1125990074983792676) (lf 999903581619609754)) (node (lf 499745) (lf 8043708244528061857822) (lf 499745) (lf 499745)) (node (lf 6241869909) (lf 9298140907827865796680) (lf 6241869909) (lf 6241869909)) (node (lf 3187075) (lf 1044909887320145928) (lf 3187075) (lf 3187075)))) (node (node (node (lf 92919001325703) (lf 3195187) (lf 9224110704167666089996) (lf 92919001325703)) (node (lf 1417261) (lf 6862900447727854010392) (lf 1417261) (lf 1417261)) (node (lf 128107668906183) (lf 7822203208151649861676) (lf 128107668906183) (lf 128107668906183)) (node (lf 1876165) (lf 945844441829752844) (lf 1876165) (lf 1876165))) (node (node (lf 927828394321764486) (lf 3162467) (lf 945833992576712718) (lf 927828394321764486)) (node (lf 3825639475) (lf 7896125281440327368728) (lf 3825639475) (lf 3825639475)) (node (lf 16174948559) (lf 8043708253324154880046) (lf 16174948559) (lf 16174948559)) (node (lf 139654084739246) (lf 1044923634571608090) (lf 139654084739246) (lf 139654084739246))) (node (node (lf 50029859676187) (lf 783709901133471768) (lf 6125057707475405668378) (lf 50029859676187)) (node (lf 16845856923) (lf 9371873816738053865500) (lf 16845856923) (lf 16845856923)) (node (lf 1108007568553951430) (lf 8855364996966898057270) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2056315) (lf 945863684692525124) (lf 2056315) (lf 2056315))) (node (node (lf 29140078370853) (lf 7895891089861657165840) (lf 882796790993535014) (lf 29140078370853)) (node (lf 1515697) (lf 8043555127638289121320) (lf 1515697) (lf 1515697)) (node (lf 14832803997) (lf 9150666037728258162766) (lf 14832803997) (lf 14832803997)) (node (lf 3178761) (lf 8560027915313891016712) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1812045835) (lf 3506497) (lf 8560172032700990390284) (lf 1812045835)) (node (lf 11879686309) (lf 7895963151853741735960) (lf 11879686309) (lf 11879686309)) (node (lf 6107537419) (lf 7527109346167288709164) (lf 6107537419) (lf 6107537419)) (node (lf 62129453998121) (lf 1157515273717448718) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 97316510998665) (lf 3482023) (lf 9076842997451894620174) (lf 97316510998665)) (node (lf 65425170161715) (lf 6715326497336932417564) (lf 65425170161715) (lf 65425170161715)) (node (lf 133605361361107) (lf 7822257255745224917044) (lf 133605361361107) (lf 133605361361107)) (node (lf 8389599317) (lf 1157532867380150308) (lf 8389599317) (lf 8389599317))) (node (node (lf 120409073868947) (lf 900806791724818462) (lf 891797393312727066) (lf 120409073868947)) (node (lf 12685058221) (lf 7527028273677414498334) (lf 12685058221) (lf 12685058221)) (node (lf 14564368585) (lf 8855337977568157040698) (lf 14564368585) (lf 14564368585)) (node (lf 1144052860663513306) (lf 1157552661676752978) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 1324083581899038754) (lf 8043492064049366286352) (lf 9076743931454231822374) (lf 1324083581899038754)) (node (lf 117111747322053) (lf 6863008542915004121128) (lf 117111747322053) (lf 117111747322053)) (node (lf 14967070927) (lf 9372063002007264231514) (lf 14967070927) (lf 14967070927)) (node (lf 3211543) (lf 8560172030501967134728) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 9463472261) (lf 3359007) (lf 8559928838321111941132) (lf 9463472261)) (node (lf 57727112241161) (lf 9371846788543219826704) (lf 7748524331441874059332) (lf 57727112241161)) (node (lf 127008023060679) (lf 9150485872852442087464) (lf 127008023060679) (lf 127008023060679)) (node (lf 106390194915959185433296928) (lf 747672307484598280) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 918820095555379332) (lf 3195211) (lf 1107963581577740302) (lf 918820095555379332)) (node (lf 12819226791) (lf 7822203197156533583896) (lf 12819226791) (lf 12819226791)) (node (lf 14832738445) (lf 7896161321232462676012) (lf 14832738445) (lf 14832738445)) (node (lf 9150666052579047833768) (lf 141298250317846) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 14295670917) (lf 3219847) (lf 91262820859926) (lf 14295670917)) (node (lf 3825639449) (lf 7822203199355556839452) (lf 3825639449) (lf 3825639449)) (node (lf 14832804051) (lf 8043744285419708792884) (lf 14832804051) (lf 14832804051)) (node (lf 140204444672231) (lf 891803996489564198) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 52228882915351) (lf 1117002666804314147) (lf 747687701452734500) (lf 52228882915351)) (node (lf 12819292335) (lf 7896044219945569435678) (lf 12819292335) (lf 12819292335)) (node (lf 121510733439131) (lf 9298239979323086733370) (lf 121510733439131) (lf 121510733439131)) (node (lf 17114783935) (lf 639585917232857096) (lf 17114783935) (lf 17114783935)))) (node (node (node (lf 891803995215036551) (lf 3506473) (lf 7305604284502109274124) (lf 891803995215036551)) (node (lf 6789194545579406164104) (lf 6862891440528599253016) (lf 9076843034835289964626) (lf 6789194545579406164104)) (node (lf 57730333745221) (lf 9150566937645734903848) (lf 57730333745221) (lf 57730333745221)) (node (lf 876579) (lf 725157614727577612) (lf 876579) (lf 876579))) (node (node (lf 9961593105863934074890) (lf 3424597) (lf 8560027918612425900046) (lf 9961593105863934074890)) (node (lf 11879686313) (lf 9371765728147973521432) (lf 11879686313) (lf 11879686313)) (node (lf 5436465229) (lf 7822230230848925761582) (lf 5436465229) (lf 5436465229)) (node (lf 138553767592108) (lf 738675003700289562) (lf 138553767592108) (lf 138553767592108))) (node (node (lf 48929945346057) (lf 3506559) (lf 1107993268392067094) (lf 48929945346057)) (node (lf 33539064487963) (lf 8043618171436002656284) (lf 33539064487963) (lf 33539064487963)) (node (lf 119311441748167) (lf 9371783759039157452854) (lf 119311441748167) (lf 119311441748167)) (node (lf 8121147497) (lf 141301337702450) (lf 8121147497) (lf 8121147497))) (node (node (lf 270367) (lf 1144050657881211000) (lf 9076680879959936892964) (lf 270367)) (node (lf 401441) (lf 9150566932148176764958) (lf 401441) (lf 401441)) (node (lf 6241820749) (lf 9298276015816687157320) (lf 6241820749) (lf 6241820749)) (node (lf 3252619) (lf 693629112761401352) (lf 3252619) (lf 3252619)))) (node (node (node (lf 110512261111941) (lf 3326259) (lf 7748380185467472363532) (lf 110512261111941)) (node (lf 1351112876781576204) (lf 8043492068447412797464) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 114912455598217) (lf 7600869300864496861228) (lf 114912455598217) (lf 114912455598217)) (node (lf 16577798375) (lf 1044912088021794828) (lf 16577798375) (lf 16577798375))) (node (node (lf 1187857) (lf 3309923) (lf 7305793436785970806798) (lf 1187857)) (node (lf 3825639461) (lf 9371900836136794882072) (lf 3825639461) (lf 3825639461)) (node (lf 14027432081) (lf 9372026949020989390894) (lf 14027432081) (lf 14027432081)) (node (lf 1974385) (lf 1157560354500165658) (lf 1974385) (lf 1974385))) (node (node (lf 50031738740763) (lf 954870333587488792) (lf 7748371185964799000602) (lf 50031738740763)) (node (lf 4094124061) (lf 8855419025868775440412) (lf 4094124061) (lf 4094124061)) (node (lf 8120901719) (lf 8855401025763917086774) (lf 8120901719) (lf 8120901719)) (node (lf 69827243630651) (lf 1157552660737228868) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 1315079681447600162) (lf 9297843639466133225488) (lf 1107976775717503014) (lf 1315079681447600162)) (node (lf 2105521) (lf 7600842277067709333544) (lf 2105521) (lf 2105521)) (node (lf 1826911) (lf 9371909876321398472788) (lf 1826911) (lf 1826911)) (node (lf 3178765) (lf 7231871349203642138632) (lf 3178765) (lf 3178765)))) (node (node (node (lf 221195) (lf 3195205) (lf 8560181039900245147660) (lf 221195)) (node (lf 26941189316623) (lf 6420241640352802766872) (lf 26941189316623) (lf 26941189316623)) (node (lf 7181295627) (lf 9371783753541599313964) (lf 7181295627) (lf 7181295627)) (node (lf 1621357445551554600) (lf 88520215904270) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 7674638256168252850312) (lf 3277173) (lf 747682203089190934) (lf 7674638256168252850312)) (node (lf 65425170161703) (lf 7600770212876601507868) (lf 65425170161703) (lf 65425170161703)) (node (lf 133605092909203) (lf 7527172400960118521908) (lf 133605092909203) (lf 133605092909203)) (node (lf 204517485248596) (lf 945846092506480676) (lf 204517485248596) (lf 204517485248596))) (node (node (lf 981886983818403986) (lf 963857187447529502) (lf 1125984577425653786) (lf 981886983818403986)) (node (lf 16980091053) (lf 6862963501421172195358) (lf 16980091053) (lf 16980091053)) (node (lf 14564270233) (lf 7822338323837052616762) (lf 14564270233) (lf 14564270233)) (node (lf 1144052310303523002) (lf 1157560359734657128) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 96218610196615) (lf 7379472327789397770256) (lf 9224480013630762303526) (lf 96218610196615)) (node (lf 117111747289221) (lf 7822239234749645635624) (lf 117111747289221) (lf 117111747289221)) (node (lf 17114587351) (lf 9372081028500401651824) (lf 17114587351) (lf 17114587351)) (node (lf 3375385) (lf 8560181037701221892104) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1155205) (lf 3195173) (lf 738667307118805004) (lf 1155205)) (node (lf 89464347826477860678565896) (lf 9371873810140984098832) (lf 8560235113882099269700) (lf 89464347826477860678565896)) (node (lf 8486430125394151096454) (lf 7896125290236420390952) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2105567) (lf 882794046778015752) (lf 2105567) (lf 2105567))) (node (node (lf 1171471) (lf 3342667) (lf 693632411296284686) (lf 1171471)) (node (lf 3288719377) (lf 7379508360984463310872) (lf 3288719377) (lf 3288719377)) (node (lf 6375989319) (lf 9371909854331165917228) (lf 6375989319) (lf 6375989319)) (node (lf 16175112365) (lf 17247387670) (lf 16175112365) (lf 16175112365))) (node (node (lf 954862087250788484) (lf 3375485) (lf 1044926379994693654) (lf 954862087250788484)) (node (lf 8120639513) (lf 6863008536317934354460) (lf 8120639513) (lf 8120639513)) (node (lf 990910679573217476) (lf 9150666023434607001652) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 136905775308983) (lf 1044926383820439590) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 52228882882575) (lf 981896882039767116) (lf 8560036937906308562980) (lf 52228882882575)) (node (lf 17114325167) (lf 9297996769550045495326) (lf 17114325167) (lf 17114325167)) (node (lf 138003676356763) (lf 7822338331533634011208) (lf 138003676356763) (lf 138003676356763)) (node (lf 1056893) (lf 8559928836122088685576) (lf 1056893) (lf 1056893)))) (node (node (node (lf 40134926016521) (lf 3457325) (lf 9224065668171392303116) (lf 40134926016521)) (node (lf 8560118009301034123400) (lf 7895909108658213191704) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 99135754527527676485877768) (lf 9372026945722454507560) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1876163) (lf 738678858970333196) (lf 1876163) (lf 1876163))) (node (node (lf 113809185431687) (lf 3318163) (lf 7231871352502177021966) (lf 113809185431687)) (node (lf 16174686377) (lf 9371783742546483036184) (lf 16174686377) (lf 16174686377)) (node (lf 5436448841) (lf 7822257252446690033710) (lf 5436448841) (lf 5436448841)) (node (lf 17114734799) (lf 88521021210650) (lf 17114734799) (lf 17114734799))) (node (node (lf 84628054252200188107210760) (lf 878288798419763216) (lf 1107994367903711254) (lf 84628054252200188107210760)) (node (lf 67624193450011) (lf 9371783744745506291740) (lf 67624193450011) (lf 67624193450011)) (node (lf 135804653068499) (lf 8043681236124437119030) (lf 135804653068499) (lf 135804653068499)) (node (lf 136905775456473) (lf 135250735710258) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1319071) (lf 5829855753602429288464) (lf 9076689887159191650340) (lf 1319071)) (node (lf 1564857) (lf 9298275992726942973982) (lf 1564857) (lf 1564857)) (node (lf 6241755165) (lf 8043735291414593568844) (lf 6241755165) (lf 6241755165)) (node (lf 3326211) (lf 8559982879317617229832) (lf 3326211) (lf 3326211)))) (node (node (node (lf 110512261243017) (lf 3473723) (lf 882782497342373900) (lf 110512261243017)) (node (lf 11879686285) (lf 6346436649659320827928) (lf 11879686285) (lf 11879686285)) (node (lf 8560262142083443769540) (lf 6863008545114027376684) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1892551) (lf 1125988426924900364) (lf 1892551) (lf 1892551))) (node (node (lf 26939175837705) (lf 3260777) (lf 9224254820455253835790) (lf 26939175837705)) (node (lf 12685058213) (lf 9298239960631389061144) (lf 12685058213) (lf 12685058213)) (node (lf 1728595) (lf 7527091336166825705524) (lf 1728595) (lf 1728595)) (node (lf 1974505) (lf 1157516374705487908) (lf 1974505) (lf 1974505))) (node (node (lf 10404369013426366930954) (lf 878288799225069596) (lf 747682203894595610) (lf 10404369013426366930954)) (node (lf 8389107765) (lf 9298239962830412316700) (lf 8389107765) (lf 8389107765)) (node (lf 5973385241) (lf 9298140897932261146678) (lf 5973385241) (lf 5973385241)) (node (lf 13946306040904549089338) (lf 1157562556342026308) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 810742502202318980) (lf 6862891436130552741904) (lf 8560172046994641551398) (lf 810742502202318980)) (node (lf 1630403) (lf 7527082322370501181480) (lf 1630403) (lf 1630403)) (node (lf 6376087583) (lf 9372081013107238862932) (lf 6376087583) (lf 6376087583)) (node (lf 3211535) (lf 9076545756577952743432) (lf 3211535) (lf 3211535)))) (node (node (node (lf 42333143965709) (lf 3342661) (lf 9076743917160580661260) (lf 42333143965709)) (node (lf 11142112670088899641358) (lf 7379472332187444281368) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 1486246156383649802) (lf 7896107278036934131756) (lf 1486246156383649802) (lf 1486246156383649802)) (node (lf 132506789388489) (lf 891801246435426318) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 14161240211) (lf 3211639) (lf 945840589646282774) (lf 14161240211)) (node (lf 135802505322663) (lf 9150296715071022415900) (lf 135802505322663) (lf 135802505322663)) (node (lf 8929206032956583854226) (lf 9150485879449511854132) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 2023543) (lf 1044925284308811812) (lf 2023543) (lf 2023543))) (node (node (lf 10478020867438799962124) (lf 981891932425502760) (lf 9076680874462378754074) (lf 10478020867438799962124)) (node (lf 4228341807) (lf 7527055295275178770462) (lf 4228341807) (lf 4228341807)) (node (lf 51133398278171) (lf 8043708259921224646714) (lf 51133398278171) (lf 51133398278171)) (node (lf 14020102025499227422780) (lf 6051162634893771505672) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 819750800968704134) (lf 6863008529720864587792) (lf 1107993268392067122) (lf 819750800968704134)) (node (lf 8412634141899923931268) (lf 9371765736944066543656) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 17114587295) (lf 88521021857818) (lf 17114587295) (lf 17114587295)) (node (lf 3490073) (lf 9076743914961557405704) (lf 3490073) (lf 3490073)))))) (node (node (node (node (node (lf 1106053) (lf 3293467) (lf 5682236762817187397644) (lf 1106053)) (node (lf 1384489) (lf 9150404794865009737744) (lf 1126008766681628722) (lf 1384489)) (node (lf 1468220762757857351) (lf 9297996775047603634216) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 761945) (lf 1157503178686709768) (lf 761945) (lf 761945))) (node (node (lf 9887797121271134789642) (lf 3293511) (lf 738668406630432782) (lf 9887797121271134789642)) (node (lf 12819226791) (lf 9371720692151699734552) (lf 12819226791) (lf 12819226791)) (node (lf 12249052440094493409292) (lf 7896125292435443646508) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 136905372803241) (lf 1157552657113350158) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 14295670931) (lf 3375481) (lf 90163309215766) (lf 14295670931)) (node (lf 1107989974287311014) (lf 8043537106642709839900) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 5704933445) (lf 8043699249423435006004) (lf 5704933445) (lf 5704933445)) (node (lf 1684415537923154006) (lf 1125990077601628196) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 14832345243) (lf 963877534855512118) (lf 9224263834251578359834) (lf 14832345243)) (node (lf 4228243487) (lf 7600878300367170224158) (lf 4228243487) (lf 4228243487)) (node (lf 6376087579) (lf 8043744288718243676218) (lf 6376087579) (lf 6376087579)) (node (lf 115457138711704186634616894) (lf 7748263089678137262088) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 13221798021) (lf 3211559) (lf 1044912086343401484) (lf 13221798021)) (node (lf 97318121824393) (lf 9372080975723843518480) (lf 9224480030123436720196) (lf 97318121824393)) (node (lf 57729259987013) (lf 9150512894450206359592) (lf 57729259987013) (lf 57729259987013)) (node (lf 1810593) (lf 1157540562082611208) (lf 1810593) (lf 1810593))) (node (node (lf 43433863553039) (lf 3162451) (lf 9076491716680959082510) (lf 43433863553039)) (node (lf 3288670225) (lf 9371756720948718764056) (lf 3288670225) (lf 3288670225)) (node (lf 114912858267791) (lf 9372026947921477763116) (lf 114912858267791) (lf 114912858267791)) (node (lf 16980418733) (lf 115459526115350) (lf 16980418733) (lf 16980418733))) (node (node (lf 47832447000599) (lf 3506557) (lf 115454224252950) (lf 47832447000599)) (node (lf 12416622761) (lf 9150404801462079504412) (lf 12416622761) (lf 12416622761)) (node (lf 47834326425623) (lf 9372080995515052818484) (lf 47834326425623) (lf 47834326425623)) (node (lf 9372063017957968363734) (lf 1157562554328760358) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 122606218076303) (lf 1144030866671910996) (lf 945846087204618276) (lf 122606218076303)) (node (lf 516129) (lf 7822338308443889827870) (lf 516129) (lf 516129)) (node (lf 1126021967399051418) (lf 9150539933640156676168) (lf 1126021967399051418) (lf 1126021967399051418)) (node (lf 2105593) (lf 747672307484508168) (lf 2105593) (lf 2105593)))) (node (node (node (lf 84122371432583) (lf 3457327) (lf 7748371178268217606156) (lf 84122371432583)) (node (lf 1425580) (lf 6346391613663047041048) (lf 1425580) (lf 1425580)) (node (lf 110514274869385) (lf 7379481350381815316524) (lf 110514274869385) (lf 110514274869385)) (node (lf 1908965) (lf 76974471397388) (lf 1908965) (lf 1908965))) (node (node (lf 113810124955783) (lf 3490145) (lf 9224119712466432475150) (lf 113810124955783)) (node (lf 1378133375302656034) (lf 8043681219631762702360) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 7583965201) (lf 9371846805035894243374) (lf 7583965201) (lf 7583965201)) (node (lf 15503843503) (lf 945844442769276954) (lf 15503843503) (lf 15503843503))) (node (node (lf 1269787) (lf 981891930814890000) (lf 1108013059601661974) (lf 1269787)) (node (lf 16845873339) (lf 9150503880653881835548) (lf 16845873339) (lf 16845873339)) (node (lf 1108007568621101266) (lf 9371864823832450269238) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 1153058410315055288) (lf 891820489163980868) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 319523) (lf 7379382255796850196496) (lf 9076843009546522525732) (lf 319523)) (node (lf 1548465) (lf 7600833269868454576168) (lf 1548465) (lf 1548465)) (node (lf 14832853149) (lf 9372081008709192351820) (lf 14832853149) (lf 14832853149)) (node (lf 3514795) (lf 7231862342004387381256) (lf 3514795) (lf 3514795)))) (node (node (node (lf 7379454317793767399558) (lf 3408193) (lf 1125976880844259340) (lf 7379454317793767399558)) (node (lf 12684992653) (lf 7527028270378879615000) (lf 12684992653) (lf 12684992653)) (node (lf 7181295693) (lf 9150404810258172526636) (lf 7181295693) (lf 7181295693)) (node (lf 1908841) (lf 738668406630522894) (lf 1908841) (lf 1908841))) (node (node (lf 82209907429036952849055752) (lf 3408241) (lf 8560235084195285319694) (lf 82209907429036952849055752)) (node (lf 31339772698647) (lf 6346391615862070296604) (lf 31339772698647) (lf 31339772698647)) (node (lf 185823505596499) (lf 7379535397975390371892) (lf 185823505596499) (lf 185823505596499)) (node (lf 16577880275) (lf 882795691481792545) (lf 16577880275) (lf 16577880275))) (node (node (lf 120409073885339) (lf 981891931620196380) (lf 9076545766473557393434) (lf 120409073885339)) (node (lf 12685107373) (lf 6715371534432717832222) (lf 12685107373) (lf 12685107373)) (node (lf 14564384969) (lf 9372080996614564446262) (lf 14564384969) (lf 14564384969)) (node (lf 139105067229371) (lf 1157552660871446598) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 1368103) (lf 6862900443329807499280) (lf 9076689888258703278118) (lf 1368103)) (node (lf 178125984563269) (lf 9150395800859894513704) (lf 178125984563269) (lf 178125984563269)) (node (lf 6375989279) (lf 9298239996915272777818) (lf 6375989279) (lf 6375989279)) (node (lf 3457297) (lf 1044909887320375304) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1597575) (lf 3473693) (lf 7231763265011608305676) (lf 1597575)) (node (lf 26940786663433) (lf 7527172381168909221904) (lf 1108013059601662002) (lf 26940786663433)) (node (lf 118211393167559) (lf 7822320299542938452008) (lf 118211393167559) (lf 118211393167559)) (node (lf 1056857) (lf 738665108095639560) (lf 1056857) (lf 1056857))) (node (node (lf 112711552868493) (lf 3457353) (lf 891790796242731022) (lf 112711552868493)) (node (lf 1564847) (lf 7379481339386699038744) (lf 1564847) (lf 1564847)) (node (lf 14832738501) (lf 7822347323339725979692) (lf 14832738501) (lf 14832738501)) (node (lf 9150666052579048063144) (lf 88521021014038) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 14295670937) (lf 3473785) (lf 1044925280483049494) (lf 14295670937)) (node (lf 3825655849) (lf 8043555121041219354652) (lf 3825655849) (lf 3825655849)) (node (lf 119311307530437) (lf 9371873829932193398836) (lf 119311307530437) (lf 119311307530437)) (node (lf 140204444672243) (lf 882796790993436705) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 1302559) (lf 981891933633462330) (lf 9076843004048964386842) (lf 1302559)) (node (lf 12819325103) (lf 7379535385880762466334) (lf 12819325103) (lf 12819325103)) (node (lf 67626072694811) (lf 9298140900131284402234) (lf 67626072694811) (lf 67626072694811)) (node (lf 17114816735) (lf 5682236760618164142088) (lf 17114816735) (lf 17114816735)))) (node (node (node (lf 11208351879) (lf 3326247) (lf 6125012663782550487052) (lf 11208351879)) (node (lf 128104447402121) (lf 6420169582758764707864) (lf 9076843028238220197958) (lf 128104447402121)) (node (lf 57730333745223) (lf 9371900844932887904296) (lf 57730333745223) (lf 57730333745223)) (node (lf 2105553) (lf 1107974028146950152) (lf 2105553) (lf 2105553))) (node (node (lf 43433863667727) (lf 3293523) (lf 7231862345302922264590) (lf 43433863667727)) (node (lf 11879702697) (lf 7822239225953552613400) (lf 11879702697) (lf 11879702697)) (node (lf 13893165199) (lf 7379508373079091216430) (lf 13893165199) (lf 13893165199)) (node (lf 138554573095084) (lf 135250735710230) (lf 138554573095084) (lf 138554573095084))) (node (node (lf 1252047979033067543) (lf 3408255) (lf 891820483057057814) (lf 1252047979033067543)) (node (lf 16711622825) (lf 7527109337371195686940) (lf 16711622825) (lf 16711622825)) (node (lf 65426780905495) (lf 7896044233139708969014) (lf 65426780905495) (lf 65426780905495)) (node (lf 9372063017957162926262) (lf 115454224252961) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 8191210140627843104910) (lf 1135026965952036954) (lf 7305793448880598712356) (lf 8191210140627843104910)) (node (lf 466993) (lf 8043735266125826129950) (lf 466993) (lf 466993)) (node (lf 6241869901) (lf 9371927884122838220872) (lf 6241869901) (lf 6241869901)) (node (lf 3195139) (lf 1125974681820774408) (lf 3195139) (lf 3195139)))) (node (node (node (lf 110511187370119) (lf 3227955) (lf 747674507313201164) (lf 110511187370119)) (node (lf 26941055082509) (lf 7379409281792660979736) (lf 26941055082509) (lf 26941055082509)) (node (lf 119310502125705) (lf 9371729710346070769708) (lf 119310502125705) (lf 119310502125705)) (node (lf 1876133) (lf 1157540562351046668) (lf 1876133) (lf 1876133))) (node (node (lf 927837190414786694) (lf 3195235) (lf 1044913185855258638) (lf 927837190414786694)) (node (lf 33538661834789) (lf 9371864807339775852568) (lf 33538661834789) (lf 33538661834789)) (node (lf 14027448465) (lf 9371873826633658515502) (lf 14027448465) (lf 14027448465)) (node (lf 131956832059566) (lf 1044919784603189274) (lf 131956832059566) (lf 131956832059566))) (node (node (lf 50031738724379) (lf 900827138058944536) (lf 738675004639838234) (lf 50031738724379)) (node (lf 1126004373065261210) (lf 8043735265026314502172) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 1777753) (lf 9150512902146787754038) (lf 1777753) (lf 1777753)) (node (lf 69827377979483) (lf 945863682545041476) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 10773132750418941878306) (lf 8043465042451602014224) (lf 891803990382493734) (lf 10773132750418941878306)) (node (lf 1515681) (lf 9297933724652820332584) (lf 1515681) (lf 1515681)) (node (lf 16980353229) (lf 9372026966613175435342) (lf 16980353229) (lf 16980353229)) (node (lf 3211529) (lf 9076536749378697986056) (lf 3211529) (lf 3211529)))) (node (node (node (lf 106507) (lf 3522881) (lf 9076680866765797359628) (lf 106507)) (node (lf 11879686285) (lf 8043537104443686584344) (lf 11879686285) (lf 11879686285)) (node (lf 7181279243) (lf 7600896322462261133356) (lf 7181279243) (lf 7181279243)) (node (lf 66527500509225) (lf 747675606019481614) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 114910844559497) (lf 3506545) (lf 9224416950041839468558) (lf 114910844559497)) (node (lf 30239992635415) (lf 6862900449926877265948) (lf 30239992635415) (lf 30239992635415)) (node (lf 120410819158163) (lf 7896044232040197341236) (lf 120410819158163) (lf 120410819158163)) (node (lf 8389599285) (lf 891802890870751265) (lf 8389599285) (lf 8389599285))) (node (node (lf 837756402579759250) (lf 900827138461597726) (lf 945840589646479386) (lf 837756402579759250)) (node (lf 12685058205) (lf 7895963155152276619294) (lf 12685058205) (lf 12685058205)) (node (lf 16711885013) (lf 9150485882748046737466) (lf 16711885013) (lf 16711885013)) (node (lf 1144052860663513274) (lf 1108000967859552338) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 1324087979945549858) (lf 6715371526736136437776) (lf 9224317884044176670758) (lf 1324087979945549858)) (node (lf 125907840344261) (lf 7379517376979811090472) (lf 125907840344261) (lf 125907840344261)) (node (lf 17114587355) (lf 9372081016405773746266) (lf 17114587355) (lf 17114587355)) (node (lf 3277079) (lf 9076680864566774104072) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1122437) (lf 3490079) (lf 9076437672385918910476) (lf 1122437)) (node (lf 57727112224777) (lf 7822338300747308433424) (lf 8560181070686570725444) (lf 57727112224777)) (node (lf 118210990497927) (lf 9371846801737359360040) (lf 118210990497927) (lf 118210990497927)) (node (lf 1827037) (lf 747686057956655112) (lf 1827037) (lf 1827037))) (node (node (lf 918828891648401540) (lf 3244363) (lf 1125977980355657742) (lf 918828891648401540)) (node (lf 11745419407) (lf 9371729699350954491928) (lf 11745419407) (lf 11745419407)) (node (lf 990906280989720716) (lf 8043735273822407524396) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 9150666052578913616040) (lf 91270269943830) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 810733705035399300) (lf 3244411) (lf 882796790993436694) (lf 810733705035399300)) (node (lf 8120639541) (lf 8043564128240474112028) (lf 8120639541) (lf 8120639541)) (node (lf 14295916741) (lf 9371909858729212428340) (lf 14295916741) (lf 14295916741)) (node (lf 140204444672215) (lf 1157533967026012198) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 52228882915343) (lf 1144024269602144328) (lf 7231871364596804927524) (lf 52228882915343)) (node (lf 12819292319) (lf 8043618172535514284062) (lf 12819292319) (lf 12819292319)) (node (lf 138003542139035) (lf 9298276008120105762874) (lf 138003542139035) (lf 138003542139035)) (node (lf 9445881521099733975230) (lf 7231763262812585050120) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1122313) (lf 3375405) (lf 7748326142271943819276) (lf 1122313)) (node (lf 8560118009301034123428) (lf 7379400274593406222360) (lf 9224416987425234813010) (lf 8560118009301034123428)) (node (lf 57729259970569) (lf 9298140890235679752232) (lf 57729259970569) (lf 57729259970569)) (node (lf 23757406242) (lf 1157503178955145228) (lf 23757406242) (lf 23757406242))) (node (node (lf 9961593105864873598986) (lf 3359063) (lf 9076536752677232869390) (lf 9961593105864873598986)) (node (lf 11879686289) (lf 7600896311467144855576) (lf 11879686289) (lf 11879686289)) (node (lf 5436465225) (lf 9371756733043346669614) (lf 5436465225) (lf 5436465225)) (node (lf 17114734823) (lf 738678859909857306) (lf 17114734823) (lf 17114734823))) (node (node (lf 10330428900450345598984) (lf 3539327) (lf 1126007667169984534) (lf 10330428900450345598984)) (node (lf 67624059232307) (lf 8855274910680699322396) (lf 67624059232307) (lf 67624059232307)) (node (lf 135804250415315) (lf 7600959378354602573878) (lf 135804250415315) (lf 135804250415315)) (node (lf 8121147481) (lf 127554154201138) (lf 8121147481) (lf 8121147481))) (node (node (lf 270365) (lf 1144052852273938467) (lf 9224254832549881741348) (lf 270365)) (node (lf 1056817) (lf 9298140884738121613342) (lf 1056817) (lf 1056817)) (node (lf 8389369941) (lf 9372062992111659581512) (lf 8389369941) (lf 8389369941)) (node (lf 3260675) (lf 7231817306008113594376) (lf 3260675) (lf 3260675)))) (node (node (node (lf 92919001391241) (lf 3391797) (lf 8560036924712169029644) (lf 92919001391241)) (node (lf 1351112876580175884) (lf 8855148807692109463576) (lf 1351112876580175884) (lf 1351112876580175884)) (node (lf 128107668906181) (lf 7822230229749414133804) (lf 128107668906181) (lf 128107668906181)) (node (lf 15638257863) (lf 1157552656979132428) (lf 15638257863) (lf 15638257863))) (node (node (lf 9346855575561) (lf 3342691) (lf 7748515294555805351950) (lf 9346855575561)) (node (lf 4094074917) (lf 9371909843336049639448) (lf 4094074917) (lf 4094074917)) (node (lf 16174948553) (lf 9372080992216517935150) (lf 16174948553) (lf 16174948553)) (node (lf 1657395039200477232) (lf 1125988427864424474) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 50031738707979) (lf 963877532842246168) (lf 8560027925209495666714) (lf 50031738707979)) (node (lf 8389107771) (lf 9150566931048665137180) (lf 8389107771) (lf 8389107771)) (node (lf 5973401625) (lf 9150548930943806783542) (lf 5973401625) (lf 5973401625)) (node (lf 69827243499579) (lf 1107993268392067105) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 99517413531813) (lf 9371630615761105649680) (lf 1125991174495420454) (lf 99517413531813)) (node (lf 2105505) (lf 7822203205952626606120) (lf 2105505) (lf 2105505)) (node (lf 6376087639) (lf 9371927890719907987540) (lf 6376087639) (lf 6376087639)) (node (lf 3244301) (lf 7305658325498614562824) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1155085) (lf 3227973) (lf 9076689873965052117004) (lf 1155085)) (node (lf 34637770711055) (lf 6641602569237720039448) (lf 34637770711055) (lf 34637770711055)) (node (lf 7181393931) (lf 7527172396562072010796) (lf 7181393931) (lf 7181393931)) (node (lf 1621361843598065704) (lf 141296774037518) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 7674638256168252833928) (lf 3309941) (lf 84665750994966) (lf 7674638256168252833928)) (node (lf 65425170161687) (lf 7895918118056491204636) (lf 65425170161687) (lf 65425170161687)) (node (lf 8929206034056162730178) (lf 7600959377255090946100) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 204517485248564) (lf 945846090358997028) (lf 204517485248564) (lf 204517485248564))) (node (node (lf 981886983952621714) (lf 963877533244899358) (lf 7305793443383040573466) (lf 981886983952621714)) (node (lf 16980091037) (lf 7527046288075924013086) (lf 16980091037) (lf 16980091037)) (node (lf 16711884953) (lf 7896125300132025040954) (lf 16711884953) (lf 16711884953)) (node (lf 2072701) (lf 1157562558757945448) (lf 2072701) (lf 2072701))) (node (node (lf 127005875314855) (lf 7379481334988652527632) (lf 891820483057057842) (lf 127005875314855)) (node (lf 125908377182341) (lf 7896026211044618059816) (lf 125908377182341) (lf 125908377182341)) (node (lf 14967038111) (lf 9372081032898448162936) (lf 14967038111) (lf 14967038111)) (node (lf 3408153) (lf 9076689871766028861448) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 11074117765) (lf 3260709) (lf 747674506507763724) (lf 11074117765)) (node (lf 97318121824421) (lf 9371900831738748370960) (lf 9076743947946906239044) (lf 97318121824421)) (node (lf 8486466154191170060422) (lf 8043699242826365239336) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1826977) (lf 1157532865501102088) (lf 1826977) (lf 1826977))) (node (node (lf 17043571204107) (lf 3391821) (lf 7231817309306648477710) (lf 17043571204107)) (node (lf 7583703087) (lf 7527082313574408159256) (lf 7583703087) (lf 7583703087)) (node (lf 5302181903) (lf 8855419034664868462636) (lf 5302181903) (lf 5302181903)) (node (lf 16980517069) (lf 107762944606230) (lf 16980517069) (lf 16980517069))) (node (node (lf 954862087519223940) (lf 3391869) (lf 1107976775717404694) (lf 954862087519223940)) (node (lf 12416639157) (lf 7527091322972686172188) (lf 12416639157) (lf 12416639157)) (node (lf 1761367) (lf 9298239976024551850036) (lf 1761367) (lf 1761367)) (node (lf 140204310421687) (lf 1157552658723962918) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 86441664234464075638292494) (lf 1144026463994478627) (lf 9076545771971115532324) (lf 86441664234464075638292494)) (node (lf 17114325151) (lf 9371783745845017919518) (lf 17114325151) (lf 17114325151)) (node (lf 138003407855771) (lf 9371864833728054919240) (lf 138003407855771) (lf 138003407855771)) (node (lf 1056889) (lf 9076437670186895654920) (lf 1056889) (lf 1056889)))) (node (node (node (lf 40134926082057) (lf 3506477) (lf 6125057699778824273932) (lf 40134926082057)) (node (lf 8560118009301034107016) (lf 8043483061248158040088) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 99135754527527676485861384) (lf 9298275998224501112872) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1990887) (lf 1157515273583230988) (lf 1990887) (lf 1990887))) (node (node (lf 96217938927759) (lf 3375457) (lf 7305658328797149446158) (lf 96217938927759)) (node (lf 16174686353) (lf 7527172385566955733016) (lf 16174686353) (lf 16174686353)) (node (lf 7583965261) (lf 8043618181331607306286) (lf 7583965261) (lf 7583965261)) (node (lf 17114734767) (lf 141297579343898) (lf 17114734767) (lf 17114734767))) (node (node (lf 10330573028833030774792) (lf 774698303698001936) (lf 1126008766681628694) (lf 10330573028833030774792)) (node (lf 67623924949019) (lf 8043681221830785957916) (lf 67623924949019) (lf 67623924949019)) (node (lf 135804116164807) (lf 8855337975369133785142) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905775456441) (lf 141303753916466) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1319069) (lf 6198790635077291409424) (lf 9224263839749136498724) (lf 1319069)) (node (lf 1564849) (lf 9372062969021915398174) (lf 1564849) (lf 1564849)) (node (lf 8389369885) (lf 9150539935839179931724) (lf 8389369885) (lf 8389369885)) (node (lf 3350935) (lf 9076491713382424199176) (lf 3350935) (lf 3350935)))) (node (node (node (lf 6198790635083801870468) (lf 3506491) (lf 891789696731332620) (lf 6198790635083801870468)) (node (lf 1450157) (lf 6420223625954293252120) (lf 1450157) (lf 1450157)) (node (lf 7969930299079227113608) (lf 7379517379178834346028) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1892519) (lf 1157562552583929868) (lf 1892519) (lf 1892519))) (node (node (lf 82208726765350394861289480) (lf 3309929) (lf 7748524301755060109326) (lf 82208726765350394861289480)) (node (lf 103366442524836) (lf 9372026936926361485336) (lf 103366442524836) (lf 103366442524836)) (node (lf 50033618231379) (lf 7600878312461798129716) (lf 50033618231379) (lf 50033618231379)) (node (lf 1974481) (lf 90163309215777) (lf 1974481) (lf 1974481))) (node (node (lf 10404369013426501148682) (lf 774704900767768604) (lf 7231871359099246788634) (lf 10404369013426501148682)) (node (lf 4094009373) (lf 9372026939125384740892) (lf 4094009373) (lf 4094009373)) (node (lf 8120901705) (lf 9371927874227233570870) (lf 8120901705) (lf 8120901705)) (node (lf 140204713140467) (lf 945864784204152902) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 1026919682631073957) (lf 8043483056850111528976) (lf 9076680881059448520742) (lf 1026919682631073957)) (node (lf 1728707) (lf 7600869298665473605672) (lf 1728707) (lf 1728707)) (node (lf 6376054863) (lf 9372026971011221946454) (lf 6376054863) (lf 6376054863)) (node (lf 3244303) (lf 9224119709167897591816) (lf 3244303) (lf 3244303)))) (node (node (node (lf 42334217707533) (lf 3162439) (lf 9076842996352382992396) (lf 42334217707533)) (node (lf 11879702695) (lf 7527046284777389129752) (lf 11879702695) (lf 11879702695)) (node (lf 1486246157188956170) (lf 8043681230626878980140) (lf 1486246157188956170) (lf 1486246157188956170)) (node (lf 132506789388457) (lf 1157533965415399438) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 10537345171) (lf 3252619) (lf 1044919782924828694) (lf 10537345171)) (node (lf 104465954168998) (lf 9297870667660967264284) (lf 104465954168998) (lf 104465954168998)) (node (lf 8929206034056095482002) (lf 9371846808334429126708) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 69827109511255) (lf 1157552658589745188) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 10478164998020239958042) (lf 918828887084204067) (lf 9224254827052323602458) (lf 10478164998020239958042)) (node (lf 4228341791) (lf 8043564129339985739806) (lf 4228341791) (lf 4228341791)) (node (lf 8255152219) (lf 8855364999165921312826) (lf 8255152219) (lf 8255152219)) (node (lf 16980599005) (lf 6124949611188743929864) (lf 16980599005) (lf 16980599005))) (node (node (lf 1035927981531660455) (lf 7379517363785671557136) (lf 1126007667169984562) (lf 1035927981531660455)) (node (lf 8412670170696942895236) (lf 7379535391378320605224) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 778333) (lf 141302814277665) (lf 778333) (lf 778333)) (node (lf 3522841) (lf 9224317867551502254088) (lf 3522841) (lf 3522841)))))) (node (node (node (node (node (lf 1204357) (lf 3375389) (lf 6051171644292049518604) (lf 1204357)) (node (lf 26940786663461) (lf 9371765723749927010320) (lf 1044950569250865202) (lf 26940786663461)) (node (lf 179225630408775) (lf 9371783751342576058408) (lf 179225630408775) (lf 179225630408775)) (node (lf 761937) (lf 88519813021704) (lf 761937) (lf 761937))) (node (node (lf 95117487743109) (lf 3342663) (lf 747675606019391502) (lf 95117487743109)) (node (lf 11745419407) (lf 6641611576436974796824) (lf 11745419407) (lf 11745419407)) (node (lf 14027432133) (lf 8043699245025388494892) (lf 14027432133) (lf 14027432133)) (node (lf 132506789159081) (lf 1107974028549603342) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 12147990681) (lf 3408249) (lf 882795691481792534) (lf 12147990681)) (node (lf 135252682399910) (lf 9297915703657241051164) (lf 135252682399910) (lf 135252682399910)) (node (lf 5973385285) (lf 9371864822732938641460) (lf 5973385285) (lf 5973385285)) (node (lf 1684415537923153974) (lf 1157562554194542628) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 12684861581) (lf 981891933365026870) (lf 8560235090792355086362) (lf 12684861581)) (node (lf 8523341871) (lf 7896026205547059920926) (lf 8523341871) (lf 8523341871)) (node (lf 67626341195803) (lf 9371909862027747311674) (lf 67626341195803) (lf 67626341195803)) (node (lf 14093889002893577273406) (lf 9076428662987640897544) (lf 14093889002893577273406) (lf 14093889002893577273406)))) (node (node (node (lf 9597689991) (lf 3227943) (lf 1107962482066112524) (lf 9597689991)) (node (lf 128104984289447) (lf 5829873772398985314328) (lf 8560235114981610897478) (lf 128104984289447)) (node (lf 40136939708425) (lf 9371873823335123632168) (lf 40136939708425) (lf 40136939708425)) (node (lf 1777873) (lf 1044909887320236040) (lf 1777873) (lf 1777873))) (node (node (lf 25840603750411) (lf 3195219) (lf 9224065669270903930894) (lf 25840603750411)) (node (lf 7583703081) (lf 7379517368183718068248) (lf 7583703081) (lf 7583703081)) (node (lf 14027448463) (lf 9298276000423524368428) (lf 14027448463) (lf 14027448463)) (node (lf 15369609389) (lf 141301337702422) (lf 15369609389) (lf 15369609389))) (node (node (lf 47832447049751) (lf 3539325) (lf 127550328553494) (lf 47832447049751)) (node (lf 12416622745) (lf 9297978754052024352796) (lf 12416622745) (lf 12416622745)) (node (lf 65426781003799) (lf 7379535399074901999670) (lf 65426781003799) (lf 65426781003799)) (node (lf 9372063017957968363702) (lf 107762944606258) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 855771900802187406) (lf 1080981565829988387) (lf 1044925280483164196) (lf 855771900802187406)) (node (lf 499769) (lf 7896125284738862252062) (lf 499769) (lf 499769)) (node (lf 1126020867820241050) (lf 9371900862525073948744) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 2105585) (lf 74770146312200) (lf 2105585) (lf 2105585)))) (node (node (node (lf 92918464454791) (lf 3506479) (lf 8560027917512914272268) (lf 92918464454791)) (node (lf 1523884) (lf 6641539518842936737816) (lf 1523884) (lf 1523884)) (node (lf 128107132035271) (lf 7527055302971760164908) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638241477) (lf 882794047046451212) (lf 15638241477) (lf 15638241477))) (node (node (lf 113811198697607) (lf 3514795) (lf 882783596854001678) (lf 113811198697607)) (node (lf 1378133375436873762) (lf 9371846792941266337816) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 14027448525) (lf 7822338317239982850094) (lf 14027448525) (lf 14027448525)) (node (lf 17114456239) (lf 1157540563290570778) (lf 17114456239) (lf 17114456239))) (node (node (lf 17044376608779) (lf 878287699444989976) (lf 1126027458379579414) (lf 17044376608779)) (node (lf 12819325083) (lf 7896134290838605381660) (lf 12819325083) (lf 12819325083)) (node (lf 1108004270019068102) (lf 7896134305132256542774) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 9445854497302006923448) (lf 891820487016497220) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 417827) (lf 7526956208386795044880) (lf 9224416962136467374116) (lf 417827)) (node (lf 1548449) (lf 7822194198753371848744) (lf 1548449) (lf 1548449)) (node (lf 14832804045) (lf 9298140911126400680014) (lf 14832804045) (lf 14832804045)) (node (lf 3547567) (lf 7305649318299359805448) (lf 3547567) (lf 3547567)))) (node (node (node (lf 7379454317793767399556) (lf 3440961) (lf 7305793435686459179020) (lf 7379454317793767399556)) (node (lf 1548461) (lf 7600815246673852039192) (lf 1548461) (lf 1548461)) (node (lf 5302231051) (lf 9371765739143089799212) (lf 5302231051) (lf 5302231051)) (node (lf 66528037642313) (lf 738678859104550926) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 79724190736521) (lf 3441009) (lf 9076743918260092289038) (lf 79724190736521)) (node (lf 65424767508519) (lf 6420178592157042720796) (lf 65424767508519) (lf 65424767508519)) (node (lf 120410953392339) (lf 7527109350565335220276) (lf 120410953392339) (lf 120410953392339)) (node (lf 16846315731) (lf 882795697723179044) (lf 16846315731) (lf 16846315731))) (node (node (lf 102815008776339) (lf 878301993499017246) (lf 9224119719063502241818) (lf 102815008776339)) (node (lf 12685107357) (lf 6862945487022662680606) (lf 12685107357) (lf 12685107357)) (node (lf 16711885015) (lf 7896107285733515526202) (lf 16711885015) (lf 16711885015)) (node (lf 140204578857147) (lf 1107994370789785670) (lf 140204578857147) (lf 140204578857147))) (node (node (lf 30239724216359) (lf 7526983229984559317008) (lf 9224263840848648126502) (lf 30239724216359)) (node (lf 178126521434181) (lf 9297969753449839362088) (lf 178126521434181) (lf 178126521434181)) (node (lf 8523603999) (lf 9372026973210245202010) (lf 8523603999) (lf 8523603999)) (node (lf 3490065) (lf 1107960283043086344) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1597587) (lf 3490077) (lf 7305550241306580729868) (lf 1597587)) (node (lf 57727649128487) (lf 7600959357463881646096) (lf 1126027458379579442) (lf 57727649128487)) (node (lf 127007486189767) (lf 7896107275837910876200) (lf 127007486189767) (lf 127007486189767)) (node (lf 1056849) (lf 738678858701897736) (lf 1056849) (lf 1056849))) (node (node (lf 112711552966797) (lf 3490121) (lf 945833992576483342) (lf 112711552966797)) (node (lf 1433743) (lf 7527055291976643887128) (lf 1433743) (lf 1433743)) (node (lf 121509793800333) (lf 8043708252224643252268) (lf 121509793800333) (lf 121509793800333)) (node (lf 8855486620552901755048) (lf 141297579147286) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 14295474309) (lf 3506553) (lf 1107975676205760534) (lf 14295474309)) (node (lf 3825655833) (lf 9297933718055750565916) (lf 3825655833) (lf 3825655833)) (node (lf 14564368595) (lf 8043735278220454035508) (lf 14564368595) (lf 14564368595)) (node (lf 136905775538391) (lf 882796797234806822) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 17044242358287) (lf 963880284506996808) (lf 9224416956638909235226) (lf 17044242358287)) (node (lf 12819325087) (lf 7527109338470707314718) (lf 12819325087) (lf 12819325087)) (node (lf 8255135771) (lf 9371927876426256826426) (lf 8255135771) (lf 8255135771)) (node (lf 17114816703) (lf 6051171642093026263048) (lf 17114816703) (lf 17114816703)))) (node (node (node (lf 13355835527) (lf 3424553) (lf 693631311784656908) (lf 13355835527)) (node (lf 128104447385737) (lf 6641530511643681980440) (lf 9224416980828165046342) (lf 128104447385737)) (node (lf 57729259986953) (lf 8043744278822639026216) (lf 57729259986953) (lf 57729259986953)) (node (lf 1712289) (lf 1157560353292206088) (lf 1712289) (lf 1712289))) (node (node (lf 9961448981879765196810) (lf 3342675) (lf 7305649321597894688782) (lf 9961448981879765196810)) (node (lf 11879702673) (lf 7896026202248525037592) (lf 11879702673) (lf 11879702673)) (node (lf 14966972559) (lf 7527082325669036064814) (lf 14966972559) (lf 14966972559)) (node (lf 131956697825452) (lf 141303753916438) (lf 131956697825452) (lf 131956697825452))) (node (node (lf 1252047979033116695) (lf 3441023) (lf 945863679390810134) (lf 1252047979033116695)) (node (lf 16711622809) (lf 7600896313666168111132) (lf 16711622809) (lf 16711622809)) (node (lf 103367511432038939215151126) (lf 8043618185729653817398) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9372058511608756486326) (lf 115459526115378) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 999903581619609742) (lf 1144046255204073507) (lf 7748515306650433257508) (lf 999903581619609742)) (node (lf 466977) (lf 8043744273325080887326) (lf 466977) (lf 466977)) (node (lf 8389369947) (lf 9298239987019668127816) (lf 8389369947) (lf 8389369947)) (node (lf 3219847) (lf 6051225685288554807304) (lf 3219847) (lf 3219847)))) (node (node (node (lf 110512261111943) (lf 3277107) (lf 7231871351402665394188) (lf 110512261111943)) (node (lf 11068316686594672459788) (lf 7526983234382605828120) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 128106595147913) (lf 7379508371979579588652) (lf 128106595147913) (lf 128106595147913)) (node (lf 15369543845) (lf 1044912086343491596) (lf 15369543845) (lf 15369543845))) (node (node (lf 927837191354318991) (lf 3228003) (lf 1107963581577969678) (lf 927837191354318991)) (node (lf 4094074931) (lf 7896134288639582126104) (lf 4094074931) (lf 4094074931)) (node (lf 14027432137) (lf 8043735274921919152174) (lf 14027432137) (lf 14027432137)) (node (lf 139654084542638) (lf 1157552657918656538) (lf 139654084542638) (lf 139654084542638))) (node (node (lf 32437673615371) (lf 918841536568459288) (lf 7231862351899992031258) (lf 32437673615371)) (node (lf 4094124085) (lf 9371900838335818137628) (lf 4094124085) (lf 4094124085)) (node (lf 5973401685) (lf 9371900852629469298742) (lf 5973401685) (lf 5973401685)) (node (lf 69827377979451) (lf 1044942872669356065) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 1315075283132653602) (lf 8855121781696298680336) (lf 945847186716246054) (lf 1315075283132653602)) (node (lf 2105529) (lf 7379481348182792060968) (lf 2105529) (lf 2105529)) (node (lf 14832738461) (lf 9372062995410194464846) (lf 14832738461) (lf 14832738461)) (node (lf 3293449) (lf 9224110701968642834440) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1812062219) (lf 3547567) (lf 9224254819355742208012) (lf 1812062219)) (node (lf 11611185293) (lf 9297915701458217795608) (lf 11611185293) (lf 11611185293)) (node (lf 7181393999) (lf 7822257251347178405932) (lf 7181393999) (lf 7181393999)) (node (lf 1621361844068098120) (lf 747686058359308302) (lf 1621361844068098120) (lf 1621361844068098120))) (node (node (lf 7674566190327676371080) (lf 3539313) (lf 9224480000436622770190) (lf 7674566190327676371080)) (node (lf 65424633258023) (lf 7379409283991684235292) (lf 65424633258023) (lf 65424633258023)) (node (lf 133605361377491) (lf 8043618184630142189620) (lf 133605361377491) (lf 133605361377491)) (node (lf 8120868917) (lf 891802896977936420) (lf 8120868917) (lf 8120868917))) (node (node (lf 981871590655615122) (lf 918841536971112478) (lf 1044919782925025306) (lf 981871590655615122)) (node (lf 16980091061) (lf 8043537107742221467678) (lf 16980091061) (lf 16980091061)) (node (lf 14564368537) (lf 9298059835337991585850) (lf 14564368537) (lf 14564368537)) (node (lf 1144052860663316666) (lf 1157560358258262098) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 1324087980348203042) (lf 7379454313390888255504) (lf 9076843010646034153510) (lf 1324087980348203042)) (node (lf 112713432342661) (lf 7527091329569755938856) (lf 112713432342661) (lf 112713432342661)) (node (lf 14967070879) (lf 9298276037806919712880) (lf 14967070879) (lf 14967070879)) (node (lf 3293463) (lf 9224254817156718952456) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 11074084997) (lf 3522847) (lf 9224011624975863758860) (lf 11074084997)) (node (lf 89462576903014139050622984) (lf 9150503874056812068880) (lf 9076689904751377694788) (lf 89462576903014139050622984)) (node (lf 118211393151111) (lf 7600977385056530694184) (lf 118211393151111) (lf 118211393151111)) (node (lf 1827033) (lf 1157516372826439688) (lf 1827033) (lf 1827033))) (node (node (lf 918828892453732493) (lf 3260747) (lf 6051225688587089690638) (lf 918828892453732493)) (node (lf 3288719405) (lf 6715425574329711493144) (lf 3288719405) (lf 3288719405)) (node (lf 1695823) (lf 9371900847131911159852) (lf 1695823) (lf 1695823)) (node (lf 1007723) (lf 141298384551958) (lf 1007723) (lf 1007723))) (node (node (lf 954848893111255172) (lf 3277179) (lf 891803990382395414) (lf 954848893111255172)) (node (lf 3825541145) (lf 6862999529118679597084) (lf 3825541145) (lf 3825541145)) (node (lf 14564368581) (lf 9150566944242804670516) (lf 14564368581) (lf 14564368581)) (node (lf 140204444672183) (lf 945847192018108454) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 52231030431771) (lf 954875284275494988) (lf 7305658340891777351716) (lf 52231030431771)) (node (lf 17114325175) (lf 8855274911780210950174) (lf 17114325175) (lf 17114325175)) (node (lf 138003676356819) (lf 9372062984415078187066) (lf 138003676356819) (lf 138003676356819)) (node (lf 2105473) (lf 7305550239107557474312) (lf 2105473) (lf 2105473)))) (node (node (node (lf 22541666230281) (lf 3391789) (lf 8559982881516640485388) (lf 22541666230281)) (node (lf 8560081976655523119240) (lf 7526974227183351070744) (lf 9224480037820018114642) (lf 8560081976655523119240)) (node (lf 99135754527527676485877828) (lf 9371927866530652176424) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1892581) (lf 88520081457164) (lf 1892581) (lf 1892581))) (node (node (lf 87420906365063) (lf 3424599) (lf 9224110705267177717774) (lf 87420906365063)) (node (lf 16174686381) (lf 7896044216647034552344) (lf 16174686381) (lf 16174686381)) (node (lf 7583965263) (lf 7896026214343152943150) (lf 7583965263) (lf 7583965263)) (node (lf 16175128783) (lf 747686059164614682) (lf 16175128783) (lf 16175128783))) (node (node (lf 10330573015638421454856) (lf 702640709056036880) (lf 945864778902454294) (lf 10330573015638421454856)) (node (lf 67624059232283) (lf 9150422815860589019164) (lf 67624059232283) (lf 67624059232283)) (node (lf 135804250415303) (lf 7822320307239519846454) (lf 135804250415303) (lf 135804250415303)) (node (lf 8121147449) (lf 141302814277682) (lf 8121147449) (lf 8121147449))) (node (node (lf 270361) (lf 1144052856904466556) (lf 7748524313849688014884) (lf 270361)) (node (lf 96718788214909369626001440) (lf 9371927861033094037534) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6241820701) (lf 9372081006510169096264) (lf 6241820701) (lf 6241820701)) (node (lf 3293443) (lf 7305604282303086018568) (lf 3293443) (lf 3293443)))) (node (node (node (lf 110511187435657) (lf 3359035) (lf 9076545758776975998988) (lf 110511187435657)) (node (lf 11068316686594672459788) (lf 9150296712871999160344) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 128106595131529) (lf 7896017206044386557996) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638257831) (lf 1107974028415385612) (lf 15638257831) (lf 15638257831))) (node (node (lf 44531361898509) (lf 3178857) (lf 8560172033800502018062) (lf 44531361898509)) (node (lf 11363464596172608782372) (lf 8855419023669752184856) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 14027399313) (lf 6863008549512073887796) (lf 14027399313) (lf 14027399313)) (node (lf 13577380161131920359472) (lf 747687700647411745) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 10404224882845128286218) (lf 981891931351760920) (lf 9076536759274302636058) (lf 10404224882845128286218)) (node (lf 4094074925) (lf 9298140883638609985564) (lf 4094074925) (lf 4094074925)) (node (lf 5973385289) (lf 9371909859828724056118) (lf 5973385289) (lf 5973385289)) (node (lf 13946306041455445884986) (lf 1157560357318737988) (lf 13946306041455445884986) (lf 13946306041455445884986))) (node (node (lf 125906229469349) (lf 5829873768000938803216) (lf 7305793449980110340134) (lf 125906229469349)) (node (lf 9445588753034933305504) (lf 7895990182247599030312) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6376087631) (lf 9372026969911710318676) (lf 6376087631) (lf 6376087631)) (node (lf 3326221) (lf 7748380183268449107976) (lf 3326221) (lf 3326221)))) (node (node (node (lf 15944059559947) (lf 3260741) (lf 9224263826554996965388) (lf 15944059559947)) (node (lf 11142112670088899641358) (lf 6715389545532692463640) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 1486246157188972620) (lf 7600959372857044434988) (lf 1486246157188972620) (lf 1486246157188972620)) (node (lf 128108608430249) (lf 882794047180668942) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 1269907) (lf 3342709) (lf 882790193923571734) (lf 1269907)) (node (lf 65424633159703) (lf 8043492070646436053020) (lf 65424633159703) (lf 65424633159703)) (node (lf 8043744303020015894674) (lf 7822320306140008218676) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 204517216518196) (lf 1157540563961659428) (lf 204517216518196) (lf 204517216518196))) (node (node (lf 1286173) (lf 981891931754414110) (lf 7748515301152875118618) (lf 1286173)) (node (lf 1564735) (lf 8043555122140730982430) (lf 1564735) (lf 1564735)) (node (lf 1794139) (lf 8043699252721969889338) (lf 1794139) (lf 1794139)) (node (lf 8389615709) (lf 1157562559697469558) (lf 8389615709) (lf 8389615709))) (node (node (lf 100617059360903) (lf 8043564121643404345360) (lf 945863679390810162) (lf 100617059360903)) (node (lf 8412670172896167502018) (lf 8855256902879259574312) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 17114587343) (lf 88520082333708) (lf 17114587343) (lf 17114587343)) (node (lf 3424537) (lf 9224263824355973709832) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 13221601413) (lf 3309861) (lf 76969169567756) (lf 13221601413)) (node (lf 101716168335525) (lf 9371909838938003128336) (lf 9224317900536851087428) (lf 101716168335525)) (node (lf 8486466157489704943750) (lf 9371864816135868874792) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1810649) (lf 891801246032773128) (lf 1810649) (lf 1810649))) (node (node (lf 43431850270731) (lf 3457357) (lf 7305604285601620901902) (lf 43431850270731)) (node (lf 3288703017) (lf 7600869289869380583448) (lf 3288703017) (lf 3288703017)) (node (lf 6375989263) (lf 9150566939844758159404) (lf 6375989263) (lf 6375989263)) (node (lf 16980517037) (lf 107760797122582) (lf 16980517037) (lf 16980517037))) (node (node (lf 954862087519273092) (lf 3416479) (lf 1125991174495322134) (lf 954862087519273092)) (node (lf 12416639145) (lf 7896026204447548293148) (lf 12416639145) (lf 12416639145)) (node (lf 52232641470535) (lf 9372026952319524274228) (lf 52232641470535) (lf 52232641470535)) (node (lf 135805995245751) (lf 1107976778603741222) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 86441664369572614550798358) (lf 1144026468625399884) (lf 9224119724561060380708) (lf 86441664369572614550798358)) (node (lf 516157) (lf 8043681222930297585694) (lf 516157) (lf 516157)) (node (lf 1126021967399051474) (lf 8855365006862502707272) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 1056881) (lf 9224011622776840503304) (lf 1056881) (lf 1056881)))) (node (node (node (lf 1188972293469110281) (lf 3522861) (lf 738667308058443788) (lf 1188972293469110281)) (node (lf 12550791341) (lf 9150287705672744402968) (lf 12550791341) (lf 12550791341)) (node (lf 114912455614661) (lf 9372062974519473537064) (lf 114912455614661) (lf 114912455614661)) (node (lf 1892547) (lf 747686058225090572) (lf 1892547) (lf 1892547))) (node (node (lf 113810124972175) (lf 3408225) (lf 7748380186566983991310) (lf 113810124972175)) (node (lf 32439284441139) (lf 7600959361861928157208) (lf 32439284441139) (lf 32439284441139)) (node (lf 5436448785) (lf 7527172397661583638574) (lf 5436448785) (lf 5436448785)) (node (lf 16174932143) (lf 882794047985975322) (lf 16174932143) (lf 16174932143))) (node (node (lf 12416393353) (lf 918813493921341456) (lf 1044950569250865174) (lf 12416393353)) (node (lf 11585104751533025091634) (lf 9371846795140289593372) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 135804653068487) (lf 9150485880549023481910) (lf 135804653068487) (lf 135804653068487)) (node (lf 136905775325369) (lf 137449758998578) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1319065) (lf 6346364587667236257808) (lf 8560235096289913225252) (lf 1319065)) (node (lf 1564833) (lf 9372080983420424912926) (lf 1564833) (lf 1564833)) (node (lf 14832853205) (lf 9371900864724097204300) (lf 14832853205) (lf 14832853205)) (node (lf 3416479) (lf 9224065665972369047560) (lf 3416479) (lf 3416479)))) (node (node (node (lf 7379382255801213173892) (lf 3522875) (lf 945832893065084940) (lf 7379382255801213173892)) (node (lf 12684992677) (lf 6641584554839210524696) (lf 12684992677) (lf 12684992677)) (node (lf 8560262142083443769480) (lf 7527091331768779194412) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16577781959) (lf 88520215674894) (lf 16577781959) (lf 16577781959))) (node (node (lf 82209907356971112272592904) (lf 3342697) (lf 8560181040999756775438) (lf 82209907356971112272592904)) (node (lf 1499191) (lf 9372062965723380514840) (lf 1499191) (lf 1499191)) (node (lf 1522266157846528083) (lf 7822239241346715402292) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 1974449) (lf 90170758414372) (lf 1974449) (lf 1974449))) (node (node (lf 102815008792731) (lf 878301993364799516) (lf 7305658335394219212826) (lf 102815008792731)) (node (lf 8389107757) (lf 9298275991627431346204) (lf 8389107757) (lf 8389107757)) (node (lf 5973286937) (lf 9150666024534118629430) (lf 5973286937) (lf 5973286937)) (node (lf 140204713140443) (lf 945864782056669254) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 1026915284316102788) (lf 6198817656675055681552) (lf 9224254833649393369126) (lf 1026915284316102788)) (node (lf 1613893) (lf 7822230227550390878248) (lf 1613893) (lf 1613893)) (node (lf 8523604055) (lf 9372062999808240975958) (lf 8523604055) (lf 8523604055)) (node (lf 3293455) (lf 882780298319118344) (lf 3293455) (lf 3293455)))) (node (node (node (lf 42334217805837) (lf 3211591) (lf 9224416948942327840780) (lf 42334217805837)) (node (lf 11879702671) (lf 7600833261072361553944) (lf 11879702671) (lf 11879702671)) (node (lf 1486246157188972554) (lf 9371846803936382615596) (lf 1486246157188972554) (lf 1486246157188972554)) (node (lf 136904835899593) (lf 945844441963970574) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 12147957907) (lf 3277175) (lf 1107970178647539734) (lf 12147957907)) (node (lf 1107989974287311014) (lf 9371657643955939688476) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 1744981) (lf 7600977391653600460852) (lf 1744981) (lf 1744981)) (node (lf 69827109511223) (lf 1107975676205760545) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 10478164998020239958028) (lf 981891932693938220) (lf 7748524308352129875994) (lf 10478164998020239958028)) (node (lf 8523341883) (lf 8043591150937750011934) (lf 8523341883) (lf 8523341883)) (node (lf 6376087635) (lf 9150512904345811009594) (lf 6376087635) (lf 6376087635)) (node (lf 1153060609606779068) (lf 630578717978099720) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 1035923583082487942) (lf 7527091316375616405520) (lf 945864778902454322) (lf 1035923583082487942)) (node (lf 8412670172895966150788) (lf 8043618178033072422952) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 778329) (lf 137449759055994) (lf 778329) (lf 778329)) (node (lf 3195163) (lf 9076842994153359736840) (lf 3195163) (lf 3195163)))))))
set_option maxRecDepth 524288 in
private def p41264 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4d9632d841e8f9724443e55363a53607ba73ac7a30f421dac2ce84ec905b20b473a8408a6c30bb4941535f81f600429aec7a10bee18c29adc6850e914d6615981d504652c3e9ac835506a22c3a9accb0b06be2ce29abc79d0aa61754309441f87b6107a99dc4cf26754c96992817ea6ab1324008932b07b211729a9c3c10c3606b20b1c16300214d4632383fea69f0dc4123534d8c261e1498d88bca6970f742a15349837a0d9c1c583d6a68f4ce42d053458c9e07829a1c64903c14cee1f5845ca65b0f642f5933b265907ce0f98232a683186c30e83d6a67f1b8c180533d87d6171c24a533b8b7e17041ff486590ca0eda996c4c9265a18c299cc4f709f21b9c2d253378c960ff299ac0f702d94cce32b8202a6630f641fe531da63a0eda997c1d504794cb622084b0a6570f6c20880108e5b03dc08a47298e5218f439653298f8e2322993c1f105f94c963098809123e22fa462c5ab11894bfe97f817a849f0edc12788652647247c41b48c58baa231216bc37905ad24a60de85cf011e062a462c54f09ba184c28588bf123e22c23e4c7c5118a184a3c4c613117a1f244948788a643185c258531f882200ca185c30b0e060edc3c4931d90c64c6e49589288fd7244c3f548558b16470a16bc34f06160afc1db885505ad4c6611d803108bd215642a891f10c94bde1c5838d1dd700c497b480191fa2002773ceeb1dce0f5a98bc64707f94c5634386ae8d131a243a4531394b21bb452b4e3b9c7a38ec1eb531187160922987c1bf25e218a41eb530d8dc6190a985c1d526130dac16e53078cae190a982c6450c85069e0dd81a6a60715ac267930187d6118297fc80f076e1f1443552fd837606fc52152fb8f1e1b2a97cc2d9043e078296ac3d925a94bde3318202a5eb15bc97852f3837e15cc0a152f1837e050a977c1bb071e069a976d2b111514bae1318246a5cb02d49728880a5d30d8496e52e78cb2190a413c82725cb23f43ee52e38c9e190a970c78b0cb21cba96fc0f90021215e495885688330f6c20c47898f321e2296ec79b0b7a0edc0bf886525b7247c40452d98dae4b5e1db88e911d621a296ac51509f54b4e48f88e4922b23f448a52d184d20242967c3d908861062966c2610121228649588a0a5974a6c0f548cd919a18d2964c8290fdb23843f652c78c5a0f541e9808d01e130063d387a518062ff43338c00a51b1b949464895912a101a962c8bb11091ec63d88002a58749dc41152c1a4d2200295fc18d02b94ad600187b78f721eda959d259080d1ef63de882ca52b20b475ec40b1ceb1ef444344ed83ca13b4371865925191ebe3d787ff90fe102a276c7a70f461e8427686370c721b24365876b0eda125c138857706620a3c94a8ec31d7a39d40378e9b031e057405a87ff0fb7244c3ed529589da3cf43d187a10c721db419887a70c6e1b2c1389295250513b63d387a30f4213b495f528b802e077a941c1c5251607ba276c7a70f461e8427692b29d870714177928324f93a3e0e287a70f4a1a2c3468421040a101c0f58895910a22ec41548258ca21a2a3d9c5271d4513b62bb8497256a07941e083cf05fe1e9c3d187a10c5a188c30d85a107ba1b9c3b683310c86196c32884b109da3da4761807324fa21343d9889524e913b6311861b0b4213b476982ef104a102c2968e8ea51300640084825838a4a2443f44ed8aee1e9c3d188251ee601cc276840710fe1ebc449927489db0f742108425085e3d5c7178019004e13b41fe4825838a49f4177884b0f5e209443f81ed0816101c2968eab1abf1e9c3d2866b0cda357a95acf3d1d7a1e9c3d187a1256a3ccc1ee86e70ed61db42bb80730c86196c96092a10d9d4b0679584972582224c3d7887f081614b474d52c18f4e1e8c93ad27508f14ad695a84db0c46186c2d052bf8d921b3c31e92a10ed94af629192bb88164ae627292b790fe244c45352b58f4e1e8c3d092b38ede1dac31e92a10d954ac647e8894a55f0fa43d5c8710f561ea63d48002a55b09840f1527d838a49f2410c7bd10414aae92a88a4a53f1e9c3d1929ea49f000c92781d2a5530bbc2919298a54f4a5c27148ad917622b2468c8d10c694a9631a84e311a32344951c8e111554a8611f86aca53f098c356529d88861a2a94dc635104a244c466529989ca0b1c94bc8ad1176214294ac2ef24fd4a4e10581eca5230714177926b8c6a49ac163528f803e0042946c7a50f420f3c1e082fd0e4d13b62768010a5172094944c7af10960b1a943c6370f4e1e9431686290caa117434a528580420042941c1ef2503490c42542c38586212c3d7882503d949fe1768eaea4fb0bbc163527b91a218d2937c0f924dd49e642492779222206293ac4810d5549ce938926b0c6949c616882c48fa724443e9526f8046145408e5245a48a2252936c7a70f461aaa935c8d1109f2384427526991fa1ec2933c04901e5499607380270199498e923847e913322ec44c52619dd6082c7a9525fa48e11f292ec02f0021491e9238894a4b7102c92cd2491125495e4489255922221c2929c7a50f4214f439252518006493e40c89110f5149360138010a4972334924c91310fd491e3d988cf919e18d2922c8fd119d490e4898824a4831e9c3d082890d95346e3d387a50cda19ac68d523f838a07ba160c1c7058148f60e382c2a4770f4c1e781f10469) (ReplayFast.packedGroup 6 0x1e943d087a70c5a18a430d80f7018a37ac2c08bbd0bca373c2588011018e009c365865108bd160607b8629079e05840088117009a4bc2062c7a50f4218b430d85d70bb6373c5de84b1018a0042285c3df274e1bac1ec8023125222c424885b50f4a1e843cb86230c3622fc5b093b50c264dec0a2817d1016203c3e087c511662494285877b09b61d2c2c0859f1bd54dee2da87a50f421e5c311861b276e37ac2d085a509b61d2c285877b26f622ca9dbc7a50f42186c1ea83c10bb606ac5de53b58f4a1e843d38df10f4618b4311861b07920f0425b84c52762373c51184b101821b2c008863d01ee4ece07c834d0b421daa45fc7a50f421e5c31183d50792062c0b2815f02c637ac5de93b10bb6184a458c5b50f4a1e843cb86290c46186c45f87bf11622474285877b09b61d2c2cf8deb09ba150c6ef49298f4a1e842da87970c52186c1e4836106aa0d7c5b08d97195224a40b2815f02c637ac5de85db2762184c46288bf1bbe1efc458850b09b6150a9d8c7a10f4a1e9c6f8862d0c3612dc2628dcf144602ec25853afa56611ea9d3c4ff274e4eb61ec93a8a74f4eb43d187a70d62267493686450dd618b4314845b0f4a1e841e793a71b6a3d4c33586f1187e4c2c69153ad8f4e1e943d093ab8dd637c29d4c64b13114d460119350a74f1e943d0862d0c520f7c1f0845b1b694e9609e8d6102fd4e8e42588fb922623ea9d0c1c3038e3b8a3dac7b500054e7e3d287a10cbe1c9a9cec01500210b0e0e282c2a7172fec21a938aa737044c98c5399821200429cbc66d18754e563348c14a71b18b431484610f4e1e943d08add15be4e345635393807638aa9c8c7a30f421e946fa87a71be618b431484611b6e199c01c8e2aa71f1e943d187a11bea1c046f0538d8cce2fec7a9938b884e3d929c4c7a70f4a18a4316845d0d261e846da8adf187e00f45fd527f8f4e1e9434987a11be22b7461d8db10cda00f47154f3d9e7a49fc79053878f4e1e94316862907a60f3c119845d0cae1a2a9c2c34d04914e0e1e783c905b94e0622b83faa6fb0fa49bb81d0a6f30a1c0ff47e98f8e1fa29bac0371c554dbe18d8436a497492c31a5319820a0042969d2d3106d4a1e2b0813ca48b18b431483d3079e013c98c4dc38c921e9c3d2865704461a326e0c28f0d95232e46586349b7f18d4922847a933b4a1c16487a30f4e1ac412587a1133a1e946e18dc51b8218b431486230dd636fc9b7926d0c6e18e4322864b0a364dd439986671b3a116c9298f5726fa3c029bacefd26f23d4a9b7c7a30f4e098c35852878f461e843d28dc31b8a1bb46834e2181ee00426b1d377039d3586404891f0fe91a563e188e88d271a5431b869297f7388470e84251c552ca6475888c940f0f4c1e782350476262e00b924c83b31e9c3d281d903aa1a524c4c02307fd222608080108b0f039421bc7e30f821fdc09e4413a4aa21f2029c7a10f4a358c3d18d65131618b431480530826192c32286eb0dda353c6718105022610dc71585871a82116c01580108b0f1e8c3d08d650826192c31486230f4a358c32280530dd6353c3768ce302222ca42de83610f2e18e431b87271ee61cd439b8dfd021a2acc21b813d0fea1efc48e877b101205f43fc87c3111a1fdc3e088c10a361e9c6b084c10876184c29485871aae139c6ae44378f421e8c6b287a51ac6104c32286eb1a9e1bb4671864b0c520434559864d0c5a0f4c1e7803526e9104e3d087a51ac61e9c3d186290c461aac20984370ab215746a78d4107d6146a21bc4130f4e1e8c35580530f421e946b18d650f2e18a4311861b0dd61bb46a78ce30a36043408883df07d62acc5948d41036e16f41b084370f7e202448e817d0ef605142d0858f1ab910de3d087a71ac213043d28d63063606dc3cb86290c361fd44448907027210dc39c852d0df615146ab45538552131436c44e9923e2472209c7a10f4a358c9b78bfb0f4e1e8c35586ad00a635943758d4f1312104c3768ce309d2154c9438a07006e043455952878c5a0f541e993808aa71e9c3d28e2b0a2a4a1c34644e98f421e9c6b082a70f4a358c18c80530f2e00d410d882f10621f043e188e70ff21b6430884c1098a04f46a08a0700ae2aca209c7970f461e846b287a51ac6014c9b78bfb06321bac4c48d4f0f4e358415386ab131618b4314860b0aa6157436c8d571a82239c27483eb0f82190c4178413043600d422e5381811a03d24c4d36f0f4e1e8c35584810d5a092c02987a113121e946b18d651a9e4e0428a8f530dda4de69bc83e8a7031e943d3937f8ca21a329bec3e326f321ec41081d2a6ef207c43cc8bb10f14dbe3d387a30d5a1e843d28d631aca0f3c9bb40538f421e9c6b087a51ac619a45fd866507a60f3c9b78053253e08f2029c7a10f4a358c3d38d610cd22fec9bc866700a635029b7d3790f421e9c6b087a51ac6199c6a0866917f6199431686290c961184029c04f00a603e49b7537b921624829bcc7a10f4a358c3d18d650c52188c9bc864b0a361bac6a747fd8f8e1ff29bcc7a10f4e35843d28d630cd22fec3d18d65079e1ab49bbd30b0dda338a9bac461047a350401e8bfa90e318d443893739222232a9b8c62307aa0f2407b818aa6df1e844c58010a6db0f241e084ed069939d63738e74a6d701c423d536989ca22ae00188ab11c21ed29b3c6590d91)) (q (ReplayFast.packedGroup 6 0x15840db8075006a039c09d8a210fee0a6c3e087e301b92ef65d0826104892e867048e970f4e1e841e983cf04663a4c1048c3a83e71e9c3d287a107a60f3c328868b0c9207cc3654b4f8f4e241e3d086c8811f1e843d287a71be21e8c6f9808f0b7a16d45ae81119bae04443e2c6ed1a3d161e0db858682271fdc48587e2811f1e843d287a71be2013456e831b0ac21e5c047802f004e00b420b86650f8a1ce437d8113143d1f163d087a50f4e37c40268add063615840db80750f4637cc30d83d5079e0f04483890f0f7e1f1440487fb17f604e45ae8181167f06ac5dc812111670bf402944178c5a18a41e983cf0476117c93f41138f4e1e84314861b079e0f042a483051bba0494029408f8f421e9c0268add0c360f541e081af1772287c0918ddd082e1e843d287a71be2013456e831b0ac206dc03a87a31be6044c04780351166375a511c58f1bcd22ce09e87f50dda22ca20bc7a70f4218b41ea83d3082e00ac20a8dcd01e636c451080390146381250fc7a10f4a1e9c6f8804d15ba0c6c2b081b700ea1e8c6f981390dd61bb43fa8dd71167347c3df811110122fec5ae41998f461e843d38df30f4a37c437586ed1bae043468f404d87a60f3c1e483c1261e004c03a87a70f421e8c6f989b10f4a37c450f8011009601344598045004e30ec34988b11772288418c8dfd1d563a141528199031e4ba4767818116b9287e3d187a10f4e37cc3d28df102021bac6eb4909827a243c36cc8c70ff5044e3d387a50c5a18a436c845d0226191434980bf04c64e1a089c6290c5a1b6422e808f0f4e1e943d0862307aa0f4c56f89951b6236d46d3851b01f224246fe86ed19fa04440868113167e4e3418d8a1f182a0a9c0638a1301ea03cc03a92e9002202dc05c8ba1070a331250fc6d915be18a4316845d0f421e946da86ed19fa1e9c3d183d3079e08f428589298c9a1ab2484c6d90c521e84316845d15be1e946da83d3079e22c411e864d0f4a1e846da88b10f4e1e8c48446d98f4e1e943d0862d0c52186c1ea83d3079e0f64011864b0db2117c1fd849101ea24a46f88db51446287461f823b0cba287c25886c8943b19ac9c949298c96008c1ec862d0c521b6422f83fd0a2a0fec248861b07a60f3c50e84b1143e08ec45883cf07a6287c11d862d07aa03d4314845f0f4e1e8471586ed125236c45098c1519fa031c0868ac6943f1e9c3d0865d052a1b2a494c7a70f4224a432c8dc092533dac7b287a10c52186c2a08f730a4624a250ec62d07a60f541ec864b004618a436c845f07f6124407a83fd0a2a1e9c3d0861b079e1b2432c865d0a8208ec4588f651c563dac7b985231b5224a650f803b18612426376892919f91b6632587a70f4a0f4c1e786d90d161a4c32b929f04651b66325808f0f4a1e8431486d9177a376236cc665011e1e9c3d087970c5a18a41ea83d3079e2d3c691899d09224cec07a8dd71ba6287426282a90db2239c3e089091e924cbc18d8dd4a65f1e5c314861b0e721bec2a44f498f4218a41e785611bab4bc45694d238c9612049364bfb86c205fa5a7c08f17f619943258629169e2ef699d926c969f14741ec87a70f461e843cb862d0c46186c1ea83d31bae4ea424880f5143a06e426282a90db2239447487bf0f8620244618bbd1baa32a42cf85a10eda05140b28b4f0b7a0d840be4ca981f213e25fdc64b0f4e1e943d186290c7a1a3435586ad26761e841e7930b0dda34425dec5af26ad2b7e9c58bfb1e9210bc7a9408f8dd6023a4d9c645270d24a60ea86ac91631e9c3d088b10cce4e5a458c7a70f424e546d8450b87a60f3c99740c78cd24dd205fc7a70f4624a2047c0bf274e16d427f87a70f4a1e846f8850b11622b7c2ad80c7000a002c08b811b2762348c03a808f011606046548a23054626cc3d287a10f2e18b430d83d526a612c45de8dcf0bca028c30980e1117e230a6efc0c5117926ce00587a50f4226cc3d387a3079e009c0169389140e4d64494c6450d59031e3d087a50f4e37c49d3862d0c36031c6918929096e13146e78a2301ce12c2691c62d0c4612525b0c61303b31fdc48588c0818f1e843d28adf0f4e37c43d1862d0c520f541e9845d271236d4260892901ea288c01c8bfb0c8a1ab49c381d9018d24a63d287a1136601d400d89290022040c06349298f421e9456f855b0a1616d427f87970c46186c5b0811706c203dc07c80c1264a16846ef85d51bd522c63d287a113661bc469180ff021222c400848bf8f861f92458c3d3079e0f241e0930f0f421e944598bbd0c5a186c01388b10962373a459c6290c360f541e783c125e2009c0d748b18f421e943d38df1008a009c026804b144636d461f8693014619ac74245818c360f541e081aa8a171e943d081b5036e2d8456f8107018f1bc469140bfa74e13fc3d287a10c5a0f541e983d90046192c24883fd0dd602fc0db81b915be288c02b80f4817f1e943d086eb00460f6427f864b07fa18a41e780bf0a9e156c6ef8adf01824bc40268010818b24ac40940c18c52186c07c8542817f1e943d086eb0f4e37c49d3849100460f7c1ec85b50f2e18b431486230c3624a4458850b1b2e031430984b7098a4ec46e78a230962030405f86cb00222ef432c80f701f24dc42d0854116c237ac6ef814909ba3b1a062d3a707b20f7c01186eb125213fc32583fd26f6) (q (ReplayFast.packedGroup 6 0x1ca44ce44b78f461e8430d83c107aa06bc5df81f3136e3a14755818f1c423b3a0f9c7a30f421e946fa804d0f2e0f54314861b078212dc6db84c10cce15740f98035005606bc5df8b5d1eca3aac4848ae1008a012c5128c4105520c6436b88e911d624345a78738921306cc3d187a10f4a37d42ae804d0cce1e5c314861b0636048c6f085490df6242439c4b5d8f461e8430d83c107aa07cc0d78bbf036600ac01a804d0f4a37d425b8db70cce13043d3879717421a4c512804b05522b8436b87a30f421e946fa831b0aba013433384c10f2e18a430d88e911da23ac463890d0ff2223c39c813b08762d3e37d852d16b907ce02687a30f421e946fa84b71b6e199c1ea862d0c520f4c1e780f3144a050c57080391c561e9c3d281f30d2512de316861b096e104425846778f421e9c36744b78f461e846e884b7177228941ea86290c360f3c1e08143035e2b845df80a31c0a00dc62092450cee2d3a25bc04d096e1e843d18bb9144a0aa40dc87a51bea1e5c1ea861b078200d402781af18822efc33480a30dae038c5dec8ed0fcf231c3f34bb987aa18b41e9926697431e9c3d283d50c5a0f4c0798049008e1a4a5aec5491bc12d663d287a10ca61c9250fc7a30f420f3c1e08a1e967f28940638c4096770c6418d8c4100b62b8250fc301143d2bfe7b58eab15bb14946f04a23869a091a510cd650e52205a50fc8171ac9204e07f93988fcb19dc321417b8372028c2f280e10fc21f9449588eb102620340d0839f02f5287646389b191da1b5a4d7c04d0f461e84316862907a60f3c11e845f188228746db499d8f461e843d28df50c52186c1e783c10a8a0c046f080530e02049c757491d850e0342459c3db003211141fd48178f461e849c788171bc120de07b9284901f231c4074817824a3aba404c7a70f4618dc356411182222d6459d815315fd04460888b9d0296363a3e3c7a30f421dba375c7c7102d142e2228060833301343d287a11b2e19a46034111829a05245db40bf9e3a3dcc1778f36809b1e843d3804d16ba1e8c6f987a51be21bac088404d809a1e8c3d087a71be61e946f8862d07aa0f4c1e783c90782066407a930f14422b7405f899d00f6380401c80371b6230ec3768d1f0d62142c340926c817f1e843d287a71be20f4c1e083c9079e06649878add0636158431683d5009a03d451087a31be60d842de86eb1bae02fc99e8db10f7f00e43df41998f461e843d38df306c216f43d28df1006a20dc6eb80bf03322b742b088088f7f06d43df40bf8f4e1e8430d83d5078205140d58bb90296379c05f819915b920de3d187a10f4e37cc3d293aa901306d418d87bf827a35840be47238046004238fc3cf07820bf43308300817f1e843d383c10c3602fc1ea81ab17721e8c6f989b10f4a37c43148623024604846ee805309ce1514391871f0c861bb428d8d1f0c9e4e0a05fc7a30f421e9c6f983610b7a06d43cb80bf0f7e202448e877b02fa05143a587a70f42188c30d85a5144520c6326929e8f8b012400843fd8c9e0ff206ec1b502fd02fe3d087a7036a1e946f887f503322b742b0831b027101363d187a10f4e37cc3d28df1009a1f12047cecf0e663b4a026c0bf079e0f240268dc305b9013606e801b079e0f2402682dd0c9e023a3e1c8eb10610d6e00d808f84c2077a026c0dd011e18b43148461006a0132127c1b7274901363d087a701ba30ec05f81e50f4a37c40268add063615840db83cf07920b740e4813d0ff209843e18ca510620a7c10b408f8036023c026806324fd03763d087a7079e4c2c65283c905ba07241ad8bb9009a2b743d18df3106e375c2da8a1f049e037241bc7a10f4e006c04789b12631093e3d187a10f4e37cc1af835b177202fc3d28df1009a2b7418d81b700ea1e5c0f88cd3070a0a5c12747c1876e04ec43387b992161fda2c0c01b1c410d6e04787a10f4e26c400d801101ee160212ac01b0021037e43383b6817f006c04787a10f4e013456e89b1017e00443d387a10c360f541e783c101ee2cfa06ec12100a502fe3d087a7009a2b743d28df1017e2e8412a8837123e26ba05fc3c101ba023c3d387a10c360f540d78bb90f4a37c40268add063615840db89b10f2e00d4009813b00221fd43fb87bf0f8220dc433825501be0d6c1db8269017d105e323868a86b71e8c3d087a71be60d841ad8b5d0206347a06fc3cf07820e0445940bf8f421e9c65283d3079e0a7c61d80bf0469037604780df0f421e943d38df1009a2b7418d8561036e01d41e983cf0136105c01a801301ce04ec510805d00be1fdc22787c1046a1f8c13080dd0542329220bcba10f72105a4d7c31b0ac206dc3fa8138882f382474b87a70f420f4c1e78eab0476105a442c7a70f42196c3654417842630ea06fc08f0f421e943d38df10f4637cc4d880df0026004437586ed1bae041468f42558f421e9c03a87a31be607241308ca506be095206fc7a10f4e186c1e083d501be06bc5dc8e611d463a5c026862d07a603cc20b8ba1177a288432482710146194474740df9d2e3a8c0268bfb04e2037c20b8ba10f73192494f40df8136023c3d087a50f4e37c40268add063615840db8075135e00d400980e70276288402e805f0fee081421087c103d61f8c41580df0f7212e4442840697f71e843d38cd3177a026c3d087a50f4e37c40268add0636) (ReplayFast.packedGroup 6 0x111408380c70cd23104045802f0f461e844db8837079e0f4c11d808b005e10043d187a107aa18a430d83c10356050c5df8ae103662094085c40d1239031e045802f088a041c3d187a1018e3104045802f079e37f43d187a1136e0f54314861b078220dc0d58eab116a1e8c3d08bbf011600bc20083cf078204844128d65081a4c9c06840c7820e193c01287a30f421e946fa89b7009a0f5431683d3040a07840ef810b15c2031c51280f5011a4a3c08283fe82171e8c3d089b71025041e3d187a10f4a37d402683d3079e08f462086690ab9022e3d187a10f4a37d402683d3079e022c41881070216105c74286670cd236dc62084450479105e3d387a5035b19540cdc443082d042e083808b0f461e843d28df507aa18b41e9819b02f620cc0858a2501e600d4227873682f7197c0bd410b833603e40d6890d09fe20c40838e6b1cf21e8c3d089b5002a006c085810f1c0a38d45708b63007200dc03c8d6307cd06b641887a30f421e946fa83cf0792376c37782dd1a49066e0838e790f461e843148623035a3a02083c08b07aa18a41e781070336113c0a1808b020e066c22188310c52188c1e783c90cee146c16e860a8cef1e8c3d08ae10f421e8c31683d307aa022c083819b089e03cc512861b079e0f040d78bbf0142028c66a8dd1081a378433b8123102e38246b28037060a07c4620460b8f421e8c69287a51bea07ce3778dda8337041c418808b0f461e843d28df5009a0f5430d83d3079e0f040cd8669188208f402c805b144a2b840d78bbf0142028c66a8dd124761034510419b820e1e8c3d083d50c520f3c0cd8ae103e6050a0cdc7a30f421e946fa85610335157677e87a30f420f3c1e482dd1e6e0b4469241f3820e022c3d187a107aa186c1e0801500ae28940d78eab177e063c0518ecf1ba203dc995419b83e600d4305819a83e720c43d187a10f4a37d402683d50c5a0f4c1e780f3047a2cfa0cdc7a30f421e946fa831b1bfa01343cb8e2b027a2e8450e87fa820f022c20087a30f421e946fa804d1b6e1304333855d121210ec44688eb0ff21cdc6fe810715c20c6c09e41078f421e8c0f98d25009a1e946fa8db70cce242439b8dfd0982157404584010876222c48588c10f2e0f5430d83c1021a041c0d78eab1bb62d8c5df819b0b6e184a0f9c909009a1e8c3d087a51bea36dc33387371c5600546fe84c10aba022c200843b111a23ac3fc81f3136e0c54377813d1bb6222457047378f4a1e9c04586550d16191c31c81f30f461e844db841d0d2601346db84c11bea157420086670876223447587f907aa18a430d83cf078206bc5df81b3135e03e429e89b1028638bc5708737027926c63d187a103e626dc9ce49af811618a430d83cf0782151425b939f045a0bf2484c7a30f4236dc1ea862d0c520f4c1e7803501e6289401c88b582862b82419ce850e663a2a412c7a30f421e946fa856106360f3c1e08de10246178409c87f3125622d429886fb0e664e3c7558d651b860c1233bc6e516b112de70e87a30f4218a43118e25035b146c2828dda82f71b94929408b8f421e8c31683d307aa022c0798a2502f626bc0d68657248106b625b87a10f4618b41e983d5011603cc51289af0c8e1e9c3d283cf04664dfa0bdc6770f421e8c31683d5011607cc4db86290c360f040bd845f1b86004441b81ad16b905ee0bd87a10f4618b41e983d5011603cc51287a51bea01346db8667104a3a1471580d51ca9209625b864f0f4e1e9441244b78f421e8c31683d307aa022c0798a250f4e1e94314845d096e36dc56f8649104919de3d087a30c5a0f4c1ea808b01e628940118021096f18a4316845d0f4e1e944d789b30d2505ee0f987a30f4226dc1ea861b078205ec33b8bbe82f71e8c3d084b716c601d4026862d07a60f5404580f3144a131415487a70c46186c2588dd1014605ec0a2814b1bda16942768e710cba1b2225bc1f30f461e844db84b704a919de2c081ac896f1e8c3d080fd15c21e843d1862d07a60f5404580f3144a01d402682a9098a1e946fa85610636161c01b8c410782186c0c081ad177e030407c8909133a1ca40f884b10ced022e3d087a3009a1e946fa808b0cce36dc3348c4100b2289402d8ba1006a013426287a30f421e946fa8ae10ac20c6c0db8797027a1fec46388ed0da9022e3d187a10f4a37d45a78b3b169e12dc3d087a3011628940dc80351066231c3fd87a51bea26c4620805b250e2b824d8c2050f4e1e9432886450d1920ce5a7860b174201343cb89b081172d3c25b8457174200d40f987a30f421e946fa83d50c5a0f4c02880f100b2015c03a8c4115c20c640db85610116301c6ed8c3b195602245b18bfb027a0d643fd8d25118e4e0c41981c9043530ee3d187a704961ac2603c7a10f4626dc314862325be146a045c7a30f421e946fa856100ea26dc3148623011a022c0088cab16c60d745fd8ddb01f2146a5fdc5b7049d182e01a87a30f421e946fa804d07aa18b41e9860b0c0e131425e8a251b8a03c402c8057011a022c03a8c4115c232ac5b1831906ba093a25bc62d0c522d3c22d8019096d2e8602687a30f420a9c1548c4100b228925aec909177d2d3e3d187a10c360f041ea81af177e07cc4db87a70f4a005425b8693045a2424008490d83e61e8c3d089b7002124263d287a1079e0f0407c80c105fa)))) (q (q (ReplayFast.packedGroup 6 0x351c0518a0101e220245d0c269048d20264048cb696bb186c14e809b0f4e1e84316827116b92d8e30d829d01361e9c3d0862d16bb12c4367429d8cba0a72163c1c7058d206631a937310312d660e1937c853b196c14e4b4f802a1182026c7a50f4201346f58669186d281e311861b0b4a242607d859e91cf239c04587a300a6239c3a78d5a89e31e9c3d1804d1bca1d3c6c4429d8c7a1e8c3d0829d0eda0d2c2768e710cb21e8431e87a30eda0d2c27684f10ca20f041e782ff0c7e3c745038909167f27dc4db44f18f4218f43d1876d069613b43b586511e420f041e782ff1e2a1e94311861b1e3a168427889f71d2e14b43998d54967700940ef4affa52a48fa44ac895247d202611f880895c3490c4394adf8d2e01cc56ec58f08fd0a7632c829c944b071c93549b5906208d238fc7a50f4218a430d871e933b3af44294847838a4d8a0f7c1ef0f6f000c3db882a8fff18d400187b711a50a761e083cf05fe26d43d387a10c52186c1e48651051e1b3c124849706620d340a287ff02d6059c07d854913ee014c14e87b3908e1ecc7b44847944a267214eccb71aa62e1c6a88387053a06cc2ed81a104f2205446388468fff0f041e782ff0c7e281c48489f7136e3c747b98f371d5649f442589131eca14b43ff49b58cb239c41e783c105fe19440e289b51d091ca613892828e3f1c7c2a187288f671ecc7b04a258a4614b475349f793ee3a5c79e82f11e152886458891c943f22c43d387a5121a1d3c6008d910cda35aa486c7a70f4a1e8c486499d9ede149475748b18f4a1e8402688b1133a19ac6da4a1d881621fe001887f12261eb2468c8d109c926de3d387a5136e357c69e86691a7d27de79e82ef05ee3a6a4dbc7a70f4a2fdc5fc866717d926d673e8e8b0f4e1e94314861b1cc2152417b852d1aaa354c3348667097926ce94d81ec9363354c5fa86691aa926be6118c250cce302a4cec7a50f4222c461f491d879e0f0417f80bf00a5235646a8634921f005c008490d9bde30e43368dae921318fc316862908b6117c482c0272511239e3d180531a5e1d34698408b8eaa1d4404548b5838a4b2a446c7dd13d602b44fb47dd814602945be4067831e02d400192690fb90196033800500c9222601c82a100f2161a419c2b501e1050e09f811a8097012c0a1482589b20af40794817898e12c23fdc4cf0b8218c236bc79f0dad1fde26b80f08e731e8c1948744817302e40b1473786c21dea08fc0190c8e4e0208cc11f000e046233bc64b07f5182e32583fe8abb0f8425d84848ab3184c6ef81a2896f155c1f0843884ef1554091813883e700849a1417f837201ec2dd817e83b306d41ae807902fd042e00192c102ad030618d85610c26076409c408b8f421e8c0858ae10116030401387a51bea26dc00a88130022349408081f28217022c0608027006a026c3d187a10f4a37d44db804d0f2e0f5430d83c1036e0c6c2b0813d0ff61fdc463890b121e1f8c00a801101f203dc0d58bbf133a1bec39c86670cd236dc6208ba100b2289426280e281831e843d1862d07a60f5408580f5144a06e43d28df50c520f3c0a18ae10636158413b890b0fee03046db8039027903063d087a307aa0f3c314814315c209dc48587f70c5a0f4c08580f5144a1e946fa8561063606e40608c41006e04f2060c7a10f4618b41e983d5021603d451280c1079e18a40a18ae127221a043168623092a49b213bc7a10f4618b41e983d5021603d451280c127221994026879711ce154a085c08b01821e8c3d087a51bea26dc3cb83d50c5a18a430d83cf0782006c2ac8581002203e40a181ab096e2b845df81b7063615844ce86fb04ee36dc22e84610cca1ce448788c70ff604e409081231aca378408582fc84ef1e8c3d087a51bea158418d81b70116026c0268797079e0f04333803d0e723104482890f1256231c42087fb027204846b2932705fa33540f2829d070a09da2acc0c101161e8c3d087a70f4a0f5431686290c360f4c1e7802f005a11740a18db715c22b7c34982330c921a2c3298549143d031e371876c8183008c3d187a1136e03040638010897b20b40f640c78f421e8c1ea83cf011618a4013814315c200b406384170cca1e946fa861b07820bf46b284bd024a37842a185490ca64a3225ec561063606dc3cb81391d363a5c3fd82ef118e243c39c40c1818e105c32387a30f421e9c3d283d50c360f3c1e483c101f203dc06081ab177e26743298b590e521a3437193272709031e045809b0f461e843d28df5009a18b431480c7097a376c2ac855d0cce19a46db8c4108be016402d80351742289457081b9098a4dbc071455d818e1e8c3d089b71eca008c305855d0021182e04587a30f420f54316862907a60f3c013802d1c56117c11d81431b6e310401e8ae0897b031c25e8f650f461e84314861b0a2a3dac755854315b9157607c80c115fd12f6063808b01361e8c3d087a51bea013431686290cce19a46db8c4108be0fac02c80351742016c6e28a2515c212f421bc1b90636158421b80e2818f01343d187a10f4a37d40638db70cce022c01789b70aba193c41b804d0f461e843d28df51b6e199c045802f136e0f3c1e483c10c164db41a68f1d0cc60a1c321933f0405182e7678f3701161e8c3d08d99067a3dd42768f1d020f0a1c12440c78f461e843d28df5009a) (q (ReplayFast.packedGroup 6 0x4ad474bc85124793a4e27f84e09d1f0c7c1804da98c9e36a2740c4d301e539f62ba811a85b70b6c0f14e618eba190a71ac78d0d91387691e86f711862122247c48f07fd38268d1890b2155381621384089c03148c29391089b6336c420d4dfd9dca21b26fac215039d37ce28e8497083d37c62708deda52e48f26f3c2711bc31b4c36647d581aa1ec43ea80829bbf0b446eed23d1bb749e40e94dd9919a375e47d87089bab1a5436a4dd38a0a13826e8c7c91265372e1788bfa9b8b21143dd4dc3830202626e0c6d30d9136de327802507fd36c624b847a9b5f22b42704da9804a078a6d0c47b084212041fd4d9f8f5a366692484089b2313846b5d2ab07d1358e37882c49a4703dc691491f888a00ac02f49138f021c12488c58b09c9242e24e840a91fb1b5434a88bc91e71c2c27287810aee1dca185c383061523c60da932491d706d497f488989862222470c3d9266d03060db80c091b30f7499c48d7836a4b72463c1c5255122ee0da92e880970cac0254143802a050a25bc4bb096d142e00c850a84ef06dc13b455d8b66157239bc79b0e6d223e3d2935a90df0c7c99346898f4a1a220bec1b502f91e163cc87848f0f1e643c341cf8386073a0e8c1c303a107360e181cc81cb06e407240e18372038209ec1b7027904de0db8136827306dc09c4135836e04d209dc1b702751dee3cd877a8dab1e7c36a485f90de217a41fc86f107d2046437881090c3231c4474815918e2052001c8610005214e43088528fe321843f847d790c21f5a3e8c8610fa1201645d88048fdf22ec3f747cf91761f3a451c8eb1145227e475889e908b23ac422483b91d620ea45bc90b116d222e485888a913b247c44e4859923e2162469c8e111e5200e47088028fab23f43ea48c9922623623e6c9130f99230e48888f09183244446b463591a618d2309c8c90c2522f6461861290d723043094869917a184a1dbc86b076d1eee43483b680071eec00147ad8f5a000a483c7a7017e241a6afc3d9251d06760d9819c833f06cc0cf41a183660682071c1b901c5354e0e39270858b071c16241ed838a07b20f4c1c503d107ae0e281ea834706cc0d14833838220ca3fbc1c10fed0ff601283fc8cef0f6433b460b87b2182a2a9c79f0aa526261ec89889a9b0f649a84ca987ba32a26a5c56b2675351e19293589a7f133c99e4d3d803a4b3269ac3d9262d34c6192930a9a4b008497c40f5838203d2077c1c101dd03ce0e080f287f70f641fd40f1838203c20c5c1bd031506be0dd81ae835706ec0d543f987b20fe21ffc3d907fd13e61ee84f889ef0f7427b44f587ba13d21fbc3d907ed10761ed841c88370f6c20d44fb87ba13ea27ec3dd09f91d263d287488e8f1e943a347458f4a1d123a1c7a50e851d063d28740835306ec0d447958f421e523bfc7a30efd20960e08824823f0f6408f4885910a243a433c65d2481086610c83b710ce20be485882e90db0edc309932910d9348e0c0817290c7218c1db4d1f876e21bc4364cd58cb612b4017841e99a7039c04a4cb781ee05d2655c1c52525329607380c8970f148c5c3406780de019a620c6e7260924ae1388248908324ac4204c3f804e4e7261dc4072492206a61cc1c5097923a62628613118623ac4748552984b19143454c238662092c1234c07838620640e74bf7850e00b40684bb9838e4a625c3c58925752d8e92c847e95570a1c0168202936b0d2c12446fd84161bf248ec4ed018f0d2c3d187a1018d239e17f89f711cd243e05f87a70f4218b430d86c90d960a3c25846fd838e1bf240bd24910951f7e37493048dfb0b440e6454180de063c97243d591761f7a14ec52d081502fe14e83cf0cc602fc1e9865513690a7632e80bf0a820a7431f87a50c52186c1e983cf0782194432c823504760bfc00b8817121e0f5448e80fb002227dc2a4804700a6308c55586fd093a3da2555cb870146280248ec6510cb2205c48783d50a8218fc31e86290c36301c2a484fd0a820a74311861b123a39d42d2491d893a3c52487c29d013626ba1eac3d3017e0f3c11a823b002e0f0417f863f0f4e1e941ea86290c36301c00889f70a92012c0278d4d1a962e145558d471a6a048c3338eaa901300ac48747b387aa18b41e980f3002603c205fc65d017d1b160149288817f0a745b186c50ca2196c05f8f151e3a202432c80bf1e4219443d98f1c817f0a745b1865b0cb219443628271017e3dcc7b488091ed20a7421089f7093a2252404c49d101102fe14e83c116c6196c32c86510d8a09c43d283cf05fe2ee47b2891d017e12745fb8afe97730a741e08b630cb20f3c17f865b0d8a1ecc40489b705de127479547b3853a026c1e08b630cb20f3c17f865b0ca21b1431f87a507aa18b4314861b08b6117c00c8c07002215244fb81af17721ecc02986fd1a9a308e5c580a31409301e07c854097f71ccc38448098f4e20245fd866d0cd2367a5fdc7a70f4a372c3358da0902f0a7404d86370c36205a5fbc6fd1a992d8e32d8b62977f212c93e4b5d881626c6384888311ff238447f41d38386074a48bc8e1122d205e40b926c935f0f5430d83c1035d150632d85408e3f0bbc4db45418cba1c7c2a048098f4e1e944d747b38f4e1e944d8454196ba0f041e782ff0c52186c2a0829d01360f544fb81af0f660a7404d83d50c5a0f4c65b8b870d8a) (ReplayFast.packedGroup 6 0xf2418a8f6f0e66243c41881991dee0b7479982d119f61114712823d042a2f9218ac7a10f461b9c3b5859d1cea0f743d087a30ed615dc05f94230c861204325831510ce3ae218ac0bf0f4e1e8403986c910ce125c788925708f10a9e014939c833318b4311861b28461f1c24a85a101170d2c5d0404d89de0132029c4eb0cca18b4314890f00a6022c5a7808f8c960fbc936408ba656241a026c1990116013202bc02b26f9014e41884eb0e96199444280bf0f4e1e8c31686290c460f3c1e080070016281c047823f0d621ab41f6938308c21254153809101ce01644d780570602014c10089f6854f002c003890f07b60f241e081630699015e03a80350f4e1e943d187970122016402b88d70e9a0c5461e8d21194e37bc5af8bbb054e0d5c188814b071223aa18ac7a311ce0c645838a6f17ce16c41ae831486331e9c3d186690632347456d8b5b06ae15842d8824e91cf1e9c3d18bcd0cd2328a46bc7a711ae264c4738c9d0cd22f2a4c9c7a70f4637943348c3491cf0d7c4c98b0517c629b42de8315862a239a4c9c66906322d4c56b85bd11cf158412748d78f4e1e943d18de31bd230cc5d98b55193e2b6468b82a707120d7418988d6811f1d2c50388310cca22141e983cf17424dc4473808f09de13c6433823489df1e9c3d287a309de022c3a68d931b2a19a460244ef8f4613c42778669186a1d3c5ff44ef8f4a1e8c6f4874f1b15023e04784ee91cf0f3c1e089af050e239a047c7a102e2044404744ef8f4a1e846f5808b1b2d13ae27586650f4a1a5c2778f5710621ccc4c988cd119219d443392611e2113be34b88850f4e1e943d187a1079e0f2441884ef0e66264c6d98db50c6a1d3c43c8d6d047e1ac416e848119f61bc41f144ef90621e9c3d18f01038618d443c83e50902120c35882691cb113ae487864b110a1e9c3d184eb0d5a08fc6b744eb8c960f6c3a58885017e1e9c3d186230c36190c356823f1b56167c27584ef26625096002841c9b5b50943584d6f81161e8c3d08d6e9b571e8c3d08d691b5a1d3c6d54d6f9ae21d346b7542da4aa0f9aa15cea708151c163998704a8530f949bb81d29bdb13841688deca84f0814a12c24b039d508e44287a70f461e8435886ab047e18e43b647c7910a1e9c3d187a10ed61f1c31c92a0a8432144163541f922e1d6aa0ec06f256950661ed9418a83700ac20e541980564e72a0bc0f7187d50561348244a7671e8c3d086230c360f241e093b30021504e43883e6a8231934321540f838e18d2a06c48109fe36daa05d3870ce950262c484e48ef31de443654079e4a3ddc1778f40a80b0bb451247d580d21f52a01c81b248607b2a00c26909294ffe3db81eca7fb08849fb53fb8fc64fe63dc813ca7ef00a40ff53f5884a0f94715c413080d385e9fa8e2b0416385a9fac209042a3c729f9c3230e8d4fc60dc88bd10d622fc3dc80e3075a04f29f7c18b06da046a9f6c5bf0b494fae2b58563083139e673b8e790c614fa6373859d01f613ea9f3c87f080d4f963998670a7c7108434753e18042077a9efc7310e114f760698082a7b7005c0f14817902e48f29ecc223272a08040f0831d07260c02755ceab1d520f5a9ebc4e910c94f5629384e0a7a713fc2bb84faa7a30b7c10053cf85de07b29e6c2f703d94f2e28e93c989fe13e29e3c6510c854f162ce80fb26494f0e24b840aa783125c36853bf85e20b1a9afc3dd26bd4ef61b582ab07ad4eee32d841a9c9b393472583d69d8f3b1c76283d6a5f70a4c97d53b98e6619d29dbc2ef03d14ed628286f8a7630bbc91e53ab8e661bd29d4c50522294e9e47f8828a72b195c9ca53a5a18e109c7c9539f884e3eea9ccd1232597149c96553978a4610229cac22303fd4c7698e8786a7274ac423e5391864a08ea9c7cdf312214e3607b915ea71713fc2bb84e2a71313849c3c4210a3a10729c2c51d08154e0631b841aa6ff00c401790bea6fb004c008529988ae4a629bdc84f0f694dd637384fb09f214cc2cb5251a4a2073a9b9c5ab07d14dbe1918744a6db128c223841aa6c70f946d0d377039d0c1e24e8da086070c1c1dd83029b433684203535b866249f29acc271247d4d5e3739338a6a7084c0f653518c8e110c1fd534381f2144c27d4db1884236c299fc5151a694cf61968744a67708c43a245978b22165c318533981f213ea99bc01f07f54cbe17b8caaa65349dc94d532781f213f2992c6e709f94c663d583e4a62f1274962840aa61f13fc4c4530b88fe4bfe97684e2a5f34b1420452e9909e0b1a96fc6570506089c0ff52dd8ad21512966c2f11ee54b2e17b812ea4af495c1f252c18032111499852b7863621b2954c6550886106a94fc02307f14a6e10481cea533006469a5293898e0fea938c65524e14a3e017908aa51b0bdc91f5289914e1fac0975287902a0eda479c8ff11e536be6d7890085cf0bcc173886ca4ff008c1fd527188861072925d24b081149ae16881d2a4d3120427f83fea4cf159c3a2525387b2191c3215245802a018a920d25708f53dce168923c9ed7108427f93309ed3082445a4f658e1219b40f64f61884a10227a4c7090e0a1e641c18dd19ba21e1a79ec42f08113cae16f820504013c8621a8fb69e2b1ccc37b4ed39b5e18d2767c49d24b611ea75ec3fb07fe108427f8eaf88123a9e95b84e09d4704b43f687b49d37))) (q (ReplayFast.packedGroup 6 0x4b1446e4d1b8cc6106a68bc289049133ee097840b19a71fc44434ca78ac617c43184ca38cb21e2c3924169871e17bc0b481aa95bb1a5c56e4c9fa4864924204870103d932760e282ed27fd30f615782448e330c8c9b787490e221c649824c358e364dba619c5670e8d1a261968688984b4c8c12942a385461b52603c5f3072e1c843ca47e5857a03d218cc2130cea0c640f646818d021f92602c01b0229300e6b08138980320543e480d703412fe62ba874897cf1b8c9734be5851250525e6c491266d2f2e122838d048d2eee32886db0d992e762e085c709f52e4e04c8093056a03ca5bbc11d022e0c9c9784b738c8a124c5afc6db0d5d2d6e11582f904012d3e89285052241013602693bc967f01349ba4597809a165a3fdc04d0ff52ce6026932c960f01349a44631809a18c21ebc04d07ad2b6e291840485630ac456cc25d04892b5e026824503fe080c12e831f07ad29be19882488f671ecc5da4a6d82962ce251dc0692569288645688f4943f214c1624a0787ce4ddc0e849f7892e101a4dbc24b048926ce2f38389269926be2828d9091a323441f4499395ea048451d492da6361e1a48ecb43175205246bb490f81f616740b7490d95ca2ddc0a68b72920f039c02f48eb8696091a473c80f02f9235e46488fb0cea3cac38448d1838621c2458c1c51365221610981ea80a711fc24b8053083d219e48a8758897b071429682f7097921665b28bf502462982418c2ed2479206621084068f8f0cc497447b39b1a05245ab47a780360252059c7db01651e9607c92d48f47082c45a47a18026334a38fc1c30dda1c7a3cbc1c30e3f20640e8466b8b16138a333c07308fd11de92384768c5b10841f346298a0a0f9a311c0310401186e93d850b909e48f2278cda107cd13be138824489db006c0c080f7023913ae0c6827101a1105e29388d087e749dc0e943d3805200421e7cb931702049452543c98e9a2e721e0c0390b0d0c5624e92b326d50666018841c82f71b9c321416b85e23762084c6fb0f09031e00b817a817f0f6c32140538a3a1392026c90f120e12b4063864b0f4e1e8c356824b07e612442408831017e0f4c1e78867046a014c24b804d084205ac0e181991ce201c46df8697021249dc9358f0a833301342108907092e014c4188867017e0f4c1e7823507e612040638491110a192c0b587a70f461ab411f824b062a22c41058c0718021a5c1aa837f09d613b40a2834110ae216448d892d0ef617f43c3416b879e0f0476d8e3d038a01b46df86971e0e247417f8ee30e3e3c02063c3f3090220c41e983cf10ce014c4878907095a125c1ed804d0f4e1e8c316862307920f0424a826917421ab431c80c71dce3b6c7358435038a01c47088dbf0056004c34b80111e0e4ecc0b587c6818f014c1f9848110ce243c48384ad110a09c431686290c46186c0cc80711cf239c4063882308210fce0268053106202fc1e983cf10ce08d418a8421116222143d387a50f461ac4a11823f09d6287c3a7866b0cce300a0ccc1c310ce241c24b8dbf0d2e04240638f1103323d6a063d25507d249dc0268053106202fc1e983cf10ce08d418a890f120e12b41ed84210c5a031c37880f30f66074401580631026346a084c86700a6241c24b888504e2208c44884790aee1f1c2088f24818f01340298831017e0f4c1e78867046a0c54487842124ee49541f486f103a2385c68d802b00c204240324053921e241c2568497017e3a1441880711dfa070c1f980c700a636fa1f9c90f120e12b405f8e8510ce3c7441883d3079e08d477e8071092e221413887a70f46192c93686ad09024b1c1f98893248607ac70b802b0a15031e05f80c71ea5066673a81988823082c0f5431588421e943d1890d0cd6199c61e417b8442077a05fc04d084202fc3d387a5184901360bd804d082e243a026c907009a20c477e817b0c9649b42488e5500da1e9c3d186ad0496120424b83f3112249dc18a43f388f611e434b85770f8e3dd218ac1d305a23cda0bdc7a70f4618b4311817b0c8a1ab4a0086aa82f701344188efd1ea6031c1f2925500a6070c46540c78f4e1e8c24084830d6209a472a40538d2e3dd443381991cea3c72026c885017e1e9c3d287a30f4218b4311866500a6243c418817b018e1f1c18a8ba107e6125435586390e4a1c9c28e923b009a3dc47ad8e5d0a0a120c1f292ab09c10fce18a8ba100a6031c3e388310cca1e9c3d1864b0d5a092c9d083f3009a3d047838e5d05a201b492743f390620f4c1e784f0862b014c06387c707920f041a68053017e1e843d287a70f46221411f86ad0c721ac431686230c961254487872707b60f3c1e082fd03ee1602063c90f02f6188c30d859f018e1682047d2a70589014e3d387a300a60c5426d81990c961ab412586230c361f1c2d083cf10620f2416e93a128461244240890f0cca22143d2862d07a60f044838867051e08d417f80f10822142c277808f07e626dc51087970dfe36cc67d86f11b491e5e72c8e8b0faa38ba208c3cf07820bfc2088b3e89df0f6c71044eb84962214138883110ce3c1c79283ef8416073c1f6d2c303d5014e0298f77110a09c4399883110ce3c1c792820b0cea07ac18cc7bd11bd0c56029831510623c1c7bb87330cca1e941e983cf0782219c7929407046a0bfc1058bf8862b19943d283d3079e) (q (ReplayFast.packedGroup 6 0x47e271ec64d01d938262e386309b6b077c1b581e09b6700141004cd38062107a56ec02101d9269e393872f0ace1d2215ece6b07c907ee3e8887a81db071c0e181c5232603b40fd8661057a24e61448202857b071c0e181c5232600c401491a31f860af42138cd323410af60e381c3038a464c07681fb0cc22aac85589a70062468c49c82bd081621f43e581fd040a00a47e1804101aa40fc5378adc99a7071c0e181c5232603b40fd8661155642ac31989a70062468c0008ecf090200a47e18005084210bc1fd8647234d2b760e381c3038a464c07681fb0cc22aac8558633134e00c48d180011d9e120449c82bd08162204400887d0f9607f410280291f864414002804101a6024c0bb8181229a063c0ab49a9884e0f924d3c93901da071c0e181c5232607ec33081fd0062468c88288370a3a14948d286e50e5e1cac1968249072237aa0fdc1c7038607148c9828903f525ae2b492f09273071c0e181c50512464a0fdc1c3038e46a40e2919301da3bac8d189a91b6a20dc4d382bd0816220c3f681fb005a00a485591051f86197468b824503fa37941598391068e08f4365914d104a1a1c0c7893912d600e409541fb8386071c0e2919301da3bac8d189a9057a102c44092b1106e00040fd82491bd60d1c1a4914d15ba46aa4d3c1c3038e46a40e2919301da3bac8d189a9057a269a4d4c1c7038614b488242bd8386071c0e2919301da3bac8d18db5092e2fdc15e49a78386071c0e2919301da3bac8d191a90816197443e88c10386071c0e2919301da3bac8d1820303fa00a4102822b1f86469c21793b893031ccc68e8674927b0c7c6f541f58b123b7a076c1c3038e20dc0e2919301da0a1c7178837038e070c0e2919301da0a1c01681f505f6198417c8ee283eb070c0e391a3106e07148c980ed1b6a0a1c016893d235226040fa81ff1bd60e2c08349a18bd617c427e41f583ea09144a58db3056a0f5a4c0cdb5038e070c0e2919301da0a1c01680d1092e0b7c18f81ff220a195c29691a70e662d724b9c42507cd2546143802d0cba396408340ed838e070c0769104929709241b2824481db3bdc0e181c71c7a468c8558db5038a464c41b80ed12e614b48d482fb0cc20be44a583d704fa09146f582b504b64fdc49c903f01aa3f0a15bc27d056e09124a5c1c3038e07148c98943912e0d944a0c2890489225e13382468adf0d0c2b740ed8386071c71e91a3215636d40008633031e453415e80ed0686225c23f8577269e05c244bc1c3038e468c855818f229a0d0c6da88932492382429291a501f615be0c1816c857b071c0e18ee681db071c0e190ab031e453477b8e3d23460b7c0e29193106e000431982bd1286149429691a5235203ec37284f905f6198417c84fd0b7e0f5c2bb85990b3a46ac23f8897122e03b413e894b0ade4bc411293f681db20dc319827101420924198875b0f021c942b6863101da132c36540ed92a2250407692f09287102c669812c857b071c0e190ab1dee38f48d182df038a464c41b81231342102c44188ff130209c40508943099a0af44d38efd13521c2c1cb91a905f20f5c15a82449dfb1e0413881c7038607148c986d30cba1b2a4c0c1c3038e3bdc0e291930512260277bc1c3038e07148c982890386071c71e91a30a3a3bdc205888311fe3bf40e29193106e3c2c2f8865d0d960924122838b06ca0adc1eb831f063a0c8417c81ff0a920014005856302353c2e0e381c3038a3c048c94f07845a4fda780c65d0da13bf628e82df0386071c3c087210e1646a277bc1c3038e38f48d18ee7893a42aa771cdeb03fd0af615e941501e11fee2b287fa9dbf11fc76dd2ed09c93ae614481fe9d170a244da4e858952107a73cc3230e9132de1a58cb69ceb099c738c345048d39ae43a92b126d538f60e381c3038a464c0188663106e38f272ec01b17251e9e13487a69c5f198c0188e2e9cb307fc72ac24507160c7c6f24e3d851238be0ff831f04920e2c6f5cdeb049138962fa81ae9c2f17bc0d740b584e202d26dac1c3038e07148c98db51bdf0a2432e8def1a2e38461c781ae9bdf17e42fd86d09bc709941234db58386071c41b81c5232636d46f14deb9bca09126f4c84110693796159836507ad378e0e381c3038a464c143802d1bb319740ff4db5850e1974083824515560d941c782b3063e0f5a6d9d31103f535be12c824492fb00b449e495d838206fc014801712f920de6b78837038206f40df81c7038a00844ae81171e12002c07b8e991d7624dc7398db31c3225f6110805c926f07040dd893c906f07040dd81c7038a24dc1ec80230a2a35bc327895d1e1225f49cd883703c23aec74c82211c3236cc49e8e729b6707040dd818f01aa24e24bec1c71e5e0714784862b0c3a07040168031005239cc74c8f290a86386429280d5128524de1e681c1037a0f1c1e883bf038624dc4ae8e3b12c7006c968495d838206f40e38d3d1c8524de49b82631add24fe6d583e8927b0a1c064493780ea18bc3128495038206f449b897d127a01ec4ae4937838224dc03f8079127d24de0e081bd12c601f449b4daba556138a6d2c5252575368610481eb1b2f4ca44114d9580da09a47214d938412364c40d929a9b2706ec0df92492486102c0f68125024e290a6b7c1c703863b7a6b6c023022d358635686af06de34862e6877e9a3b) (ReplayFast.packedGroup 6 0x1ec9b54dc7a8224ddc75a87a38f463b2a6a4ce8d1d6e0f340e081bb077e3aec17e82ed140635240518b889b7306ec0de81711daa1a5c124828f1cc62e84a1e88371d8212749314a19838206f450c8dc91af62d243a7807900f6371c64786a91b71332e0e081bb175628640508ccaa9331b6c32886caa92f1b9429e84fca92b0aa436a52b7879a0f1c1e883bf07ba525247ec2a9098a23f2699c561256d05f676893bf079a06ec0de83bf1d6e0bfc1778b811a660b0458d85db07120d642d8817c91cf16c41be835311cd3b6e76d847c91cf0d04473885c976f0df45db4c0186fa0d4c39a8bb7980221741a043c987921d443a78bb687930f245ca54958b123b1aa49d3f910d552460de81bb037e289c2aa856115ea1c5457d53e18ffa04f20cbc2a90ac20c6c1b09491032e064c9f0549186c216f426282a90ac20c6c436819101810e060dd8b95037a0e241c081110e2e34baa47c6d90abe51faa46c62b03760c5c3448b6ea91718ac1e6893529131e1437d87448e2b18ac1e687150e89521e0dd81bd06f20dfc5c494858e2e0442a41c62b26dd1c5e315871726dd52061e683bf05fd51fe01c813ca73b06f40df939c916f1494272452f90d622dc297547d837606f40a9814d0ea22bf2a3dc1c1037627941548b9696af06ec0de8b9902962cda536c1bb037a29b25aac1c10376279426284b9172e1aec5c84a33837606f40df8a330296292a19bc1c1036206f40df8b3316ae2d544ee8a3d16a60cdc19d879b06360aa426294799a3e23bc36a4bb396aa05245d95477829216f45da4a53837606f40df8a53029228f2943c121061e4a1c0d15475837606f43aa874f0f652e6e0dd81bd0e9a29b65368b9aa65751a44438406a4d7002c20d841f08421474995524ba8ce49aa79cc63f24993c6640081589c4f10949254e139e32389c1058e129e33082410a8f189dff3ce41688efe82c305842e2818aa8e717d40d5547186521d22a37c2b501e951b60378002a8d70a3c1245469838a000aa33c41d0992107aa32c6e30ee54ece9d98404a8c7232440d5461829a0b12a2fc4452835517644d847ea8b713fc08e4f338a0a3c52267c5c107fa133c799428b851609fc1eb448f803e123a05cc269282a2e841ec8491003e025405c8098a8b3074c611cc2305893c2e3268f0aa8af11049984ca7898e1b9c5ce86e7264a329c27d545587ca514e2328406a8a3143469a43fd87b20ff2a27c013249951363299252a89700bc06554498caa110c323868ea88f001c0495335837a06ec1a593348f5f1ebc4535445914e22bc921944390a650eaa20c2df177150fe0e081bb12f950f6a1e806900de38e2a1ece3300d6398a9b3c78b26cd50ee91f82c7287309c45375437802a017aa1ac331058950ce32e82890d9950c632d8418a85f149c5dc542d8a461494756542385ba0462a03c33126694d8629282ed17714b4621082050d213c1637293049cb703dc7624e3184124d8a6edcddb05890006000807100da38cc4b1c1c1037a258a6cac01b012500060e081bb037a00041478249019209141988005005a024c03680731c6e38fc71c89b51cb6365434b94048f4f07043d34001838206ec0008d93851e0322403ce0704123a42000c005000207040de806d00e64b4471c44778cb21b943214001801606f40dd816d066200b42bb847706960004122827100da38dc71f93611c8500060178027005a12040e081bb0496098c11f80cf092e01b40008e4888ef00140de81c125a100061e683d1046611dc0008f2288ef00047588f051b2638c2000c0010d2e11da0bec17d033e031440353ff88123b029f0c1390f72037a601c39f0742300c06e53bd8c56187433086630a914dee9bd82c6a76750b443e53a1879a0efc180539d89fe04625b4c1bb037e2da40908a6293fb07040df8bed154e00dc4fe539b864a0c741005383886a1ccc1f393290ce94ab600e92ac85b7109c25e425f84be0b6a4f4c44f0056106a4e5c9e90242272a9bbc645278d4dd624e8a1c8a97018c02e856509ae18c2089c31b0ac204ec08980e28a8f152c30b8546a6e30f641ed861f0c42116a9a7c3db099212c29a6c3d907b6186430b845a83e30c7c15681f104754d262fd81aea66f1634271532d8ad6158c20e532b89c24aae95583e6a65321e446e410382060262974c66126194b562b38740a58f149427052b3830205b2953c20107260c74026526d9a4a0f5a935c46108390966123824904be0964930c28507ad36ce32b82230c920ca41918db303c10d6e130835aa48f098c0ef523b86460f5a7bbc6e328213dd63248f718ca64c321adc245048e2f2c1ad4ef7884a0f9256ec505127d03b6076826315ba03b441b864d1dee3c449f04f6f8bda1da43ca4f5b87360e441244f5787264c427a9c5f71e830e5c3ca4f378bee0e443ca4f338bd218c42b2856307f91fee2f487fa9dfb120c1f24edf84c61934359435b803a09841ad8edf1dfa078a795c58926153c962c484e29e170014123824503be078c77383631e153bf61b18efc9e3b196c3664f11848e0914785c38d1dfb0ab41eb4ef781da0084773c1e3064a077a771c43507c93b7e130801d06b60c940f14e3d80164c9427d85630a912b76076825f1c7a2b7416d4d1b8062346a767c0d5008136d600b82211b6939ae016865d052a080a72cd201084e))))) (q (q (q (ReplayFast.packedGroup 6 0x4e4344819105fe1e741db41978382282c1b08c7100f20a840df8ab903762e540b885bd032e0bfc2b0831b1176064460141978382282c1b08c710542065c6c4879b02f206fc55c81710c560f340d887490702223c3418bff1ad20c5ca4783b686c305e40e08a0b037e2ae40dd8b9502e218ac1e683610ea21e6c2de87b3075a0a941548bff1b12223c35082ff1aee158425f807b01ba23c440581930f7204e23d9c3610ea2070450581bb172a065c6c486a11aee12fc03d87b3117e038405080a3197a1afc6bd47b38382282c1b08751032e36243508d7702f220340bf41978b7a1e6c0bc81c1141606fc55c81bb172a05c431583cd036206f40cb84c505fe1d241c086650aa623b447786950fce347c3d9830f17fe05f434487171ad204442af85e711790d860bc81c114161a7c3548d891aee01ec2dd8361101a03721b0c1c1141613141548dd482f305c40e08a0b037e2ae41d383a906ba05e41ac836118e233bc6c6869f1b12239c01b8d3117fd239e0e08a0b098a06fc55c862b01ca161c3f3856111da0bfc36b866528e1235e15484c525b121760de81c113ba2ccc0b882a105522c3434f87bf837606f45a9814917611ece01b831701ca05e468f47a38c560f3436d874685ff05c417f8d8a8ea305c40dd81bd0f651cd61bf878485ff06ec0de8bb282fb05c40dd81bd1a5e2e040a58b1a82e306ec0de817102fa2e8471c417d82fa18ac30e862f0c4a01d417f8751092a0f643d186e70dc615140dd81bd02e23a340dd81bd02e205f403a82ff0ea218bc312849507b21e8c31e8ebb077e0f1c1e683d10dce3b1c3718ed10c561d144af885d038206fc17883011aaa34b458f8a01155e354469c831b0e6a0d4c2d887be90bb18bc3128495084234fc46b924910ba00c49ff48d7837a06fc4258119059248f41788e8c90bb108446b4751837606f40b882ff02fa0f341e383d1077e239c42e863d0c721b9c3718ec71da21d4493f930f125625144afc5271d19251621084e1114e235e92488d71d96110c9ff48d78e66235a495c00500623b042918ebc8ea30f34315817d037606f40b888e710ba1b8c3a283bf078e0f443738ec70e9637ec0e081b10c4a06fc75f851b09061d446b98dbb142a2d045d28ac91b7a0d4c2ed85790ac22eda473c62b0c4a0f641ee8ebf0a36120c3a8899690bb05f43b881bb037a05c417f862b079a070442e8ed10e8a19749bb86431d96192c35287331d7e120c6448a1700f22d1242ec17d0f161dca3d1c7710ee61974351c6a31cc11d461e683c707a20efc27f850526ae3b1a353c6450db64ddca4c875d0d550bfe17f8247037606f40b88eb70d4e3b2c41b83cd03820f4412582631d6a08d410581cf24ee232c2348b0500f627c2353c4831d7e3adc123824b0046120408f8e0b0c9620dc1fd842108863b043538eb52536206c93b924928a6232a353c263262a077a17fc17d05fe160e3c59464897b194492942ff879a18ac0be8745037606f40b88ed10b063adc03a874b1bf606c41df81bf1d760bfc17787a3097a1a9c518895f164a2bac2b087330bb63b2c36d937716461d7447e85af164d1a9e1df874b079a06ec1e383d100f216c43a885db0bae15fc4b38b8516e22e0c76386c10d4e05ea3a8cebb079a18ac3a287511da112f60e081bb037a18bc31289fb13fe278c4ec8a0506a612542ed837d0e660d043258ecb10ba1b6c328868d0d16205410284210886067c25e8ec08f470f34315817d0e8a06ec0de81711da21d2c0e083c707a20efc3b9876f0dce3b1c2bc857f0f4627ec4f188e713b11e8e6fd81bb036206f40df875114622c9458e8aeb163615843548bb706a22c223a8cdfb00f21d441318ddf1d691d4603c81bb036231945b88c0118b5160e0dd81bd02e23adc0be83cd03820efc2c1876f28ca3b4475d82ff05de280c6a18b210d5201e4631458382fa1e2c2c183cd0c561d140dd81bd02e23b4475b83bf1d760bfc17789871ab24ddc3998eca8b0706ec0de81711da23adc0be874b0eba520475d82ef1ab634bc5c48b2106c216f41be83410e6e217c493457d8eba494a0bec1bb037a05c40e0862f0c4a3b545d08e391a2e3adc0be83d9256e25944a2849500f6266a0bec1bb037a05c40be946b1cc505f630e83bf13f21e540dd81bd02e22e8471c8ed50c5e026c0be892b0afa196c76084b1093a28622bec57d0b0618f404d8dfb0c5618741e681c1036218bc0df93770cb61d1c76084b1093a1d443aa8cb91afe2ad450486b90ac223f46be4751838206c40df8ccd14362b446e786b90ac223f46e6417d837606f40b889f90f4624ac76881e51daa18741df8795079a0f1c312877f1d760bfc177923f1052213c0be87550ea235923d1c1bb037a05c476a8697174238e403489f90c3a0efc3ca88370f4609c43688d49892e498a3d1c1bb037a05c43d192eb1d691e8e0dd81bd02e23b5434b89f90c3a0efc3ca8d49092e1b2436d87a29a9306ec0de8171174238e476a869700d220dc93149f9837606f40b88ed5049209c41448eb713f2196495b83cd078e0f441df86970b12371c3728ec693f306ec0de817104920a2475b828f1cc62e84a1e865904e238e476a83c70c4a1a5c6dc83db0efe371c31c89f904c61ab435f8d4893f33aec41b83cd038206ec0de83c71d6a0b7416887b116fe27e458c92b10146) (ReplayFast.packedGroup 6 0x24b43f94193837606f40b881490212044c57b81c113ba028458a80a316921b1c0888799029e06540c78b3306fa06fc51e862b079a06c40c9833705fe07c4431931b29110cde2b0831b0f81064e0a781bd029206ec57b81c113ba044c0508b1502e206540848b3306fa06fc51e8965079a06c41e88035006e00e45828b3d03260bfc3ce831b10c64c6c0ec878702221d743618681282208f20a7c109078e18940a7411382120f1c3128113029f1d2c3bf4113837a0524599817103762bdc0a781bf147a07044ee8837022600d401b8b05256a207c19b8351069e2c340e78b191a8e07540838e66866f06fc0de8149147a04240e089dd022600dc5828039167a064c17f879d006a259431583cd0c5e0f440ec83370eba1a0422f823b047a198ca084337837a052459981bb15ee0df40df8a3d02e20f340d883bf022251942f39287066d07661e386250efd064e3158688822718ac1e68193074206f40e0814913ba07640dd8af7037e28f41e683bf0226048419bc3011641064e0de81c1029227740ec80e30fc24c6c3f38b3303762bdc1be81bf147a05c437d833705fe044c090812303262c845a887850e42044219bc109037a052459981bb15ee0df44b281b103e20cec1db8351069e2c3458c86a506c21c3419b433b837a0524599896502e206ec3cf87991bfe1efc088875d0d320cde389864283e306fc0de8149147a0c3c1898b2116321c5c1b0410983b206f40a48b3302e206ec57b814f06fa07044ee875103e217f42dc85b5123a2d3419b833b02221dbc1c0860501c61f842c3931b021118160df81bd147a07044ee883700722cf498c83eb1eb1161e0de814916661d441aa879b03762bdc1be81bf147a18ac1e681b10fce0edc18d83a18e8a0bfa1c0c33b0ede06ec0de817103e20cdc0a48af7031e3ac219dc1bd0376052457b81c113ba0cec5a4838101421b1c58a4381829206f419d8b490ea207c42da8b4d037605c42dc891d0bfa2ccc1aa879b03b22bdc1be81bf147a07044ee81b1250e2c8438b82ff06361eec1db88bf102a038c0d180350072048c59e8b51081a352a19dc1bd02921d440f885b5169a06ec0b885b9123a17f459983550f36076457b837d037e28f40e089dd0362028c9438b210e2e0bfc18d87bb117e038c070803900ea34fc59e43378eee1d420f8c1bd02922ccc3a883550f3607640dd8af706fa06fc51e81c113ba05c40d881f10e9e04440bf8b49014617949438d3316421c5c17f417f8e9618741df81bb037a05c43a8814916661d3c088879512ca18ac1e6817f066e1d24386937683e306f40a48b3306aa1e6c0dd8af706fa06fc51e81710c560f340d8877b1236249c98d8d1f061e0c6c59082ff0e2e04442f3948883b306f40a48b3303762bdc1be81bf147a07044ee81710c5606c43078607097e131425c891d0f7e2d24350869d0ea22c3c0bf877b124e347c18b830f06362c1459082ff0d0a39e20bfc171037606f43a781798d7604420a4c171037605e4529814902fe0e040ec83a10676521c17f85610b0e1d44a3b873712421ee409e817102f205240dd81c113d6294c0bf838103b20e8419d858728ee1d4439b8925291e2e7c491869506f62df41bc8b89006a00dc5b781f10cca1a1c2a987be8b0f05c40bc8a53029205fc1c081d9290e0bfc2b081bb037a0dfc088837b16fa0de45c481c113d60d4c0d886bd0f7e13142c3890d0d522ea403d85bb0c0a23b43f387c901c2127c3638baa8c0b07040dd89eb0bff1314a4a4587898a01e4129883d26461f9c47280e50dae00d401b866503e22dba1c0c1c1037605c40bc814913d606f43cf879b0f7e2ed434e869f1752025c03d8df682ff07040dd817102f205244f5829b05522df43df86bd038206ec0b88179029227ac15487bf037a0a8448686a117521a7ca3b875106a60f2439b8925101e05fa0ecc1bb02e205e40a4835314a606c40de83c70c4a07642ff85550ac2157c5d782ff173e1c54a4681111a3e522c3a5877f28e907660dd817102f2052452981bd03b20c3c18d831317120bfc5bf871702220d843a8947728ea1cdc492891b26360e042ef8baf0e36520a1c0c1c1037605c40bc814913d606c43e484c50f0a1efc37d87a286c318ac1e386250e7251943bf41d9838206ec0b88179029227ac1a98a530c5606c40de862f0f76347c43283b70d2a249c96d86d9291e2e7c1b0838103b221b4a3b85bb0b6e247409e8bad0d3a00d41f587bf08c2199446b41d982e205e40a481bb038227ac1a985fd0daa1efc0ec87510ef60f2435d86bd0fba2eaa0ecc1c1037605c40bc814913d606f434f81d912190e060d8817906a621941b087bb0d2a22fc0e081bb02e205244f581bd01c201e403d890d123a1a84a4a87be86c307040dd817102f205244f58353037a12fc262891d0f7e1a8448680791849065e32986e3260905e60df8ab9131a18ac0bc830f063605f438c82fe82f30704505836118e20a840bc81bf157205c40d881970c1a18142b081d905fe203c1c083b6832f0f1c31281971b1a1dfc0e08a0b06c231c403c82a1037e2ae44c681710c5606ec0de862f111235a43d986070b7616dc2c3891d1b0200d401b83eb17fe118428d86e70d011ece0e08a0b037e2ae41b08c71111235a403c82a102f206ec5ca81710c5606c40ec824f1016203c01b87b917fe)) (q (ReplayFast.packedGroup 6 0x1f2457c890d097e1a8457840e3821205c406c80c1029a06ec0df81bd02a6289c18d85610382275c3ce81b10eaa17641bf80e315fa16bc1aa877b124a249c3e48d1f097e13141508af115f21a8448640e381820dfc06c85d90eaa04240b8814d037606fc0de8153144e0c6c0e089d70f3a06c407185ad15e21a743548af9121a0aa41a8931c81c705c406c80c1029a054c06d837f0bb21d5408481bb037e06f451385610f3a0f340d883bf10d24c6c3c286fb0dfe0c0457540db837a07040dd89d7097e1314578869d15f103060e081bd01b205c4060814b13b6054451983c70c4a038c2d785ad0b5615ec5368b310efe036c01b80e51601036e0b880d90182052c0de81c113b6036c59a84c505520424519831b0ac2044c0c7813b1baa1fe2072c1bd165a25840e089db106e00e40728b2b26321a041f586e71e95044e0e081bd13b61314154843681cb07040de89db0c5618bc01a803926022caa071c1c1037a03640b880c10296276c06d8b350bb6042451985610f3a04d206dc1c1037a03640b880c10296276c2ed810914660c6c2b0879d037606c407180db1602044c30988bd0f921fa43fe889f124a053c58582a101ca2cb434e814914da2c3c3a6886d02220e1435e8b10829f07040de89db14660c6c2b083cd07a21a7c53686ed162e075409e8035007208f43438b2a81cb07040de89db0c5618bc150807d01ca121401a803907be2cac34384608293038c0de86a10d3a2c3c3bd8a6c822703640b880c1029606f40e089db021228cc18d879d037612fc25c8b2d165e1a8458586bb054204441c481490225036e0b880d90296038c0e081bd13b6176c0848a33063615843ce81bb0362036c25f84b9165a2cbc34e8a6d029e1d340bc414f829606f40e089db036228cc2ed80e301b612fc596869d14da1a845878037054a044c3bd819112421ee409d40e3837a16bc2d68a6d0d3a2cb206dc037054a036c30987e901c5044e0e081bd13b606c430384bf165a1a8434e8b0f14da347c493877a818306ec0e089e502e206f4089947b05420a6c4868b790d422e3c25f86bd0181044e06c81bb037a2bb42d881c113ca04240b88a3306361e740d881130222052406084bf098a12e45c78b9717221a8434e86bf121a29b45bc835d0ef60e1c9eb40c182e203640dd81bd022205242ec8aed0b62042451985610f3a18ac30e83cd03620f1c31283bf037e1f24492873714da1dfca3287730dce03041808545079d05261e386250e961dfc5cd411381b206ec0de8aed0b6207044f2810902e228cc18d85610f3a06c408981490cca1b6c4748b96829306ec0e089e50c5606c43178135172e1aec5aa86bd172221a43098b7911421ff49f080a5094251fc01a840108be2e3209ac1b111f9044e0b8858501b1042606c81710c560f340e081bb036206f40df8109029616c40a689e514962e6409a86890e92223c5c6866502262e5c2af879f0aa623b4a4787c9061e1764a42817c826b03640b88109029606ec0a68b6702e20364084814d037e06ec0a58a4b0382279401b82a5173225a431583cd037a1d143a48653022604d4072807900f624345c786a9260a29b438687110e1e1b8c1e483cf1d6104d60dd81c113ca0f343158749022619940df8a4b006e0a9418b87e30fce1ee447686d7172e1a0c0a78b8c822713142618b970d062e32084c0d902e218ac1e681c1037a05243a48109022628cc4ed813502fe13142618b350d062caa0bfc1c1037a276c5808037054a05fc0714135838206f44ed8b01006e0c5c0dd8aed079a18ac3a48665031e07c459a855311da1b6409a41f1838206fc34180651c0d05fe0e081bd13b62c0401b82a5062e0f3431587490cca1f8c3f387b911da1b5c59a86831656053e2af813c82270f3431580d90e92199408986fb02e206ec0de8153029e2b8c0bf86db15f1064e9fd80e282ff06ec0df81bd02e203640a98a270382275c01b855311c623b498d817f292204443aa873482ff1b640aac317027904260b880d902920f3431587490cca04243448155106e07040dd81b1037a28cc4ed8aed166a2cac0a885db0f3e13142a9855f007223b443087c9087a16b42d592ae82ab0f3431580d90e9219940b88837038206ec0d881bd037e05540a989d7144e2be4577879f098a154c2af803911da1a54430843d000621ec0a788bd0b5a4dca0a7c0d902e206ec0de85d90baa044438a8af4829306ec0de8b5702a62bea089c62b079a1d12084c62b079a06f4084888f166d042606c81710c560f340dd81bd02a6223c57d40d982e218ac1e681c1037a052459989dd02120a941548b050f7e036444782fe81b305240848171037a2ccc0e089dd05521efc06c82a5160a0a6c58a83ad03762bdc0df8a3d077e1584089813b024221bc59041138292042442e8751037a07044ee82a1161a05c459982a90f7e1a845a185b9097e0ea41da81bb15ee06c43fa87b909d221ac3bd85e502fe2d2206dc18f032a2d8409d40d9837a07044ee82a5160a0a6c58a82a1161a06fc51e83cd07a200d401c80db01b22cf4343823d047609bc14a8e32821306ec0de814915ee06fc51e81c113ba2ccc0b881090226063c05080a3162a2d243638193074e0d3c58c836105fe158409c81bd0292044c0dd8af7038227740508b1501462d243638b3302e204440a7819506fa) (q (ReplayFast.packedGroup 6 0x1efc3228639174250541988271051a20343d1820b106215ec27f86390c1e1f9445a8697195243a23d1c4ff0f4643923dfc4ff0f7d1f8e40a87e90fc5202e2df86308fd319145d0941504d20cc4406828d04e2202c3f488318a7a1cda405c57b03864394741853d0fca20fc40590ec901b437c105880d21911fa641f8ae108211f8e40a8645217a42fc860853d0fc621e473781c30af6505414687e50fd2431240ac645174250541348271051a141440a8831066215ec41b883f10f621dc42992a31aa6138c73985890fca434241fc57b0c6e0fa41f384810842107420c80050056128c0798094906f147427088a7115e490c4298d5308224332418c57b038639ec418851d0fca1a2487148318662138445788531aa6432240ac57b1cde42f486088150fca43142c48dab0fc718dc0bc83e70fc63e4240ac3310a3a1384457880f90a6354c85c480d85a2074493b88491aa51d368548ba1282a0cc4138874c901721e43f4c6970c691f961cf85b524760e023f1c42128351f86015844f08391f7629e84f88f831fac09647bfa17a1e8c85f47b78b1601cc92f446b88d6138a3d9c2d110611e8e29e8ca88ef709c4a0a476fa58a21e4a2a475b80e6367a3a8c1d10dde19d239cc20b05a2074236ac7810eb51b0636087390c8a100431d857b174250541988271051a1d3436a84ff0e6e1d4434b876f0eef354c941884b05da490c20890908edf183c86880f9003616d412a811b07ae04fc0194751916a082c26290cc8e6f4394865820b08220b4496181d08dab0cc40e2874f219a0b4426286970daa1e2c1a58737214601cc3da474f884a104457083e68e9b42ac94182ed21091ce685490bf038639bc32284010c7615eca0a828d21720b4439c84ff01f2006c12a811d023600cc0c3813f07ad1ce686084250d7a0f9c3c588770e6f18e431b884f11a61be437b87750e621db4393833105be0b0239ad46911a91b0636085050e2619145d0941506620d2c138871b0e6a0b44343808f0b16428a39ac1c3219a426c20880730f6d1c6e85c90990e330b442c5808e8e2f11d456e471588d211b42b04713a15219145d0941521660cc41a58271084a42ac84b92830b160b7c271839f114e14746cc471184e21042360c5050d1a070c322941504d209c435e86c10d2e1b5686890ed05a21a1a360c8d10d8212041d346c1838649ec45a92a3041643b499b90a28d7b431486086970d471094a09468d8a0a42a485b81c50d13162434b92a48d0f082c2128a068d0b235417686838f7a1a06512861ba87248fa307c1bf037a0462303d277109e5162302c51d05be1cc439545e789fe32a22edc2470baf2f2c1a645b989020fa22dac2651ce116c619e858d177116be2d180c08b5303dc84b45a794421bda2c3d2f125e615a420c4585822a4bd408e457b84b60a0412245619156138a183c071060d036614b80d88aa7071c30d416b838e05aa185c799061513a60e39368899f01c49ba44c5838649ca25cc02f1c7912160d989b282970a840a5443d838e51b221bc3d9099d0aa60e192b4829319440a441138552044a1f5ce2f1dd50f3e13e8d6e8793004c4834239805a4de211bc239079608da1d6c45528a10ea61318f0a874f006c6e143a392a239aa1d0c65316b50e7e37192e087031b8c651436185123c021aec65d25f50d5632d936c809706fc025433b8ada51c219bc66319a50c6e32a89e8861f193495642ff873a4d220ccc66303310a961978bf88537159c61a429589b21f9210ec64b179907c61c88f6e83b3109464f8674832314140bfd3970a463a9a0bec5770a3a13f20bcc43507cd05c60e2842503da20ac92192c510f22334203846507c5053e1008203043e0874930414d87b6198c32141498db61a3209ac3bd07960bf2089c4c501c22ef4a4a41118b5218542d341098a5a1022072c36f06521dfc30f874881c7170c3bf40db86d21d943bf40d984f237a412940c1837606f40b880d9018205340a980e30222039406d85fd0c02175c579810915fa0d543bd89230d2a06f40e081bb13ae1aeca4a8af8821306ec0de817101c6044406c80c102a6053407280db0bae2bcc360895b03b21d7432186a5048d03961e386250e961dfca3e40db837606f40b880e30222042406c80c1029a06fc0a98a270ac207044eb879d036203941cf837b15ce044c06d8afd0ef624943e484c50d7a2be206dc1090f3a05c406c80c1029a054c0dd81bf037a289c2b080e5073e038c088837b15ce044c06d883f074607044eb81b102922bc40a581351219052e03e825282931aa41234113837606f44ad83c70c4a16bc2d68afd15e21b0c351877e81cb06ec0de817102120364060814d037e054c51385610382275c3ce80e511de044c48683510542036c30385af0b5a2bf4578869d0daa2be206dc927037606c40de86130ef6036c57e4113837a07040dd89d70362044c30984bf098a2bc43508af8822706ec0de814881cb04240b880d9018205340dd81bf037a054c513831b0382275c3ce81b10226243407281498b5e16b457e86a915e103960b881bd037603640608153036204243ce814d0382275c0df8a270636044c486856101ca2bf409ac69f11fa2be2089c3510542347a072c10902e20364060814d037606fc0de8153144e0c6c2b081c113ae1e740d883550ef6347c49282a90542) (ReplayFast.packedGroup 6 0x10d410a8a068e9b06f40e08090878b21446a9436b86da0dac4a883c506da0dac07980908e3708ac0fe46b180164e6c16e468d86d60d8c123468780960b24343871b0d1a42bc3a690bc8d1b259c07c84ff13d2191440786b127d2191407c863909f615dc27c851d05922e84a0a85b5066209c416e801b064e0ca418e81170d1a05dc4f881d1041643343f190ea93e3206c40f924924862014205841108e6056c85146b18c7203e427c84fb0bd209a45d0836301c61ac42d2816505ba006c19381168d632e742e286b10132025c0098824901f071431c84ff09f615dc27c851d0592389c46586351d0649dc96281d30812092c1f0925f00e6203c85149e981f218e427f84f90a3a0b2432290b3084a1024441884f13372e8419882c52155259e07c863909fe13e428e90a903861914860842512ce4fa44cd909892cf431434b8e26901f4fa45e5801b0af6091c1b183d7064e045c0c0834c8e9b191486f80d98416074406c881a8e37012c164871b215e42f40e1864521be082c5038b5903a210d4240881d24ee3e5c46988cb00263c5437b869721c21cc4871868d04d22e842bd831d160e026238dc04b05921d34322871b218210945d083e70662203c43d48bf85da1dda343c04b05921a1c36089670386191428290bf21ca082c21281d11036207c93b924910f2515446547e385de1dde91e8ddd1096092c35ed24326b20912346c6390c6e22fa343c04b0592191434390af217a437486f81c304162d640e8881f24ee22b4465846909c51a1e32282c90d1a1af485f868721c91af632282c90d7a1c6e34390cd17421ddca0a46bd83861af4389c269174223ac198871a8d1b191485887e30d1a1c4c85a49e5a52e13824eec2c924ee49540e983e90496120408149db8c6e128c36e86c90ebe1ac24d9c425133701cc38c898d8ffe221c43d9454930f221c20449698036061c132809092cf141486e49618a0a432a4afc2850405254604c84d3012125161c583d69257080c74781fe924b18e431b8924924f1ccc0b549258a664cb427c4923842a4e0a149c6370526080c1cb86d092370f5c17c891a92431e2c3b5491d8052080248dc2290401243631c86370d921a643b541a98bde06a2483c6450c7218dc30b879111fb1cbc73c872491ef0e640d748f189461b7478e48ef837e06f408a48ed855e03ca285c1d10a162072474c4271c051fa641088530fd1239e14483ea91cb0b443f4404b97ca012a471c3311741235e93b9255118607441f3866d0ded22fe3c587269157162c23e488f8662354a40ac81f10a21fa60e8820527a248f23d1c22d00c51cde0e187118e322352360c50521611a160e188d51042082494d883111691a060e28684870b0bb434042f38a463b4a0c4d23f02e309c44da40d9a82a490c388404b8fd20bcc31c86c1038603641c287a302e220549ce84ff111e03e427c85390a66006c39b811d031218c402590910e6622aa447c63905ee03e427c851d0c8a223c45dc20b0e9d228638c88af1221205627f81c30a0a13b4850908f00e61eb4921877b251905c627f86390a0a05c486e47a3a73a13fc31c8637217a141485f801b01f232a408e84fb0a7214cc0c4863109461b7436481f11741012e2518355088e1b8418d804b25e20cbc349438589fe430c28290e7003603e46548737023a14740988181212642940398ea305da433a179c6c10fd203641c282f30f462054450864521221ccc45586452122082c1349415107e09c4844887324864eda455c5330e82422418182ef05a23382450c2f70c8a222443d88df11ee0fa4240888f04161ccc0f693e50de6208c369877524ee36b2447cba1282a0cc41389283219922260e187bd0e3207b4104820b1f36428c009802b26bd2056843864521821ccc85c830305a20bc46708cdf101b15b43a047a3a18619145d09415219e1dde19882710eed1c66039800285e70bcc40688150a3a18dc38c864521ca082c9c18f990056107421090cb05a2281a38cc51d0a4e1e8c34b87189087082c9dc4719a12a2e8413488eb0662420c38c9088902b42fc2939086901b0bcc28e90e70f461a5c8778ba104d220fc1a58877214a4a8c33547a3838618d443c8269107d0bce3d1880d05e61914872820b0e9e423a179c2f30c8a4244105873309c2229c45288c924aa230c9f283e90de609a436984810eea1ac2406d0bf09c2229446186452182203479947a3a1ce070c42e8ed2870b42f4870908d0c8a437c10582f703da208c93b838503a11d3e17b81ed274e2fea278c63709e119ee16893b089e3112c33d86310bda1b221c2c2d121910bce17b84e1114e22943f5924311f64954965812d251a07b45fd83e907ce0e142af8209040e12ec13c843b1116210a06cc7e90d820364179850509fe100431c817109e11cde00d811a89e3505432282710e6d0bce27f84010c72141485f8171803603e43d18ca881b3205432288890c8a03645d09415066209c476190cc81b3082c21286870e9e13c40b882d505e60362444d0eb0d0e0b44867486f9c560f9a430c3e70826102242ec1c309c21c546b5483784124a6c0f58831849613ba40ad0c30c8a430421283e710ee234c78a880d85a242e23f4c6c1215242d45d09415066209c476190aa8fc742cc3dfc42503211e8e08d84fb0ad217a42a446c18c721b043a688150fc6)))) (q (q (ReplayFast.packedGroup 6 0x40c32289b31689217642e8525016a03dc5c180730b1613946d288a9092e1274400864b140d2e0e325916890bb21740e18b8290bb14940e180b50c962ef4282885d08e12ef632291f8977303e48d24bb781ee45325d6c073093a51b4a2e4bab81ee43d20d4c63903512d8e1059250964303e48924a07975a431a4d7c525135d263624e8b63121511c629287ff0c6a4b14456896108e21392081c0f9164102d6326898d016a040c5034b2d86920922081c0b5131a040c325864d220d040e325898d016a2eac081858b1b4a12743268b2c820702d44c68b5b0a4a2eac08186970c9a465474591b4972b03dc8784103931a071c31a92c51216040a05ac98d016a2e545cbc07316ab071c5aa4b958c960f525a8c0f922312cd607b90f287ab03dc87b410381ee2cd205ac103131a02d43258bb7164a03e48ec40b58c962be4081898d01ee2e545a883d5172e01cc07c90d520d212740c780b528292ede3258645176b03e490d4bb38f3e1e743384baf81ee45e2081c525131a040c5d58baf176301cc2c584e8975f192c307c0f722b9040e0e48b95020622b496384ff0c6e002c307828912860924101838b15ad2eb6147800b0492034419892be97571494176868116ce221c4578961174b11bc2724b9f8662345a5cec49701a12e6e2928910973303e407b9160972f03dc07c9176972b0b4431b800b10292e4624e8066835306a497782ff0ee52e3e07c913e96e303dc5b84b5981f22d625c6c0f721f92e2607c910a970b10943434b7f851e50524c6c1c716fe2e1421280f901ee19344c6807300e22d648a98b2516992e1607c80f7038e193432291bf230e01cc5aa4b7f838e2dfc212850512e621cc43b887924924a8c31a84e308de101a4c6c00313192e0e2128525147a21fc23a8e2696ff071c28280f716fe15845c0c64521f92dfe2828b7d838e14949638d91115a1c5431a487f90fe1a1a5bcc5050cd527de4fb926496e303e48c34b6f851e1b4259bc64d166d2d6e3268b5a96cf1ef4a214b5b8c96453a4d8c9b102112d6607b90fa96af17e40d54b5183862d445aad2b515f52d46035806916a12d4e24b938496a32c2c59a4b4d81f203dc8508af922c12d1607c92069687192c8904b4181ee45a259fc505258d2cf621284128fef01743fb8062966f192c8204b35a2ba2be484e4b3385da2cc6415885128752cb68ca8af9215925ce2828972965701ac95a4b27840a3ae2592c7b325022ae2591c0f722a52c8607b916c963f1f6c0584b1d81f247da58dc15d100a214258cc7330a5a0bc45ae4b1790a20b1258ad2e5080d2c4629682f119f5209e0578827247d2c3e415923e8d07071434188d495f70b4457d477785a21dda586c7b322852c2e16888be90e321c477b4b0985da2c161048b01a80607424d4c42713512bf603787fe95f7207c428945895f3002c5194af7a56a2bd6105881f10562bbe0e7883108212066924881895db3d6c1a64ab984162ae2575c203063e07fa50cc8a5115e49dc50c4ae781ce0242570c49712c12b263c586ca95730bb40f64ab585f2080a536c0f722dd294e1778c38947b149495c8686946724dc31b8287155608e472a81069437208450cc85328b1285e198946a935338ac4d44a15884a3f2a505c1ff04060c7c11e4a09a34e084c8c94a0781f2281632591ae94070a1ca0a4751842a1d424ffc2d124f6181c46549f1886a08549b149dd85be24e2450c5251141222624088888827141420949db884e101a4cdc5050ac3162c039856092d70abc1eb49618a4a102a444c42107f120fe14782448f5f14943d792c68f571eac0bc47a184d21e82389d39310e91b062c58719115e137a209c3e708261a1e2928408882b185430f854281b30f5c9a0862b0a85012e0258687082a0362358c4ff140d124e24986308d1b17ac9f6441580621052234c51d066d105631b939b17420d8c16e41038c6e1a3435840d98d0e012c16486390c8a040c07c846909fe13e428e853d0a661d04360841501b2070c31c84f90a7a13ec3228e8321d6424417b888911aa1a5c8768b3f04d2122c4ed44158c8a430486187330036430431d89f1002208dc7c88415042a10d460946c18c7642a485990b5210a1d3c10980571f1d11a60258687020603e416484690d8227c40e1864513f6281c5ac81d1103e207493b887911a6232c2368713086a3c54134883f0a7a3e72389c645219a327484846c18c8a0b2486088d710922e8419882c5217111a608180f90d0e191485490b3140627c47c741038096191416481030d8225ac4ff820b03a22074427896111c60b12081c04b0d0e1914164899b0e26070c32282c9020627ec5038b5903a2207c93b8879115a232c23489dd086a3e6426f82690a3a20fa4eec64509c64392081c1c3002627c40818a0513ba11d43d44a058592277442488a509c62e8419882c52195040e4f8801303860b2446588d124ee12040e9824b02051c4e0e190bf2182235c46586970e2643124cdc04b0d0e191485490b12166280c4cd8f8e9407084c21a817910e61f344648041022619ca4cdc9f11336162c2d4499b8592138c4578853133527fe28290e493f7082c1048f9a93f3060408b49f18c76015a4f4c6210b8e2e4a4b5c505217d259e0488e81013125460058007089e018a343cbe50d0d0db616e836d022d203e193896a8fc7) (q (ReplayFast.packedGroup 6 0x3c32186e315ee051471e81111b3e3b1475b8eb49d8b16a44ff84930cbe003c32186e315ee051408883df1b3e35bc4734af78d2e2bda738c1c72569168e74d8d9f0c4a168a6f4c18f02b927fe4ff85a91c7a197c2498e2b1bd239c475b80731d693ade198833d238647b412382ed1ad53ad6249865f1c5638f40058cef233247b41688eb49ce3124c32f8e2b13fe3adc0398e709d6f051408883310182239a738c65f038e002c95a885113ba0b1a6f4c4930cbe38ac0a281111c7a37a47388eb71d7701cc6774eb78662030474d4e719e2e3a6a6f4c1450926197c71581111bd201cc7384de9866203046f44e71838e124c00392b510a239c41624de98016001c1e7825f1bd127fe2d48493038e03dc7628e9b13fe2c8a758c1c70552493c4288c228b533a142d44ea78b164bfc42e4d9f9d360efc0038e9b04be367a677c1c719dd37a60a78d251bd1327e34b903a911f197c64f45a981ee124c32f800b111e22a42d4488f8cbe3a9a2d4c505167a214c0368071200a398c74d8ba1111e16a2753c1c70016000c7534e559caa49aa753c505167926ce28289b29d2714747494e3d9d4e38f432f8493001638ac8a182d11d620cf475acd5310a221244269277122a074c12586970b1e01cc698875909021dd43594eb196b23a9e74284930cbe003c32186e31c7a362c50cc5890a0a0b4450c84e29a9314746a4841e9c7b124c71e910b1d473a9474dc0071d3538f67428e3c9d37097c13181df1dce3c42742c1c7133538f671e81c71b161a5c2c48e838a0a4a92740c50525562de22d7c3bf0c4a0f1c1a685ae9ce30b24735c26303c5398643c81789cab162424b930a9c7b124c717c65f1c57003c9864e0b849609c41f74aef84162bba6ffc831039d30061788c009bf7214c3d94df785a2154a6f4c2fb07ad2bde07c8af69bab03e407b91889b9f03e48a0415182a24b2a6e6c06f031e36d43da4dc98016239c9d0893897ff01bc0c78bff0f69371e07b918e9b8703dc8b14d4b838e01bc6a549319262211413c4dbda88a13826ddc0f721fd36e607b91709b6b1fb40974db181ee3ec26d7c0f722b536b6036902c9b57149c4f293be9b3f0d3406040c792ba031a6c6c07100da4022375c6eb1269362e07b91009b1303dc8b94d81915243426bfc0f722ad088607b915883e71ef430d40ff845e07cc07f8950818f36d49fe8221018e08040f082ab07264e6c1eb44f389e6190a6bed3950446078495381de809b4e6c0264d7b81ee3ee21adc35b04c21d326b9c937050e0faa57ec1c515f91c660768718980343fc1769164969b092c1204af781ee462a0f7c2ed03dd124e05a849315ee2d3489180f721f218e431b800f2822442457dcafb115a2de25a6c0f9226d2bde2498af717562bdc2498b210a0a2d340e18560971b092c4754b4d89262bdc3269104968711ac31a4af789262bdc5ac8c010c8a2e3428282d1168620845a681d104162cd2600caf7092619345ca4af7838e01cc6008d73092619145c781c70c6e002c57b8b511aef0a2449c824505be35ae1258dde95ef2bdc4548d6a9ae7124c31b8d7316f21414457926b0c7218dc21e800f282212b48424d73892619345c44d6f837e18941e381bd079a18ac28d9422980314146004d6b81f2423a6b4c331058d35960e292ae9ab74ad4599449381f2124a6a5d2b5166122fe1768e9a892722fc38b8493038a352c176864d01ee454c6accb3100e64ad2394d4150e522e826a5c8bf0e2e19348d24cef85da4dea65cd0cb01f6426a5fcc4352631124e2498717117e32e2454cbf91151124e249864d117e1c5c77988e6997319348cc44938e2e02d445f864d236d122e2458492917f03e465c807319de1c5c45f81c3256a2bd4322920699df22fc38b91cf0e2e22fc79780b511ce47fa65cc8bf0e2e040a5a6c82110a632e257cc64520e522fe16888bf01f21c5c5a68d4b028a33bc57c88a9217d2be657c8e7f11cd2d3616888bf0e2e2d346aac07116a933be6778d4b01f21c5c05a90dd0c8a2be49138b2523c1352e0378b5499df1c5c05a80f719dd350e92083e49a6714f41cf44ab89020f92252c4ab094a18c2698c879113236c41f24cef81f245fa670c0f722951c5e0768505197a11ac38b8634997b03b42828cbc99bf0cc45d0903c997b32f495745c38b86168266ac0ed0ac1334e4578ccd81da000a58dcb1b058d11ae43c88ad08d60fa265ec0030e2a235265cc63700162392389c71307d11c5e38a87169947070c3ff4c9f8a7e3a1248dc27d123532261688a1a98e303dc84d4c65859205dc26e8119026204aa62dc1bf078e06f41e69422986b0b4446b48e391c6354a48dc2851235304e41581ec980703dc8b54af780de2bda600c00316852ffe401815c97f3002ca35828f095a059c0684bcd90f22bea5e5c0f722a12ef6122872986621ca25dcc52705e236bc5fd4b83915a24025a1c63700162cf2226c537089a10720b5c7330a4e05aa59ec8af10f626ca503c879115a26ce9c483e69157149c769415182a21392454c00b095a51ac66a828f01a20e3ca3940b58c9a02d242ec073115502d6454885d016a4412454c8a910ba02d45dc48a990ba02d4325864523422cf48d3485d816a2174590885d016a2d0c05a8645224e25cc43b92a316f22eaa42ec85d115202d407c864b23ed22a642e81c3016a) (ReplayFast.packedGroup 6 0xa446f5469385fa0c7c34945b9a47a3774428824b10f216e43594711831e25da142c99b050a2eac50c871113360a146dd85230a0a13844578ec519122e52388c99b050a22ac92546338db61a2a116c22d0d1d158635586b50ed505fe6dc86331b22158437d8711050a14140bf8b7322351c460e48285092614145db45619b7218cc6c88523038e002c2c589110e22229c452924924aa158456d82890cba0924101833128812b6e142911b084a3bdc2328ada8ac318cc6c885231b722444453924912160a142b0866515f636026dccd9105de18cc2918f6e9b23364414285610926003c5f38ed49b3f2f9c8874d91850a1584249800f17ce2bec887417f884a05fa2d4d2492486101c2d481ea9b1714147574d819cea002c8819085221a24dc14381070cae0d2456b4b85926e0a1c0838239048a0d241158de48c672bec14288ab09262e12142c2851b0218cc2828715135d36062388284980714945b3847308ea36925b3c1c7143a11bc27448a196ce221a142c28511562284601446b8c6a11ac3ff48a19432228414285611156124c5e58dcf13cb098c47548a1850a22ac4f29068850b03b4450828494331584249800f17cd24f67b391bb1afa48b2142c28514321584455800b1b0219741448f29127209240ff83491279360645591cc9ab74e8c3844d59866236aa142ca1915f635642b088ab092614140e380071b22356c29382f11b5637341988249020e09f41428e7b1e0242ba6adcf67237634941e7825906923c026acc5611156124c007930d0cc236425bec27d15b128662828d80838b07146ad45618ac228646c5856114322df46c44c39884a082c61c4b7d8a0a2df2670c70908421cc43484b7d96fa22ac50c856101ee46125dbcd9f1b9236f476a4b85a2123a8474d4b3f8ac61caa148c2fb0522080a511c1b3036e04a23cdc7990f361d5a50cc5610926286459f8a23176d2cfe249856114322e146ac8dd5167d2e165118b94967f288c6704a198ac2286459f8db9170a37546d74b858ac248ec5d585250d2e2eac17b80ed092618d44668e27258a490c536840903da194436d85a8967f15845d5923b092619642828b3f135e229c4528481249249dc92a8b8507ce29b421086db0d1e509c357447181da11c2928c4210d0d48ee45585612496300c249923b1796288e07b8a22a49703dc87c523b9156158491d938d1bab03dc6ea524181ee460291dc5050f66000c2358850a0d303dc8c1400381da000c4578f249d47148c2704dbd8a460bbc6de45618ac23a8c7638e5b028a124c51191108ac33a8c72d8ec31d8e44ac0768c89110e22bc44d887b0ac201cc2c5945512223c461f0840308f13b1e07688a09d8703b43884ea39cb622ac0a2913d1d4637548f34ea39cb622ac7659204834703140d14e5b81da1a5c3884d7d8cae35f26eac00b12860a2432e82491baa080a6cfc6571b3d2bb6147946b12962bb4a4c4e5585e250ba6eac38b0699288e74d82631445373e7608e9b22a1372674a8e9b220536467898e9b232d36060e285609aff1ef457749dd8cba2772455c4db115535ee577920c99bf490c93b8aee9687149c3a7415182a24ad2455c65b1156266e076899a915714142d18b431b722eac29380ed1b221c544558baa96872d0c249800f01da4c342d18cdf0d2e36042828ec699bf03b40058d489687168c5a14bbd84ce0d0c1234b438926003c076930d1b12141434b8b431ca92e3e15c80f2915703b46dc85051155199e2c588af11364e3c3334b89977a091a591c6db0d1d16a610293e28b47196c5c481c70b4635fc2d449519742505419882711d8516a659185a30b52337c5c48dd5164a37fc5b88205041235ec18d87e112a217c496e4b238926337c59185a31d962e22591ce5b1d362c8a2d1cb89171e168c7888cdf0b5247ac0e380730f6a213c9664d4b974241122d1ccdf0b5237242d19198971f16a466f8dc917310b0e164820505852e2666f85a91b9e3a8c5c48d4b0cc619545a88b8f1eb7082c6ff4d4b99be16a46e78b591e222d441778d4b1152423a788c5a91b913a8e66f84931d45186e30d927c99bf196c66f4dff9bfe49f419882470492092c13881cf25864eda6ffc84b1092490c93b8dff276d054629387ef115a05420f9c2ef038e1a5c94881f311a93b2e0e38d7f80e6356a66fcf5b19bd356634b868099bf337c76585a91e2235fc6ac4f6f966222b44884d7f8a4e0bb459888ad1ba5356666f85a91d963c441768d7f038e3562788d10f05de2e54a228b7899bf196c66f49e58a4e14144f292cc99bf3dbc7888ecb0b523d6c8ce85270a0a13844578853277e337c2418d909edf3c44765865b22063d6e005850505a2286c59e4f158a4e0bc40e387b509d21fb4427812f02a64efa788c5a90cc637226f8c2f10a4e37c2785c2f10a4e24440c792889e03097c9364ef38c3a18ac2a2924a9dab3ab474d4ecb8cb6168e249800f0c860f7c0038e9b04c603dc2d14ec780e21c549574ec589263a6c07b8e8c9d6f09c45dd45a38c4a18bc30e874d048e12542d18eb58eca1aca6a4c635115a3522738c8ad2811367e005800727b1288e1df83c714453526488858b00e6352258bce71162d2dce131894095ef120c82349ff84d22dca2d4c5a913fe124c32f800f0c861b8c57b80731b3d38f634b91c29b3f124c2d489ff0cbe))) (q (ReplayFast.packedGroup 6 0x109c376485f87be20e63178625280120ce16e88ee904f1b8c4904813842a084c76c47d581da1f523e2c03d13911bb607693188daf03b495746958aee0cc40604053915a226400580528cd3180c24794570c61180e28b85190c61173646193b48b1b17c42a243b38ada39f21d7c42f0cea347420443ab884a21821d2c4830e250dc62b8936e861f1d1c61982af8ada13e2155c45b08be0064305427f8ec21e52129c4c7043712542e686ac83b7162c2c49184830719340ef416192e200420afc96d002103f632781de811302241ca80fd07560e9430181b7036206e40af8ba10492091c155826707ae0c7418f81db02c2060c4e189cd002a01740058027252e0bfc0a289d50eaa0d043c3885f1269076e1ca81b7036a06e44dc8183817a076a0afc08901fa06dc0da81b90306099c134815f043626e20afc39502be062c30a81aa843702241ca818304ce08fc07e83b3074a180c0db81b5145a086c13f809b03560d342fd874b148224c43c3421b836a06dc0448395030603f44a3826902ce005492681db906618640d7418381120e5407e83b3075e0eac0db81b5036200d412281db04a602f40c18947145609fc0b38bbd128a0f5c5178323063e28fc51481cb04a220e4417821b0cda28d402887c484ff0e540d34183817a0e540c1425381fa0ecc1d783ab036e06d40d881b9006a26e44df815f06ce2c1c4a28323063e27044e889bd0396094441c882f04361bb433489d3139e174434e8015012a062a0edc1b7036a06e4157827f1372060e0af81a6811303f40db81b9036626ec0c181db011206dc07e81b50366289c1b381b1160e2514191831f148e295c5218253148a08fc95581b7036a06cc51385d1031626d43bf4253836e06d40d98a2706ce06e44dd894907660ebc1d580350396094441c882f04361bb43368a59149a1744028804902c6062a044c1b701fa06d40d98a2706ce06e44dd83b3075e0eac0d882df006a01d407380eb011250545838945148a09c418f8a47061e094c5218839039620bc732821700e2209a0c1c1b901fa06cc0db89bb036206d45138f571742091c0c1837106460c7418f8a57148e290c2c686950ba21dfa34ac323063a4aaa2c6c1b70366292c3a5858d0dda29622c6c1b7036a06cc51383710c220ecc1d583a50ba21a7c0c58a55028a19a436b8695068103f67ab80fc856b162c0ac40fd83624ae419081b5037206cc07e895b1276060c58381db856a30f20c1c249048e0abc1b883d681fb060c0d892b9002a0c840da81b903660b7c95f802907a6204c07c80fd0602275c330805503fe08e448d8897036a06cc5718ae906620d941a28ae503b6072c7818edd1d663994778806f0b1a2c6a0c1c015064203dc0c183d305f9060e0d892b9064206d40dc81b30c7e256c49d82fd25b2060c4b552b9802a0c841ca92b9034e06bc07b85ef257e0f4c31f92d904fa0f5c0c1834302e54b666f593f6a57f0c8417e52b9872a0c8417e88ab06014ade1a38248982728ec60952ad8cc6031a955c1b703664c4c52341c3838610949fa840724924cac23688cc928b0c744a252a78dbe35827b2c8fb2486492429182ef1eca4e5a94bc1150236172c0c5528991520042529c52314a54a1e32a86429c3b16fc2f6863087db08241f681d085070bb470e42278506089c0fe4de980de37a2941d46109c535f61468d7ca4e749cc940c58b0b1e487a939d17d0b1245da15bc65d056e1b2a936c85522b216248a948558b1e2152700ce010a4a46ea935c0252689499693291ed0b1e4582932c5890b16459a930c61f0b3d1a5634a885a95b7149c56d812e96af03245ab80cca4770d3c91d525d8ba2062a925c5d1282a062a91dc31110c541a691e884b249204227b7c5710e8138d632d84a91c6902ee04984cd01762e4a319c6450c651a8e0e186a29dab191436d86af0d560dcc2e4877e9d9f0e045f3839f0646191c3a44ec5885e4f9a757c5bf0ac617a431847fb8ff64cc274dc06d090611f23fdc3ff0ff613ea747c2050a15382699883fb0ac638226eec18112cd2e261318b889237198448d404b80ea012a185c5df06152636038898c89731b9c25c44858f321212063c029018d1e8e01487a2886f10dc6db4a198c922862148c6610521097e010825e9bb3193474d417b87ba05ea226c65f089924e632e8938829319140a443c9804e0f2248fc019123d1f8632a87e0874750fc1d14dd58026039c01380608fcf0a3c5dd40e18fce03826cbc20910620b1c1988249048e09c41258d9703d1373e19382dc9b9306340ba4dbd825a319491e4db9805209526c8c3db24b90b0e0f182c303bd36061448dd8820f2aac11c810711560e2c7474d7d85020f5a2e1c5c30ed907be34d86ca838f071c0f74ab584163272255c421095524de21a82151d9d22ae330802d050e24dc55a88aa8217071c03787b5109e1fb427f818f02150d6e00e835a9ae7229c5cd4c89892e1e2c1b04a33805a28ca120c24b06620902632c2c90262046a5dbc6491af92e5614493f682172ffc0858c6505892e160188d72967b00b432b8b8495b71fac45384e4906308244258849248649dc0f488312535054617881c702a220ac4288adb247d2bee9468adba8724efa45fc1c7117d1fa6018850505a21fa459e4a19801200346be46058a0a0b4437b84e10c0a48f2455c239050e) (q (ReplayFast.packedGroup 6 0x39aa0a9c02311de3a640df81bd02321454752872d1d1a002c27f8e9105a20bf40e881bb037a207c40e88ad109e138c94182c502a62ba217ece9107b20f340e083bf037e081402e8e07100e085474a8ea90cae191c1008bad060107be31581bd0c4a06fc08c801b0147146c07c88ee813b18ac1e681ef0e8a0bf404e865501461074005800508321f840cc83cd037a191c34586910b0a351c35f824485fb027432a80a3083a002c00283db05fa1b9c41942fd813a1954051841d00162caa0f7c3cd014606641df82fd013a19541ed86e31eea34cc9298d6e814702741ed86550c8a0ff204ec3db013a066433183fd079a0efc05183010e420a240f7824481470f6c04e81990cc60ff401883cd03820f440df8201014650dc11e40a38cc600c44ae864f01450ff6315861d261a264a051c3cd07a208f432683db261a05ec779409d80ee0f340e081bb077e06fc4ce806507fa0bf40518e191c0e38547018e291c1e0bb41058b6513da027464e40a3879a0efc1fe899d078e0f444ec80a31d2a3aac7488af51242000403780c106963a32051c99d10260f6c1e683bf05fa10345b480a31e6a3c2421a8a551e4e1b8c32f89ca81470f341df82fd10260f6c0518f1b05e23c7c21a86e30cbe3c3c4e5c64b0c8510360e081bf1395028e0e081bb05da10345b289ed01462fc24ecc81300ee0f340e083bf037e39bc72f82fd1ce60bb44e5c9fd13da00e453043fd933a0ff400289bd84c6060a1fec99d07b601dc0108011137a0ff4082926a937b07040de8d3d037e267403289cb13be27bc5008a31137a27647874a3193b2386a4dec213137928064ec8e7693df27647a849bd933a26f24efc1c1037a34f472389d98926491a4dec1c1037606fc06a89df137a048407649cb838206fc03283cd078e0f441df8e071d2a3aac71b8e5f1396084c06a89ee93970f341e383d1077e381c75584351d3926761e681c107a206fc11d82350056005c02f407780ee009c6c94077948201da4c9c17b0a8910361e681c103760efc0df82ed05fa29845b289ed024600e45fa840d13f920c64908af4828f01b4490407780ee051c0068d92860b145465442338d4a1db20a3c28f0f1609145f3865903dd01de4ce8831038206ec4be862b0c3a152403b882b10a2051c1198a551e120bc478f4233828e07040dd897d142e0f341df830504660b1c79d4233838206fc29693bf14022abc784803703d9051e0e081bb12fa3ab474a8147247e09c4124935b1d31051e0e081bb12fa278a03bc1c1037625f44ce92c513b228c42058409092e032c00589e3079a07040dd81bd07a206fc4e58993007200ec5288a6b0466248469e800100ee051c6658e389463278c2968a471e3d278e7568e9505de3a624ecd2c5038206ec4be83cd077e0c144ec81c1037e280455780390811276696281c1037625f41e683bf060a18740de8a31121e278c4ec8407092e032c25c8001124128c6a168ae31d49278e746852d1da127660dd81bd037e27645188a49028e24824ecc1c1037606f401c892113b2051c4f14831838206ec4be8f2910620304198834b1d823a8475d8f129c3f2484a104831933a20c4414884f1d4207040dd897d1e263ca417683cd037a48f41648d93000a002c2c248319c5a000475081c1037625f47898f2905da4d4c7b188311ece261c57d48319d420bb47ba8e1f10623bba716c00f07ba28d477d4e1f9d423dd43d98eee961f2484587499d9c0e06ec0e0897d1c2a0f341df82fd1c320bb45208e1f051e09240678331092e2674703851d0a5a0e7c7164d93838206ec6c94f03851e26d277dc61d0c4a0f742d04ed980821f2c3d44ed38a3a3662416c82d247d3b1673e81ea9d670a147974e97838206f400980929cfb490c3d648139cfa204c78d4e83910623fc5fd4e7d8412084c77d4ba3814202945d14e27a54625126e6c4ff07d136fe92488cc9b33334c2724d6d92423a5a419c3cd078e20cc3214d498dce0f7432b9304906719244194d1d9b32212a665c1bb037a05ba61ec1bd037e14546b6499d933a0b1a609c20917ff28bc0e84bf9930e354a5d6d30d0b5d2e462c58ebe96c7110c69a4b2b8c56189428d81bd037e045c0108d6e930f248442845af8c3a16ba22ecccd130d013e315862f009e1172571c5250a5a3db252cd2b10f61295e32e941094ab0bb417b8f3a86331ccc18c4a4d97f6292e47f8944948f0bb479d4a45880e33344434a41838206ec256944a947f07040de9446911b07040dd888d199528ee24e8406946b18740dd81bd0c4a05bc0b6834b0b3d28be490881e81db03b46094a2981da28ea513c0ed1d890bce07682f288d703b42354a1d81da2caa39ac0ed0e6927560768d488d1303b434449d381da2fe24e8c0ed1d05105e0768416939f03b46e649cd81da2eb24e4c0ed16c521c60768870938703b492749bf81da2e424ddc0ed283926e6076946c90ff03b443f47ab81da1eaa3dbc0ed0f6d1b0607686c08eb703b43ad497181da389a38ac0ed0e291ffe07687fe899f03b4267496d81da4a924b5c0ed24c5256e0768ed2929303b492f494781da36fa3d6c0ed0f591ea607687a88f6303b43d847b581da1ed246ac0ed11a92516076927a919703b446548cf81da233a31ac0ed0c69233607688cc80cf03b4033493181da2872490c0ed2569246e0768bfe912f) (ReplayFast.packedGroup 6 0x55c5f385ae82af054c00040a38c3a18940a985a08143124405040978002054c07b8a3481071094376404f81b61ab2000c6250c5e0004027849480f703dca0c404f8002006c41c874c8003013c99a8001009e025c03b8e7704961e9c72380cb0c3a07040dd862f1d7e063c03d89e70faa386c04180c1175208fc5c88b7b1e962e8c07c94190961020e0008f271d7e013c04b80771cee01ec3d38e47087a226c12587d51c3601b430e86250aee168423c80f9093a50647a2407b81960004027809700ee39dc75f818f0f4e391c036861d038206ec31287ad0fb6020c03d893b015e02c4138849708c612744f58f450b423c7432d86e70d36190a041c0cb0f6a200c041409780021e9c72380970002013c065807711d639dc0c78ebe814307040de809280f314944984039923650e40334001838206f400080390fe600e402783cd037606f41e383d1077e01e44878a3f014101e60dd81bd00f100e602781bb037a00e407b8079921e28d201cc001009e01dc241806d0072032c02780771cc6333443d8483012e01e409184cf1d820f94210809c812f025c1614079837a06fc51b81c1037e29f403c89c68107063c0ab8695033d0006000806b0906020c36b84ff18b5020e000806b009e01dc2418039143a21440de81bf0042020c08b84ff0dad020e01080a3059203e4123943503ad00e63d487d3037a06fc12580830dae13fc08c82c90dda270c21081b10faa00e401d8e6703aa29920d8cc5b037e06f408c81c10042075408b806501f20a147114097838206ec0de809715e201e44f34097838206ec0de807f00fa275a000c0010196051402781c1037a01dc04b8d3d1c6650f448d89210b16214472583dd0dce390c9df8e570cb2504204bc04f00ee00040a283cd078e0f441df81b11c7650f449088511aa6390a000c04f038206f419880c100021ea493b8077173e201c7198e6f012e34f41258e970aa9201e0e081bd1b2a201c06080010f5a490c30e8625028a16843738efb079a0f1c1e883bf1c7638fc42f82710486092c4e4883290bf1b9c2088833a6ee3942403c0cb018200043d692430c3a18940a285a10dce3bec31583cd038206f469e8e3f049209c494689bf1cae39247ba853d0cb21e2c3a487248fe7365471c472d8d2e16244a447218b1e246a2bcc5251b311556733929b1c050f162938d98858707040dd81bd16ea2b9403d89e083df14b4498419f831e3c643d84053892e24c2027c1bb037a07bca03805303de0f340dd81bd078e0f441df804f000201b40b78a3f01f602861428e4c809f013c0e081bd1b2a0f341e3862507a20efc721877f033e24841e28e3a809f07bc029804f05be120c390404f838206ec0f7805309060b0c2aa80cb037a06fc39085791242214416282c9009e049409089e715e22e9c03c93bd16ea08fc10180050e59013e0e081bb12fa032c0de81bf146e293c4e38079024e29f4565823f277a3bac54781fd0406028402780291cf623a455e42c3858615e652c85788e431ec49588e1f0af33cfc34b847d037606f42bb858902de03ec79742c3819633bc7918697129206ec0de85770b1205bc07d8f1680a707bc0658f2700a63c3c1618555066233ba2aac61d037606f431280c1121205b2161c1bb037a0004036816f147e391a029c28900a507d634b81f480a707040dd897d1cee01c47ac869703de3c9c30e83cd0c4a0efc161866300623bac16f83010aaa28d42cf8f4b0182162419880532841155603880fb0a7a332c20f857706fb125c4b542c3838206ec4be8e7700e23d6434b81ef0c3a18bc2588f45093a0b0c7a580fb199615dc4b542c38c3a189426d85890b3e22320f7c61d078e18941df81d9869a169406041d79d663c9a0d8c01b038206f4403419f838206f431786251a7a125476f40d784160762065c0cb12c638da065c0d71cbe01dc0cf806d01960b2417e8e98833f187431280c10b4a03dc390417f9042235206bc0d700d205fc0828e9c82ff035c03480cb0592054c7528ccd124222bc42884e30aee030419882c51d31054e07c8c3c81af035c03480cb05920f341e384ff02a63a942828e9d1d320b746db84810f5224843e988511846020a0a9c4ff01960f340de83c7037e03e408b802105b904de034810589061b5a06cc24b1385035e065862b079a07040de83c707a20efc0df80d51c0e005406b81170016003c07b80f91d320b7402e8e8d1d4a16bc4ae81d503ae05fc74a8e9d123e0b0c06c8ecf13c5035e065810509fe035470380d700d2026c30e83cd03820f1c31783d1077e06fc0f7891f0a2a3a8425880d9093a20cc0a2813700f629640a941379d4a37e430e81bb036206f431281bf15e628e45a3851f0aaa04dc3f987b9018a21ac0cf857907120df45a48b4b165e1da42cf48339d4a335474641ef8196041427f8e9d09060fa443a887b256207bc746843d1d3107be06a8e0700d2054c24e94191d41054e23c85771995028e31581bd0c4a06fc05181188197054c06584811d3a07040de84831b2a38da065c0cb1cbe4e740a98e9d03de38dc03486d681974e740a988331d3a18ac0e081bb037a18940df81190a3603e44778005002a032c703849709060fa4439924913b62904750483382a607bc71b48078126217c3a64721837606f40b6440d8a3a133a17ec331162d054e01181530c9e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x141434448178a462d74205942b0dde205a4d3c2f1031e1fc65fd812f0fe2240a0f0c79305f6269a026c20103c207fc02681de86d70dac16e4291805a0a42699c5e90b49332e212888c994f0bc483449b18e6614b417889b098b7209407984d30d5d310641286ae987b1b9c1ee93c690bf1274038885f07fd30ee313932097e301c44904adb85e22b6a58fc06901aa2c7c3d64bb7800e00145d6c65f0a7a13f427c8ba9883e519c2f585bf265a07625d3c29f06ae0eda5d1c36702ca4972263c5eb098e07625c8c5710e892dee15683cb077a0faa5bac5f10c552db632380190fc24a64459831b0ac6171c2f887e503b10efe22186550c8e14f4372841d083200140058b63077e13f25b4c7ed109e36f22aac6490aaa4c1a5b2c3db250d2cfe2b68b3e9697334c270410187b2115c00c929902020f4a5a4c4831a852d1e248811e959319645644b3ba4e24aa422181f98be22c8a0fbc6970b1e2522026c1f703f20132311c6630c45078e13189bd048e09140f18ee7055a27aa59cc2ef26a52cbe2178c3b1be92cae4758e0b13692c8e01183fb2662131c3014b1787b24a12579c20503a12bc65788425273d2bc6790918088b7018c02e84d708b50db61b6811a95d310d418c4ae582de38440b94ae3803606046918d911c2205ba56bce6115e92b2e21a821503a2518c33a431985de0c62358c435042a1ac252cc51d27920f9a52ac49d27e9043e9f4859d0696043c0b94a47848e09141a38343148d294610581d0949f0b448db45fb800a17ea524d3cb17f5291e13e81d4948714543ee41bf837e13f2520c51527d128fe9f78116901f203c08b4a398d2e25c22fdc18101750e761ce85fa82c70da42e8818b002a058a51bc4d7009203ca3aac799069e1d5498e4a35805622cc222938087370e6c3ca44c38c8e2d8c94e9449000a0cb49339270817f196c05f43d78aca07621e0c38b07ad0ed61b481d48763130c1e04193a7e20ec41da81928d1f18ec31f868f0d160ab4518c32d03a928661a481d4942b178c25a87c89413115469a4a0180e225aa4fec5d91ba119f633e86428bf717ec0d5408d89a602324f7c575065e1d12093c9ef13fa29ac0938a6093fb04840918bf493df2db4521812516c909fe1c8827e8783157c18983c093db1b9429d84fc93d70d8c1c681d493cf120c9fa43cd8512092432e893907160f32026c3930099278e36d86c893c30f3c0ea834704b1277e6df939693b3507c4a249d78ca2191459149cb85de44124e3cfd105a23f024ced12905a2443a4c9c2f105da3f6a4beca09041208548e849639fbe10947f0495d9f8e28547e2493b923e24a67ef8fe1084a3f9248fce59121310bc21a91f491df445c88e8523223123a661485b31835239e2c49360911b36fc2034875919a492439a8467080d217e24089468947128c0ec485984123b1241cc4dd1e9a2312419c3130279204e1098e0c894b15b408c400181f2008c28a8000866f198c19b94670bd607621dfc5eb0b7e143425281d9077e4a4a405c0b50c85201e17687fba47e4b2409747f38c664d3c5dd4229844a08a40ea47e5898e1e9e22883fa8f4717c41fd84c70c551a3627c868d09f91d361ee8c408e4b0f0c19292968e4716244b5469b893a50aa1f1c42507c51a56038849d03e9000600084f88cff4a540f546698012190a318c2132705000600087fa809b0004026462f800235f2315c0011c11180e00086028c4b0004334461d800238722cbc0011d5d15560008a188a970004780448b8002122a2a2c001176d13d600088e689e300046ec44a580021292275c00109e1125600087e4829f00040a74259800209621d4c001075110de000854a85170004145440f800210da1fec001194d0fae0008dea87af00046f243d180020faa1e6c00115ad0f1e0008596877f000459c426b80024d720ecc0010c61075600083d6838300042df86370c6238742f5872f01421064191867f0e9106fe0008637083e17aca3384f9124a202a0ddc6970b123b6a0abd2cb09d64a32080c1010f450236046946e81fb09ac15d80fc82a70fa404bd2551195000604b80008217108499840cb893a4daa060c3571a3d028e32a92ce8143197c392409d8c6e103c1fd40778c9e2cea000c61d078e18941df81d9000201dc00f80a080ef00040a981d5014613fc04e8157019601dc7b38f5d1d82149c360407782ae032c57187ad0f6a492495184e1121601dc73f40a38196055c315861d013a152405181bb01820cc403b943d02162b8c3d684952492242a085c0cb013a055c7b38f291eba3b0473d810b1b5506ee37384f4813b00040118001078e0efc05180c1069a06ec221809c83770f1c1df80a301820d340df80010382247c0ab83cd06020f641e881bb0c9e26f411d866300623bac0a683fd083e08fc35f8765125112560ab80cb1ce63a1c7318f151cfd06ee1df8157079a0c040df80010382247c315861d07a208f424a8663037512560df80010382247c1e683d1047a0efc0ab83010c56187431181bb8aaa06ec0a98544837712540dd45af87b2272a051c0a30001125624a80ca8aab204c7148e0f041638520ddc0cb037606fc42c4495892a049c09292fc892b032c0dd81bf14d604845b642c387b2075e3258be683ab01dca1e41bd87b2192c97441b187b21c8a0abc1570c9600020abc00107b2) (ReplayFast.packedGroup 6 0x178c2d9886d0f920d44499878708c6119443388ce806f1b4c070830f006e0a7c01d403798f227cc63f8c4518ee31d42ad8037014a12cc2f185b3032500ee1ab81cb087200ec7e68fcb1f8e19bc46e92c502123e8a01dc1b7062200ec01b855b142627d45078a0d0a121e641c384b30bc621b221ccfc52362084c8ca430f852a209403a809b061e0a7c13d430f836e0c4463c8c7f188a31dc63a855b0f320e1c25985e30b6621ac3c488bd0f72228c09c84a108ca0c2e6df810884f70c441ab81cb04ae20f441d827b1b4636742338dd884f706dc3cc87bb070e330c65f8cc10ab616cc25985e30f9103861888a8d14f62b1c55f8abd05320e1c1ab81cb0f3203844e28295104a01d404d8257106a4c8c420886504f6204c77c40e189660a6418881b9014a01f40708ba685cf3fac1428ff881bf1e641c380de849b1b7c12642778f324c72126c6590e8e203411a82ab0eaa1d8c3ae863d0c6e1b4c35b869d0d3e1ad435c865b0cba0fdc0ee87410c3e185c2b387c5049a30646168a6917aa2f7c5e38c2909761e641c385df052e0c4c1ab8d1f06161c0c49a8bf30c221e1c191874b0b3e169407d830e849b1d1c40687c50ec61d74398824d17b62f445328c171786307c60d8313052e12d41ab8799070e1c0c18580df0b6e2fbc3dc8b03064609dc1ba8b6b072a0752126c4bb0b6620e41268c3117922f5c5f08c210f320e1c2f184a4849b16cc25d82e7049a100c5e28c2717a62f741ab829706261c0a126c3e1242a46b490b91d71e8e19c446f88210f7a0932173c5dd0bbe309a126c5b307c212ec35f88bd039e2ca40e88357049a10e41739352907316cc1f084bb14be299c52d8a7114ba29ac2f1829706ae1e641c3840310da0b4c8d647c5836e299c5348a6514d60f842018f428ec7155c2af8a688557196440685710d3a196c15542358cb21d7431b82bb0d3e197411a47558eaa1a7460447558cb21d1c531880d181a156c0db875d0b661adc34f86b50d721d523aec3290e851d1e2ba832f0e8d08d6196823b27b608d23aacbc1181630545e78bd914c6178c2598799070e129614b831309491c0e3cc83870bbe21b237ac357039637f235fc5b30aae22f444f855c84a3219499182508ba346548cd8425232d12961ab886c807700ec3e28a10807700ec01b8ac0861330b40f38d4e85af4ea488c413b85a2232c46186f4824b049416b86e302750b5e07282a505ae0f0c1ba84a50e910b5e15280e50efe17242e8811882771a6432141258e861a643ba873107860c241978329065a0c8c34e869f0c8607747b787410c3e15342b3856d0efe036c1fb874b0eba1b9c3b18a77024a04ec16b8cf117d233f46838d1919c6344468a835106f20a7c25d85ad07c2175426e8f4d10d90b5e38182d71a8235146ae8d4f0d7e355a381cc1f186e30b460a8c310d7f12ec1f0883885af0a7c0e582d71b0635c46c78d871af213741f091ae85af0afc77082d6827706dc5598aa514e22aec0e582bf1db904965418755024a04ec35f87031dfd1afe0db8a61155a2ac40e584dd1de104ee1ab85df0f3204ec14f830b0c1234bc6948d2b09760f8446246098f320dfc496923a82771e6409d8787126624d468f82970c12184630885ad0b6630aa308cc1d0b563062304c7990f92285425d8c170d7e2f4209dc37f07062faa092c5df0f3204ec3c389330c1204945f18bdb0b5a12ec3e44609836e18243088a97153a2a841f08e08824b0a7c2ef813b0f0e24d43cc8d1f06a22a6401e812482770dfc1c18cd6824b177c3cc8787125e24d43dc8d1f02760d440928cd68eab1e64474829f0eaa344c6818aa319da17642d684bb036e0dfc1a8886c91d31e645fa8c1b11d229ac6178383097606dc4fe475586ae0a7c0e58a211a5a3544557837f0bb206dc3aa4a218f320e0c5108d851aea2adc2ec85ad097606dc4364a21857e46848d2850509c228843794a838f322a0c69c8cf91586359c60781b7053e072c16b4a838f32177c5418cd919ca2f6454d838306a20a7c0db931c95072a0c5fe8bed181a381c6084a8386ae0a7c0e58ac5150634dc5b08ac0958b34ec5628b61836e0c2a541c5df09ba470477887031a4e0dfc3aa4a7794ee319c62c8ca11936322c6398c7f192e0afc26e83e123ed29de53b8c5d18f2313c63d8c691c0e31f253bc79914ee2a0c6498bc9190a326462b81b7007a16cc25d85d916c220ca53bc7990bbe317c25d8c6109761e641f085b31c1229dc63181b7118938262ef879907061c0c7aa878898bf320c6438c5f18d63144703c4dd0e060afc9044c6198c22a0464a83830e0606dc2d687888f0b0e243c24e038aca159c3194df98c32189c2a14deb80da25224f1d25b08f10a6e1ee838125ce0a6c1cf42af8ca2278a0dfc639037d0a6e322863905360abc73c4de58c8e0002602c1811809376623287fe9ba313f427d8dbd8a7236de28881d89ac71dd4951884f0dc61e2c413876d0aee0cc46b184e28aff15fc2ef84e49b57124c31c8d95884a29647b04b758c8e107420d87e50c8e2dd22c6c41d0b1a106a59dc0310c57191c59d44d189a218aa6c9c6e7000135f623288cc880b109ca2a840508fe14742bb83e709fe13da6b7c5f51c21351e998863919510ad60da81b305691c8e34b8722894712a425141f98056517c0fc841a9a871a5c24e87229a7b)) (q (ReplayFast.packedGroup 6 0x2dbc84c436f8a4a229c9219249081200f40f582710ca203dc1ce86d0867702d4005800708120bb42108c71011a0fea0ffc00b12720a244a081ff15d60f04124431781522582187c28f01a10c2692187eb025a00f40f64237847a08dc18f8eea85f3063c40342d78be217cc36840ef9c4e139202fc0ef00bd0aee26586d081e314dc0ec40ef83b215a407880ef057210da158c50507550aae81382ed20c509ee477827b23ca14948f5427b8a4e14b48f04257a2820bbc8924251a1e60bbc87f424d9242503a11dc3c7264908d621c8feb04163f4a10bc65f0a7a10620f0d2f90c69077e6e8819d8b3207620c9c5930a2613da0b1c2fb05f207520b0c80f09f1057e43c88ad1365055637284fc824b19341ad412387ba44640918689223e049487983d9222a022c80e813d80da0412092c12307ba335488c412387ba0f6416b41198c5e092456c8a18821f01b43ff40f5885e2232046c28f048a023406640e5805e4eea070c02701ce2d5a06fc06d0906251a061c5a300210306018866303fd02960c080908137195422186470d161cec2b684c28113110c5ba408587ba11da032c3dd021e0d2c4da801102ea030c032407f8fa6495404283e902ee516a032c3991c4900ee30b9260806f06641814009807600dc0078009076600dc1ec83dd00c901f62cd877280cb0194007803b00120a9408d40658b92146a01dc037001218ec1b7832901ca0cec3ae82a50e92159c2b8869d0d3e00ec0ef82dc8077153430b861f0df61d2c1ee864107b618fc15d81d50f160e7c1bb8393071607841ca86d10ee608ec61d85a10112026c0a2803b00ca26ac2f0897880cb18042fe84850bbe25d201dc00d001e0024032807f00fa268c0b089a50076254a03fc00d001e00244c7815f132a00ec4a6407d8b660f6425d83e100fa26ac4bc895902463a7c2ac407d8f321e22032c999129e25bc4cf803b82461e14375819c806f049431b86590eba203411a82ab049a0ac435b869d0d3e1ad435c865b0cba0fdc0ee803700fa06dc18b855f007a01fc03280a518a2316462a803b18a502963ae880d014a00f418b855f036e20343ae8747023204f43fa87f90f721ff444e8b290182322c6488c97096e100c96a8c9a8183037c1a780c101c231ac63684bb0b660c3a070c79901c2320425d85b30aba21ac03a85d91746323a070c375096a0c3c2d985ab02aa321a060c3751906323463784bb061e16b40aa8c9480cb01fc3ae880d014a00f42af8317036e03040e583570ba2257403280e127f2037a070c80d06120c8c3a140c1807a157c18b880d0eba1d1c0608d011a22342425d83870bc61e640db8119027a0dd436c87b9076e21ac1a885ad19d6055468740c1807a157c18b81b7101a1d743a380c10fea1fe43dc87fd113a2ca408c837501c2037c1a880f519fe339c25a830f0b5634140aac165249503d63cc84bb0b661574187886b00ea33a42ec8ba31a1503866838d0d096e100c96a8d14818300f42af815480ff1d7440680a5007a157c18b81b700fe030465a8cb3195e32c401dc799097600ea060c03d0abe0c5c0db880d039625740328cc719a2332425d85e3027a1e641ab81cb0fea1b643dc9323174e21ac12b837f0b5a16ec03a8cbb199e2e8c58940658e8e01941ab81cb03261fd499180e104ad01fe2af81b700fd029601e855f036e0a7c14c807f9896311c6248c43189a064c25d85b30ffa0c3a03ec74700fa0a7c14c8a7280fb20343ae874700fa2a4c5438a95151e29cc548855706221e6425d83e10b66178c37a82170d7e0e0c1bf807f15122a2c5168323160d01f6406875d0e8e029407a8e1300fa072c53e80c1150101f6550807d153903d621c895d086a109c8dc407d89760f8421c82170182072c5528a9f0f32178c35f807500fa03d44e040c18b6612ec2ab8a75150a29fc1888799070e178c16a886c814b20343ae874700ca029453a8a7d15022a1453f83110976155c1f085b30f320e1c2f182170d7e21b403a8359069e03c45158a79004e058a052c80d0eba1d1c0528aa1154a2a7454f83e10f3212ec2f180c10d7e085e7728f0d04163d3a060c0e100c902963a3831106ae072c2e881e7042e029456980c11559085e0f381cb06ae0c443a38acd155203063cc838701120942052c5570e8e12ec1f085b31dca46b477480a515662b44191840318662b52052c3870e0621b42e985e3159e159c2a44037846a18dc32c875d05621a7c0ee82ab101a1a741fb865d0cb61ae435a86b7049a1d1c3ba8731006e00d4052831104f603045468a7b15822b1c55f8abd06ae072c2d985e30966085c76b80890941085e1c387990e8e037c436882f0a9a085c9f984a183ce2a9a13dc29f05323112060c1b70e8e1d744068035014a0c440608d9b18ea367465f819306ae1ee406f40c1836e1d1c3ae880d006a0294188827b03261ee40608cc11b4631dc1ab80de8183064c3fe85b30ab606dc25980c1061e3312060c1930ff21f0c2ad81b7062203041878c7f0396085c0f3874306463502187c7990bc6184a13dc06518f209ec070c07501e2009c92240c1836e1ff407081931b4e31e41c380c08327156c41940e18c1a20ca052ccf7153633f467a8cf30ab606dc18b8799096600ee2f185b3292500de01b8cf7153632b467e8c4f19ea33cc2ad81b7062e0a641c387990966) (q (ReplayFast.packedGroup 6 0x147479e90430a7a406c824892108da249a37ac63b0c6e18e4a0886f5207a10d403389010e8e1d2482186350eaa147427c84ff02f221bc384887a8eab10d479e845d10fa49542368ee28e93019c01881bf0d6a406c28e8dcb20911d1e21a863b0c6e18e4a0890450c5214143a1c87724aa4a8c27187a908ea232a384c47319991bd621a82130632412437a882b03da0bb480d46f5886a019c31c92c510f205e431484ff208a36ac27c853d20851bae31b881487a7005c1e946dd80ce004235ac0670d691b6603394188d7f301c7a9841e8d6f192c835469b893a2e1a1bcc0230a2a217a1a8c525025d0c36186869b05a2212493b81d304962144490807106a20912186c69b05a20b14198830d103e2484124807106a30a3c809430d8d363dcc16882c506f2394c72781d303a20a7c1a8830d184a219235ac53d037d1a7614d878b26ce14d448686dd078d1a6e31d86390c6e1914a0890468847191483c41b58c8a41820d9c50708460f9a0acc1b3036a0562345c071093a109c52244dd89ba11e2333c07100ce18e426793cb0dad193e3d487ad24ee490c41b4633903e20ac41b4625945e4a6a29bc0670a6d0ed600d8ddc871b0e341da461d87b64d2a30dc32513d503ce02a832b01e6189c97846138aca150a2ecc3bd0bb108a63228b5e815708a49fb40a98c9a19148dc40a7814e1fec0978cfb0fda02ac3da40a7814e221c20580ad01522c3a053c7bd28d2029c91f46118e66292c383460d8cc607e2300c497083117f61778b308be70bbc30d45e58dde1c222f1c4410a6610722eec2ed05e246722ecc2b916ad172603990988b871a5c3ff45bb8ad20f22033c64b00cd16ce1018aeb14160ef418045678e66149c1788d5b2599152e16882ef0aa5124e333833d143d02d616f8e8e80cf03e42a580670926159c0ff80b523ae002c32691950b9216ec2d980f7222a45740c7858b15b647742ec8de9100221346a945678c9a124c05a8567235a2c9489645678c9a17242b380f70b7616cc24985dd0b85178659290f68bbb082c2dd85b3092617846ff91328b8746cc8838f0b229d159e07b85bb0b66193424980710ace20c488345678b7616cc03885dd001619342e4849305da17848a78567031e1a5c58d85c3236917860388ab48bbb19342e4849301ee162c87b8b25229d17660a28331067a15348ef45c9892617242dd85b3092601c40ff883123b1174e42788e28b9319348d745c3866215322ddc5c30b76019a2e1c493016a22a432691ac8b77124c05a88a9225a152c24980b514662c948eb45b38a96019c24981ff217619348568597964a422a033c493163a124c2cb90c701ee45a4890806704e20924198858b1235019e249912101ee45a42cb90c70b66125c03344a189420aa440f45b389262d0424980b523ea002c31b841f0a3a244445784930b2e431c0388ccc8b5720846bf4597892602d42b8c8a923e9159e31b89d48a9b18e42a6455d85de2c122a5c6450a95156e07389688ab31204753454b892647e42498baf092603e490d8007001e02d490a83b721ae002c2a583310c72051419e858b244644c40c78adb24421536447878b0b86160a2a5c493176a124c5d7858b092602d490a9131001e001c0ff83b723b6435c6f48805166647e20a7c163029d0b662c480ee821b0094327810d05b24bcc998416182c2047229bc63b054d13ae16884a089af1ccca058bfa898f15ac30e44c3849216d414543378b7e4cb419b44b780464cfa24ac02301ee060424a816f0c3217e45c9841901464c0a259c06d0906274a252c42507c64f2c20444a1842a074224ac0f715c51216282869a889b18fc3f941c18c7207020cfc06f033d0946600825080cb167403241f780e607da215c06d16910f361968748878324244b143b7805e4a221d9c01b0c490eae34b8f2a873b15ec24a41f9888a07e215ac07305690e664a183cc866f00c419b419381ee064a1cac0f718090e263288e02814b006c05241e38c9a078a1c3c01725590e0e007880a856f191c3f240fd804a03f213ec27d056d0dfe3288632844f195c11340c7802e031a0ffc65d03fd039625680e486eb1b945db436f8b82131a19dc6571e0d0c5e015844c861f0e8c6f74309888e13aa0dbc3cf0a95068639585f30e4d016626b8059171d04ae00580070113195404440c5914e492457088af0e32229c3f58525018a04ac09680f7115e33349248f3d006a0a140db8071034106de0c688af199a229c9248375036d04ce6fc8596818b0dbc07b88af199a229c92485251e7a1fac0628133025e0c2438c81b7836e2fdc18b90a52146194c0ff41b7801601c40db4309a4920c24204413386de03dc4578ccd114e49242928035050a002c16f813300e224e40d081b7861e42620d0c2ed067645a2099c719115d031609981b7114e492429292430812102c215803d279a22bc6668525114e23ec3f58375025e1c2438580a90bca1e741c487190342031443484730a060bca1bac8af05be0dd21b7c8af114e14943f5818d025e0b7c1b782f706eb0bc438c800b127236ba1b7c525114e1fac0c6812f01ee492479e836f05be22bc1ba871906ef45bc176916286eb002c49c436f8a4a229c3f5818d025e0b7c07b800b06de0dd432b933307322aac0d3437581ee22bc66683750e3245921bac0f7073a194c07b807300e2) (ReplayFast.packedGroup 6 0x8ee003806707f5077e2888dbd0476077c34684188883143422087c507ee0fe40028924900b12a459147fb804614546a347f98f9a145407c85c10bd64d1a3fac5c10b8e13da3f9c4d311d91f3628a87cc8fcb115459147dd800a49c23e7c0670c851f3607c84f68ac7158c6db47c98c6e18f400044f380ce13ca247c511091d1f1e01881b081e314fc07847c5800e019c99847c3a24643240c7916a8f77006c6c847b98caa1d322c8c6e70b224d0a229c48708a6006433b47898f121e7601281e28f33256c7b589de8f13044c3c49059207a413480e85671b26414a3c4d04d0c0e214c81e92cd20391e1e1318da88f0b192c6c9475d8dca00020bcc66309f205e427e47498caa519c3a4841c8baf1984a4b853d02f213e221cc5251319061e0c385d6846b08d421c875d042a476a3c1d2a727211c7638e8f408b0f04742c381168ec713fc5b447558c920d6a2f4c8851bce1d52230c6170bd2118420c43e5812e0f923aec20908711d5610986728b0f0c9c2c34753841207423a4c44b03b11136226862f0e7a08c40a4444da9321e443c9934f089a075419689d68e870acc51846878d0e3dac96346f98a46242a35ac6390c6e028473c872e8b4f477c2c491d88a0f019c31c89a089f701cc0389004866f17dc3ca42f580561ad2150c5050b4e374a0bcc031066d050e17b852d1d063d82089c143013e18ec31b8639282240fa04fc1130df2027c0a187530c96416c150817905ea417c325905b0e8605e225fc34502c50bd643d86b5006216ac82642a180ce18e427f85050fba417a089c64b0df2027c0a180670c723914720905b20c61ccc3aa905f203e1d247bf8435042a1c2456589230d6e19d447c82d505a613fc284850705ea237446f84fb09f21f3c43c8821022614740208ee31bea419438284bf05421e0c4364755a0b6141449187538db23dfa3a4c6d9013d1d1e16f84d68e13230493b8435042a1d449c146b78e661c2433a46078d2e2352211cbf110550f0628285271695027e04f83c108462be430385050c8a409429289af0e2a256a303c6450d6d0f0630383c1013e050c82f84250826407a38fc8ad1749188e0338639258a21e452c84088783050c82e43af842a0eba04fc6070c46027c0dac0290731044e2ce8719205d027e38f83df028606d482e8f7f078208540bc886f10e61f3446480410ce61eac04f81128e3f13fc38f863900ce13e428e8143036a417451c90648e3f18e403384f90a3a050c9f4902f036a4174212875a8e13019c31c88dd11b621e447f8a4907cd188e31186f9828606d2311c62302864132311c1430416181c82e86230deb21cc77b8d7d0385188e92181eb04e223249248637084a101c33984971bc1181e325814320b514de0ea862f15b10e4e1768425105a3d8413888830f8e0922186cdd317062fea0a1c64b0286191418686f505a20e4c285820b209e081431b8215172a3e021c9c6f502860b44322830d0c960e4c827820b03a2206c40e9243109e354ca1c81ea87270b7c0a186f50c8a0c343258537072628cc806453785a218dc27581d11f02081448e439397e2207a155c425040312740388a4482871bd4322830d0c76019c16886070a6e081410a820b05563dcc425884911f6235c27f85050c461d8c033863909f214745fd80670c6e080431d8143054e3e0a0a1c0670c6e00c406086b507263e1c180939b0285188e31c8f7d20a2414c0158ca90d6a14745fd90568557191418686f50a6e082c10a82050c0e0b4431c863705be080431188d709fe14141558ca920a5188e3038645061a1bd429b820b0c6e081410a82df040241447be802b0c722124452862305e2415c35a90530d8f057c47a86048c47181c322830d0dea14dc1058637040a085480e82018402188c0148f828a6f14dc27f86f88a6f191418686f50c0e1c24168850b03a220744278d5311a6206c47d92770c72019c38f84db09f20aac033863909f210d421086c70a6e3e0a363c51d05be3bac29e8d1b0d8e1d1c36c8f868e8f0cc431c82f10e0a4eac46587530eea1db4814471f8c8a0c3437a86070e1210d43a386f98dea0b440e8881d11a6207c43c83e90dee1be438f846d12411d1e28290710db23e12384c2d103a2207c43c83e505a2074493b881f119611b415442ab85560bb4178905120a614f482b42aba046407481082ef0a7a0aaa303c6f505a2191418684250e1218a41f384ff0e8e1d5416f874905a2019c31c820b20a613e428e8f6110fa181c441475585a2019c31c8f730a16212c10592490eaa414a3a3c6f50c8a0c34212870907ce13fc31482d100ce18ec31c87470a1608543ae851d09f21d8e1538f848ebb34747b947478dea191418684250e120f9c27f8ef70c520b4416f87470e93074440d9249119219d439887330e92019c31c86370e5613e483d475589f21d2628e8f608e8f109403386390c6e081410a820100523e1427c851d12e211b422e4709979a1bd6322830d0c7618dc31c9411166e1bd47bd8709084a14dc81e87470e9221cc43c92490c6a11cc2034749884a019c31c862907ce411427f8dab09f20054441851d20360bb45b4474780ce18e4666845d10f618a41f393cb20891c2631d86370c725044322830d166e1bd47bd86d920851bd631d86370c72504403384350dea4b1443c8ee302f218a427f904509f2)))) (q (q (ReplayFast.packedGroup 6 0xb441778b01040a275c2108ca7220122f646688fb24860c3444242c1858209040e940c981921a5c497917310920b4493b855d03a23efc3ebc2051179032631a8bf111aa214c18680c921361ecc84140c991aa214c41087d7119a490c0178837247e09c44999415129609241228331069a092c9df838f205e0324241806d27b924ce7d087e109e65062497d1730f664402496d1590d2e233447d86070f7a453448ec2ef1109242628e8a4c81af23248b780d722d523e62418ef6910b48fc0f68271040a52640a487810e621c1a186c2ef05ee43d201bc2df0c520c34210851d006d1c7e2418a548c63120c6f593d311a10ac6241806d010506463a69160826f0c0c09b81912306455c8b2917b056246343188717231118c68b886e707ba109432185cd8c460b4440f8a5085631c5c158446b88d61c5436b8475127d0ac63a69188832304dc158915d22be06448af915d22c60a86212915b136243ca0c8d14b0e9a45848ad852305a206441508421090b1cc41bf42b18b9a12142dc82b1110a45e2158c91d0a4618c415882ef180630e487e42b1856245ba318c52311aa25c442989088b73453c8aa87bf22a112162e68631090a45d4291916905de19ec168881710a21c7c2a944858c8a16e4291848505de14146f644858a4606442428421213651ac1bf89d7051e0d2419683ea8b7345ac28285b8907b4f0c2714631a29e4544291914d05de362c40b8dd30842229c47d883c8b9b173447c85cd0c6224b48bf918722da082c21282d110d924b60bd891d125a082c212862311ba4ee2496d16f12470bbc16887291ada01b481b491da3023d6c8b54777a3021ce48b54631a2aa45440a1c14321e117362e6874d22ed17362e6874d0c8a45fc8b682ef0c620034168855d16023ee410288410842329c87d46318e9a4c1417782d11602081432286db13ae05243b2842117222e84a358329206a4284241849d19b650a466e824b04a517363a69152826f04dc2e687770c62244e8b1914b22b6159c87946318c6223e68bc914f110b082c6ff91688c632214489820b1bfe0a14282863111f1244e8b7850505a237c487e49098cf645ba442d155110a43c22e6c1370b9a1dde8ab9165231a45c459290fe8b9b04dc2e69179229e45742f0c5e122d1173609b85cc8d6f082c45845cd87b6173435b916322c21ccc373864321e6456c1688251259a2b2c4258fb111f600ac5fd851d037d1ade2e686b705de1dda35bd16f22da082c0bd806721ea0bdc35b843511f350647d945cd87b6452c8a991550dce190c87882f70e66453457487291f5e40ac015806d037e1eb428e8dd6826f23e42e6917b0a0a0f6c982876528d62e848528137207117362e6914f22ba45a417782d10cf615744258fb511f61f84227851d27be0dfa2e6c8f907b64c142e68908921b08144eb45cd87b64c142e687650a0a51ac5d09099026e40b22e6c3db260a1914282890d0b730bbc168867b0b7221243ba85cc921b14143b2946b1742426c09b902e91d3081447447658db619143b249098a0a1b6c32289090ecb1d9c3b292a129312426a358ba1212e04dc815490784d23ad45d048f991f21ee48c448f98f7245848a9916d05a215747dc802b0fc20e2622783890b1923be10488b08183192c060460d85121c72060c2890cba00c430686bf018208de13e82368e3b526438e8bba90ff10bc43f48ed8bee12c2474c42113ad238e36d82892866228c15b84b08f33148c3cc48db803e124475e48c58a0a0bca45ec44f13ad11a624b846886e3275c1b881488f071e1c4de82630f0522ce398828291471e44a4c489f85a22c2244ec421272d2236291842f13023cf2151d2d705450ebe29183ae8bcb149c17b93cd160220ac41488ad11fe17949ea48858a4e0bdc18646298c524ca49dc485f8e62217a3e0c2d105e214b49668ca70a16212c01e87c090e70f749bb486f884e0f9a153c0f9054d21b69dc946303a116962e285a490d31b94a2648678a2a4a62432c0211379217e924924308124b440f644f387ba13ca426c443096d210692289ef0d21175e37285d6907b125c271c37f055e1cc4489441389c61a5c8ac8413229e2d6c1ec8be689c7251446692a3249220f479e8faf002a50246e984e122b2453c27f84e308422d6c998483d8a4a43c241dc5231499138e1f1914f07b2277c0eb91568827109420990f0894b456434b84a522a649b44e844a58d2e332c31a8879119a49240338639094a119c2e143e38c6a21e44a292a30a0a138c1f184631995112601581d9094611249dd483980ce14f4a4b88390cca019c31c84f9105e241c9f648398c8a455241ac4970bd120ce00c93310842102444188ff07b220cc5f3915690674a648aa8bfb05ee43c2417c6590f160e042b688fc905b37cc6cc4789a0aa1e2482b482585de436240dc6970b1237aa409c2f7014d203e94a81ec901b127485245758aea0db2405c5890b1e45b2403c4ff19a901fe164807e8e3b17dc38e41578a4e002c92487eb2486102c24b8156899b120427f847d25da3c92040c0d50101110693b83f98f7a20da1b9cfd71ff2082c7e441df803e0262071c4c904d5027635786ab06e6038a030c441003222cc51a84450056018404e863900ce13340ef83f88c33008c28a80f907fe18e427c41bf80ce06fa230c61908c1144640d88c927c9) (q (ReplayFast.packedGroup 6 0x125c34c8ac904e20e4c8c090fd06ee2bfa1c9c39308211a6634c84cb078e1daa34ec0670dc61a722e6c4250b990fb60bf8776872720ac41192c510f249dc6d58776866b010c0bd86e30a7a019c14d4137a29e04dc8aa429f907205ea09bc3dd0dc6190c033883922a2453414d851d072643c2064c0430e9a454c37193051cea45b4168878b055e52641388281051e0fb42268fb88087010c8b280c922c204dc48940c9808645948a580c90c52459c3038853053e456a09bc04322ca032409b8fb116da115c94c915f09fe0cd48b085232296456c16884e1114a230c24286f6866b010c064813710ce3ec209bc04322ca032409b91610f2e459c34b8499066a457a24cc4430d2e251434492a309fe12640028b628f2f4594323879722be148c92988db0eca40b4a35806d213212744984797a2b6110c8a582d101ca42640388eb0826f010c8a5916522b604dc8af87c121e50b8e0f089490a3a15dc3e64137909a0322021c0c9026e010c8c891570d2e45c43cb82e323191e5e8b887970fbd20f627f896c8fbf0f643ef4797a3221a5c168879710ce3ef23cbc2090f2d1fe62929408808704dc064804309b61f4637485ae8f4745cc8c2918f05de148c7b2820b101e229c5d288cc8e9f1a5c16c4701888a00ac24c466f8e5a49a43444611890235322f2c87d0882221a1fcc0231a6a0dfc4eb851726790c36303819b90420fe2021c19b026e0324021830c8a972c9488040438086462c8b6848f8d2e152a021c043091e1a5c30388cd0f7a23ec25b8457123a3eca247c8671f7d010e10480f9004612dc28a8421091e181c3e88821008631940e8448f841237fc8b9419b826e03248ac86970bca066c8aa914d05de123c7d7861122a22424a2f46118a463d944539408891f0bbc10988b08337456436d809b22a22e1c34d848e813751240cd809b2679179609b91590d2e03241ec91530bca45548a682ef0e66293446686110a3a23243c086190ff61fe42108dc10cdd179609b80c90c8e454c8ac869707b24c1406d902b00da145401184b7275a2d8c210848122a24ebc18a848f892e1c0206dc491091e09a45d080db0d6504de0648137107a17948c6820b0c9616bc4a891710dbb0b445ff45e5819204dc41e86dd0b5e179444287a3041637fc8b585230e9e43d23d1d16f206e0bbc168806d1ad91796064864b026e20f436e81f90f46082c2f248858c9622123d1cfbb107645ba36ec83d026e03244a985ae883700641ec802b28be111420d86dd0f45254e37391871eb645b241ec137019220f432383d9260a45c4168895104a235b24a8c06d207222162488906907b032409b883d07b24c14442894fa532115c28b890d93ae4cec1bf4885921a3ecc33d82ef1096490c442490d841237fc104890d22d6148c3b2946b21361be424e887d0cfe49dc1388b4d253524365b68443129e3ecc4868dfe929f08242f2c5e51bfe43d241ec319107a3ee422b821d206a45b403682d1117e43ea41ed16d10770b442ae43198c8e364a09bc0c922ae04dc8aa862922a60c648a88523229a0bbc7b2881710761f9e4538ba486334554325914d05de008c0fc8faf04264d4c18c88230842230493f88e127ca121c30186d31c6918a637385ae826f455c09b9153229a0bbc3149151229a205c3bcc497093a1c063f390968c534534221821d205601b43d6835fa48624349e741378c8e05ea064c0c9026e45ec8be914f043345a43038853259a43da064c137019208641af918323221a5c23890fe86bf46442c48697050a18d444c8e9b2072006c5f88d912149086609b80c909b60a1410c916724ca1a5c37f915f0c6a226474d902d0036364484c8071078a43ca10cc219026e03241af86290e02181c37f87bd2302082c3abd3cd21f11c068c791850416109452991728c5318a434b894525461bfca04852721f11bfe34b83348c534614314917318064402314c523119a277c92488fb084220f21afc219026e032437f835f0d2e162431a88991d36251495186070f7a232c1ed82850eae1c040158499084218a412a90368c53082c314475784124f3c384916e8933126420e47019f76082c9e68fa086bf463c105828522e60bbc458835f05de2ce4394882b028e327a37fc4db07b61f7a24cc51d2811094e36d864504124a6c0f5824b04e208a41298bba86bf50647df4219826e032426d914b24da086219ac52305b108668ac86970c6a226474d902b12a24532064c137019208648ab42eb884a21d443842e3919a490c55c90fe843346448b2869711aa45c442987b321fd032609b80c922ce181c429914b0432456a14fd2cd21e508661288f7283670f74a278631205904ee1688697119649dc0e981d1053e251448b82e305d606cc10c835f066a04ec37f875683670bac17182d10d2e232c93b81d303a20a7c31a887903664b14702886f13b614a4380850909321de409d494d849612ae4eb84ab045124d63de88cd110b23ec442476f884a1dba499d151084a042487840c9826e0324499830d861a1a5c8c7917304160bbc8808c9d0e5201b464f430d919a490c18688d510a61adc87e8afb22dd24ce8ac8697229a0bbc394810f2055032609b80c923161a5c30387bd119a23ec87d892f85ee2212496c6351132428424e80cb01be120445ed03504d208a2064c92d019222f434b918522e6) (ReplayFast.packedGroup 6 0x426c0388be5104634c2358d16f05a22e148518071019243f2351d14f22aa456434b8635258a24cc34b88cd11f6232401886239d7224e4102874682f306cc021817922ae45ec8c691710dce0f7432182d10c46460c212820114664292311c06700621bac38089208ba701c465141798dce0f740d980430c8628cc0bc9169229e45e484e82d100e212847da80291d7208142e9417987ba1b9c3218a3302f21764358802915e21de4311881f0de61a8c4d884eb1f411bce87e916f0f823eea358ca330a6a181421286a305a22c9c43646a39466426c24e8be527ea120c08946059aee45aa05ac0b512711766519915522a20aac84b45b385a21b1a0bcc28902f114d68b790a305a22fc437543c785a203220bcc6e707ba190c03381790a7200c44928eeb0b6623c45758449078e0c043be8534889b176450541b3808618140d9844d22ee462c34b917f0c6a226437983a30d451136302844d0d6245ec10cc21922f91ac60d98605089a010c35891910d2e45c416880430c6a235441081d1040a08e45f890a48d630f7498286b10d2e0644014802d0ef218d496287710db60a7424b94328ef345ac87c909f05a20bc4363c0711ad91ac68b986b117ca327c03686c68d63251442786b08ee33e84841849d13b5161658385848e0300c41ed806d04aa40e233ec03107b60a2475c867d0d9506ce021803107b618140d946c7930e1ac696691008cff375c46646058c0a1d3433f91768d47032c850467fa2fe010c59e90a1093a1bcc144833b13523ee2306cbf10c691816021854b80620f6c98286db25be0a243b2835d15d6090c13381d48a6b4bdc3b8444d8086453c8a9874d22b21a5c22691510c6a4b1414487790676276c7d7444d808600c43a683dd03674c140c8c60d127103261788d6c808703240c891670d2e06cc021844d00e201b484c902d0a6a457c23890f28a6b007c1ec83b6889b459c1f6c5890d2e1cb42408023107a182a021c1b30192010c8b083358c961d720d9c0c90322459c34b914b0086457419a83ed0cca45748b3869722c21b94226915f084a23349248b99147606cc84c444da2c22e642304335819245740c891670d2e0cd41f6c58913a1000e2828002866b03248b180430d1a45820c8c0430dc616bc19a80c92296064402186e322ba0fb48af897310f621dc42992a311a618148ad43eda2ba14148a586e322b60b443f188d71f622124452802b0d8d0eae5038634866b032402186e322c216bc064914b0322010c8ae817b0dc6456c168833522be1094033820121321e2c14d869d051e14d434c8ac88367109446688cb0d4606cc46492770ea23ec219ac06705ea14f47d886b109f10646064916300860cd438b819086ef1134986433587da4572064c7970756010c45e80c906ee104c2a5873106ed032645e83ab01920ddc19a867f0a971a5c2a591728cff2514427864b03f21a1433f433581920eac3cb88bd06ee45348ac8697119a251492192a30e023ebc19a935286ef45548c7916f05a21a5c2a9837721f922f606485a50085221692192490f1607b40f582df04e20e7c5a986d08827104c8a8481989224eb236ac3310da91e5e1d580c900861e5c8a9918722da082c2d2918b0d2e22c417690fa8b4b1b8c2d7453b81f21b9401185150f4a13e40b0853b0b4905fe0bf84ea8f2f032402185e18dca16ba286c53d0dca525c27c850d27da17b447e44cd9e7a3eba24cd299099a047a1d5c5e10192010c1f683ab09321e5c34b8945109e206434484ff098a1ecc1988ba10b121a5c6a684811bd640623cbc49910320b4444280710f2e429a442cc131f7e115c4eb820517fd20668b9916b0d2e11c487a449996da221440c82ed0932365c7df4819893245ca1d5c5e1008603241f69159093245448ac84db24da1de440c8023075520660388797212d0eae34b83ab08fe13fc449881911c1221624c910090d300bc04445e18192010c1f6888510d2462c2f0916c8b9b429c2e68fbe910b191c3ae915287db191c1ec930c819303241f6914f22fa1a5c8b482d10fbe154a1f6c71707d9219e1988ba12065208e241902e811f0b44282808e903b01c46a14797a8d60a3c4a594990f260d321f6c0c900860fb48a7917d0d2e1e5c8bc820b22d222c43efc2ed21ed1e5e34691768cff3e843d98fb28b9b513c81d43ed8192010c33f83ed22a6462c34b918722da232c168927714a10fb6064804307ba1b94321806708c212942e6869707d917368b991850b9a463a1f6c3ed119a25144659249109e49546d58b810f6645ba252d151094a455233fc67f0d1a462c8bf869715da24b2379c481090622f2346c3dd1e0919fe3228b650dca45b48a9918b0bc31a5c4a2884f0f6643ea230c53d0dca525c34684f917524fb401584608193010c06486f30cfe1ddc2f091788ba70b445ff81d100da20742e990308eef1b8c32293051c561136334844c8e63233466f88ca8de71c5c064468f80e201b402584fa889b39d400686e30c8a2d943c586db055e5264147828d050230ec347844d26a919fe38b914e8727120c6b2433585da43c209bc7310de50326064813722a6461c8b68b2521f504de0648043026e0cd40bd839322f2082c8ba80670dc61e2c14d869d0a3a14d424b867f0d321bde1388ac88727010c0648137066a1b8c0bd80670f160a6c28e85350d3a))) (q (ReplayFast.packedGroup 6 0x35e200820b0c7e45b432c917101ae148c8b4888d1f660064926844c8bcf10e40018291020e133410585350742176632c8dff230514d632d916a899b18dc8a9914d0cb2197432d9157229645442dc85231eca0bbc42588a724fa3a8c19884ff0a2220cc44184cc88730a440019155087245bc32c89232319144631e92a311e5104e28e85e68743196c00142a184124f32083c0030c7a18dc20981430542197408342a18cb219741c582a122c90946239846d27e9050e00186590826000c148814304a2082c31e8637074237fc000917a84a3000c14884130286196c0f280d704a2082c35b81ed1eb620ac3b7918281af45c48b580d70de9104e0018291082610e632e91628827196432d814309b618fc8c68b7122de0b442ae8fbb2302005487e924d0a5a133c851414382861f248a741438cb2455432d9151028619748a541438286455a1d0c63d0c6e00048b4438b8cba196c8af42918ca2000a083c00122b9010e6df89da8007010c1d0800305220e2c0838413087212fe03884528873429c84f8697097d104e84d917321ea45ac8b68697101610e21c5c291000614441c5915308264552001c0030bc20e2a288c38b0742000c0218b3b0321114e5cf8bf883230e8c25e88e3000a06421c5c3a100061f4400180430a6a041c2888029051224e4575830107160e5c12183610d96114c25886a105ae1862288c04307421444144823d929609241a683bb077a0e2c11e81fc8b4b2c9c26b454b851224e45759311060114d6288804300060e84060c031018224e2288c04307420eba25fd08308e242821d7c2891776526479b8d1687430e842d2800287430a441d0800300860ebc288854b020e0e6401484bf0a6a0b4403884a11f7a3e842b38fb88a970ebc0808b3d05a214d403889c30496250229ad0a52106427c3e08f8c860f4b1444c83068a2318a400144bfa31a1bcc8c043af8c5245ac8b8916d0a4612fc8b78733075e3ecc01483a31272426c16f849d16b912fe2918b3d089b133c84d43a180061694001804322ae45341d09155089a454408390f1212e127458c444d80620f7c5ad828903f2282c12e86df04fa090c71a827f0d590e860019157229a010c3238b3d02f6425c8a990f105e22cec8a8849d102d0b6629282d88473148c6cc41db8db61ab20d9c52d029b4c5c31a40378a4e5022016c733042a19d2001c043005a136c001803724e645f40a6917521ee14941d18695213905368be8697020e427403883a0806f000c01b802d008622ac84e8071029a45d487b8525115611320a6c6e3229e00c40a6916905a214d2001c02d0366000c01b8043020e076c0368be509f5076e3da92a30472076c1f1cccd110e1ea492a842528aa1ffa11cc28929321e4c68b89430699076e8c787f921f906ce02180371156000c20080e10732003401492e915e21a3c6448a448007010c01681b3097e041c00181db22d62b74047848310cd000e11c87e9000645ca0d9c0370dc612fc02180e107c60e6400681b2897f00b4021915107c64564083909700e2000a1f1c04300620f6c01b802d09b64ba43c5854d127209f425f4037808600b401b83e322f6148c083844d899e42721f1c04307c611348c886970b12041c852880d1401113629186ff099e0e8c85343e3808611348b883e3094b300c87f43e387c646343ff8071167a4292226c523118a133c22681070f7e428a226cb3d2136300c84140ab868a02aa01bc03705221132234c4831bd511368c1804307461de21d0c96b08d2366214fc2a910290a4627a8042847301c43f4909a806f00b48a7915104724554021803122ae24e475c8205006d08e6021803107b64c142a581908277113c420402d808604ec01691770522461c11c917f084a080445590a0847300b4021916d0472454a148c0e1231622ac850828780e2170a11cc031170a42840bcc2d117e22052070c6e3260a003473a8b7d074207540b1895e805b04ec0218179053e45f434b85110c6a24845f8806d213a40c40168291050e08e4070844c853f05e4021813b0a2212942ec84010dca0f7432188ab053d176607c86e507ba11840d9c1b30c85129637283dd0bb2129497345d98dca0f7441c864282f3010c09d81790a2245e48b4914f07ba4ba4519909d00e20b448a784a11f6a00a429ac9210dd51446346813a82f31a3402183dd25d2019c2eb8a3302f206cc14fc68f053e0b062128ca3148a1194376429f946614d4851802915e208020d9ca33230245ac84f807105a2181425080291f6d05e6346829f07ba1764974413b808606cc09d917722a6461c0bc917f07462f94850871f206905e60188d7722d904ee0d9804302f204ec8bd918d0582460c21291910d2e18d49628a3b020e4292160c04323221a5c8ab874722e1086646b87a8827705e40d980430d46086402181b302f21a8c288813b0d2e463c8c28be50746327c38f90a6827725144278635258a04ec16081070d6200a496687710ef11ac631a92c50d620b068b5842510e228ec241909b140640ba09dd18f230245bc7668ec911aa20844a2884f03ca0b4409d8289058114d651985348d6323544108945109e2392288c043036605e435180310d621c0434b917305123ae449c82050d7e0b4436581d10da61442380c0430d4618d4380874791aa208401882d115e63ae2380cb850062) (q (ReplayFast.packedGroup 6 0x3a241058cab08222ffc0e790cf05c20ba414b82cd057e3b1c488886302ba147c0d1413783ce01cca3488af0b1608e48678cd509fe01cc1688b791826436494c8f9c811f015c03789bb13721eb44288887113604dc267849d0df208042c5808f0a3a108423c84810e2a13fc1f0837787ee4a7c1bb839f05be3dca1bbc37723f10fde415881f1af64a7c39c922086ef082c36f413780ae01bc4dc889b110e26ec428849d0df208042c5808f084211e4240871509fe0f8409b81e78ca61b8c322837682b3191c1fb41378f5a19141fb91fb05a23dcc32886db17fe079c2d4409f826e0e02047c58b1399015e04f808f02b2015c86e44e99062439202bc07300ae432c35f8f9882b72d547f14159811e027c0ac8ba106622fc422688511aa6481a0acc64502b603760398b5523fd023e06e809f011e01cc418807316aa4332047c64504d205645b2858b011e434c00f8491168e310404a408fa1922e84198808e80af0f6c02b40dd813e042c06e43738cb616ba06ec09f01ba01bc3da92a316aa2de438f40dd81ba0656322815b96ca05663b28ba081bb0374085c01f0922201c30540dd80de1ed495188031242214403a858b17420cc448d815b02ba065408584e9058a49f466a854f059a16dc29888b910220372085cb7923e9027e085809f00e6056425a807305aa192c490881f1056156432d81f906e64f3c91984eb1ff50dce0f2820906e5156657a920685ab12d4169c6550db6026a0acd1ff124221443cb410b813e01cc085864b12421ed442892a305a612d42f3892111ba214466a84ff2582056433d82d120fa12847c34159a0c2418c011820b02b10b4e32583d917ce41d433d905c8217027c325807302160b4c25a858b05aa196c0fc89fb0ab2433c35f8f9c8ab337fc1e29088898339f459c42d599a6179a169c10b013e192c1ec8be70d1d04ee27f85588217027c325807314521ed442892a3027612d42f3810b19aa13fc960867b05a22ffc609820b1ffd042e3da92a30bce200c15a87a90f9628a446e882b0c96335427f92c10216082c2088bff04ea09cc16982d50dde19d433884c10f3e51e2085cfe504120354011810b0081179e66a891109fe14743ee8b62896b1b8c32f85ae87f3197c0fc413b80e628a446e88510c9604ec66a84ff07f21ecc1688bff041644e21fcc3d924022f9c105802324060566351933082771ea43e58a2910a2192c1ec8f7119aa13fc94c813b0cf60b446098ff482773f8410480d507f21084020409f82b201cc04f921307b647dc1688bff1ada082c177921b032e487204fc1590276419c806809f17e20f6c4288be720b619ec836413b82b201cc25a90d30276165e86b8597218d04ee1ed86550c8a431c7b882d121b222fc6098dff251e3e54102813a896b05640398a29103e20ac42884b50b16179c3a187b305a244c41058bfe8e871ed440191f9224210446f489c904e209022f3c3db0f6a4a8c3228f71122214743f085578aae0b4433d8c131fd9155e1298fde896b28a442891f50f6644b2151c9d70e860dfa0fdc93703f63b8a0acc15900e6266c5aa905e82b30a8c0ac443b802a01fe03f87a88547120c21d82a3219601cc4908851093f1ecc84742a380e6120c21d8a290bce1bb440f882b11ba13fc24f84b5041610442188a51039e09d413982d105a60b543778f311e5a0a8c33844b5a40e0b4460994191ff1127e376842107b619543228f7106fe275c4f7832d06da499ca12443b80e6162c3da8ccd0dda4a8c44d842109ca11e428e84972861056603989210f6a333440f880311361e8c0ac899b20e243747af84830dae1bb423c8557096a127c284886b111610ec16891fe8877304c528843a8f4701cc49088510b1647fc3cbc7b3226d1e4e17689ce8ef3035421782131db11dc6371944c8edf0bbc40b45f98bf232da341c2ef0d051d5e74291ac8e8f1134865471fa3f211348634701987e3f9237ac2ef1ad91bce96288ad0dd73a8c7b5939680ff01fc4e146df8cb22212369c831124218cc7cd46bf85a2304a358c2d113851a8e21093b88d37480c3e193988d1f4324846815121c118a649085fc8bcf01bc36b43f387e6232a2ecc06b106116e60e3913e894b0bdc4e7444d80de20c221cc0030522041c06b84a50d2e10e4200863f22a64554936844d0b721a6c29190970c6a277c4568421085e137c7d784ff00321f1492644a58872462c32c915908021e8c8c844398bce129434b85d90416196c21c88cd24861d5a2ecc65b2301129632d9184889b19648ab44398cb2196c8c140d78006035c21c85d9094a18a4347844d0cb219748b2856716691a3e105868f0d46186432c8b251b751a8e10588cd11623d9417686591b751a3e32c91710a4622ec5d54629850a45348a786590cba455c8a585231eca0bbc42588a724fa3a8c19884ff0a221f14441889c894b000c08380d70872454c8b684a5164a2d622ecc5350716179c105865b0bb1181632d91748bcf196c8a844cd8cb645fa06bc1070522000c31f8439099a035c1c584a50cb219748b285230bce133c7d88c3f2131179e10a888c894b19748b0444d8cba456a06bc43900060a4408384cd0bce035c22686050cb2082c25286198a463d9417787e7101d181610588cd11623d94176865921fd11360838291000610e426685e701ae082c32c8dff2311) (ReplayFast.packedGroup 6 0x35bc691437789da4e2c69143539aaa02c20d1c49d00e211ac6668201099e226c1f084dc832b1b0c3b940dd869626d469192b30b3623da058c0b10012035c06e8b2b21990376058800901ae01c406e883100ca481a06ec0711062037437184db0162002406b834b11d6022c83086590f16160c2d7876d0b2a47e4354869f0d4a120c9b3930d0a0a0f6c4cb8c3b0a35037603880b10012035c418920d136a09c403891271cfa4a32058c00901ae191461e80b10802068c865834b136a23ac5de8271051a0a8c21080dd055e079c0ca41a383ce10041a589b511d62ef4138828d04960a8c21080dd055e065486785231b16368486384571f25065636d864500e2127458a81a3031a224c0ba85770ebe49d2058c6db0ca2191461e80b1219643241ed8be701361c5c86340b18012035c36d86510c8a30f40ca80b123fe026c8fb89b511d6022c5de828d0496417c15184830842113c7188fe2832b079c00480d70db60d2c4da88eb177a0a3415181951c6a111c22581d90b2a06140b941958c8a1b6c4da828d11d62ef4151865124060374157878d032a47d42be845508a21aac24681d8832b01c41e0912281bb1324258859b0bf102c632286e30ca62d943a691fe80cb01949e24009801203e40588009032a0372172c491282a09a448385af0d721aba0cac19500e6019c00782e5106243945d8852304750b960ca8067001e0d4c1008421099e147424e807312422144a34889b110e1eb4142858b19aa1be423c84ff09020dda0cac073032a13a40398067001e162c11c883104772f9c875419585ca0804210849d00e651a444d888700ce003c142858b0b6e1be423c848104760652208c0671c5d037600480b100e60374274807300ce0a1441890df21ae01cc66a84ff25821b4a19fc65b03f1037600480b1067e03721a9c44d17e2214441585f317ce48ca19fc44d17e221444158067001e2f9c3d985f32289037605880dd05cb113490340dd816201cc3d8880117e22374415874b0b160ad406e83c5033e246c1a9869b04161044655827504e60b9419f88571766218a34dc0b10012147e033800f17ce483206ecbf11056207c57791268163002407c8009016201cc28f8067001e248442880dd219619ec5f390e681bb3b1c06e455789fe1f1206ec0730b1608e403380dd212506565f3913281bb194c71540b1801202c403980dd006a0aa440f882b10a21a6c095865500e6019c71581950aad1a6e03987ad0fd62e5c033800f028a47fc5f3869a81bb00240588073199a22bc06e812b16aa3f7c8fb87e10a3a244206ecb971fc247d48ff8807253102c614280b121ba168c86540b1850a2fc406e85a3016218cc7f140b18b460a1403386551c5648243f0851d094a2c82029c51d279221ba004c71f0162002434780730dce0f743518be705361a7428e80528e7314b445d471f8162002438f878f0f3e01cc37387390d451e7e00480b10e3e1ee43c7d0c900e61afa38fc0b100121e3c7cb80730f7227ec7c58c9d1f251a8e3cf871f0d451e7e84490911eb6424a3c7c0b128324324039908d0e3f248442887b28d47433c8669089041639f49e643098612085a191d2c51e7904d63258000816302c40378009026a0c8c34786bf199a221c3da884f0dce242c51d851d084213e43fd882f1ee60bbc7ff81c31fd90c8e09a806f0162002435186bf00de1ed4427844d0cf61e3a09ac06f199a221c0588009026a1004347890b1476147421087fb123e1004494413580de1eb4921800901620794347832304121c7c60986250592092c09a844d0b0b449c9e6920c86470024058868f00de248440f87ad248607947f08fe504162ffc0e781ed1f4e0b2412582f71fce04d629e837507020e7c19181350b0a091a3c7c6e71fe63ffc39cc53d105e13e215dc78b0cb20aec56441298f7a214c2f940b18e7201bc00486e70f6a213c3478129099e080428e842109f21fec3cf80b1105e1ecc89940b18dce133c28e84fd0aee13e4037849d03861e3c058882f22891e7e03787b50763213c33d412980121ce4347941900de1eb4921812915721e7a094c44d227102c6100849d00de1eb43ed87b50fda063c17689bf025222fc058827307611e7e03787b5109e1e5e3d991388e73002439c868f093a1b9c267844d0a3a449c27e857700711e3e24189e308f2147444884f924aa37320e1c49d03851d1e29682f719f51d0e90192010a3a22ec8914739a8321a8c38fc44d24011a8e004868f8dce21ca33acf7121cd19c60f388250e5117ae0c78b108bcf15ec32582690922316c04a44cb899612c22dbc49d1b491566a0c8fec8a9f18bc59681d480af197c02b408f8cb6015e01589d48013015c04780730012432c3da87ad109e19ec8738659110a082c0f390e48013153c02b807308021eb426792430a3a147c32c878b073e0e0416f923f04e22b2436884cb001212c42f58826860f0c1c31a41a38c8a127492481a3084228ea2a7c057011e147c2a7844d2465153e03987b5109e19ec02b808f0a3e1d1c903451f84020fde210815c8347194420089d706fe1b6c19687450b5230ec75b415d93ae0dfc5bd832d1cea0754317878f293104de102894c811f015c047813702ba1b8c0399469115e1eb432c88850b5e082c5bc90d682bb01cc3da8803056a2484415881f28d222bc2c5823921d6))))) (q (q (q (ReplayFast.packedGroup 6 0x4df482280e509061ccc17780711de2442c37a8bf101da1bb436b81c7059e0b2c480820f086210cc2848bfb0e061c1a072d1af140a07e2066c213193a442a043c009234a06241ed8be700a242c40388bf11056442c17681c719de4d4c13883311f9226d4015854c80a3196c1ed83b7095a0394147802f0d9a033412284d500a2021ca374189801206248d791b7089a51ac858849d27ea120c6a5444d8696035c03983e2831300248d28189236d081e58c910a83130024778874b0312470417782072162127403882ef0f6a1bd45228bf1099e213c47f882b0a5249f49e7820f0cda08e63048706840f0544004946b09be0d2c7e480d726a601cc73e418987be0f640048a0517cd056e0c7874682a3019c00480f701ae056c14281891d96441c1038fa302a20cfc88441518012162c039823902a1081e0048ecb00e624844158b3902a106262c5828500e6002488291a10aae0f148d184112351056e07b80d700e600248d281c522150546033800f1b3d014e1ee80f9187d0026029800900cb03dc032400980a61134004815102b626d413885b900da022c83c405380122e5c06b4009801205440ad844d1689002622680530a3e0f740ad800909ba019406b80730c9d014e28f820700a606240ad800923f201b426f8fe5041224843d6882b0dbe1612029c51f040e147c37383dd0312056c00480530e01147e0ad8151089a481a236c69d0109081e03285d901ad0626226815b2402056c00487bb20c201b40178151240e0f74a0c80111fca0dd410482a9105616120abd05d289e3f820a8c57102ae0544103818882a30624236857102ae0bb40c4815b0012054455c83199052213c50b82c682a30544454857c82af06242368571063206240ad800902ae113428f4319889a06240ad83190011165641588dd0bd115f6033800f17ce48b22b8c18908da15f42b8818902b60024226858b00ce003ca358be70662231c8a2457d8012056c0c485710afa22a41058067001e0a3ca358be7048a0cc489d824b24fa49e40e7457d915244e22b8c15b089a449a18cc8a9240107364b692691291062622681890ae208241688189039a248403980d7136a23ac138824b063115c62be80090ae2137c0c4815b05423eaa2bec44d001215c40c4815b09be06c40178ff3113e44e20e6c81f10a2308c0e645718312056c38b8571089a0a848984571889a1c5c004818902b648543dd941920d63fac0ebc06d0d7d0626004818909be075c226800902b606241ec84dd0c660aa4039859483af0f640ad806d124220c44158fe50412075c2c24189831211364188b2b00e6035a0c4c15b23f215c4830857d24020624226457d82b600242b887bb20c115c603684830a0a359226ed061289e3f921fbc7b724d233520c4c58b031108d611a86de831301cc0c484dd1b310ec61a580d6840f2ccc4568b9b08d9056e0ad8207172e11b213ccdc504f1056e0048595040e03e400484e900e60ec400491f707ee056a1d8c207001215f41d8846d00ce003c2c58651051e51ac32187670da2125c6d243b18afa081c004846d00ce003c7b88571025601cc2c583b08ae30a142b8457d840e15f400445959e06035a2bec4e90af9055e0ab8d728aaf14943ad86c10842155a2bec285224114464f7814888db03dc06b420780123c0c103424d80da093218cc1eb25860732150cc0308e108ee239846d135101fe036848300fd081e11d8319001208ec26f820701ae191c1ec8f7100e624844158b551fc64824150912484771a3c28840538c6608ec43c80528a23081c06b851123ee01cc490882b10a217cc0f3921c8a23081c06b80730a22056e490863302b5144606b80730012081c5aa83f78a220fdc37645118902120c3d0905e826f333443d89c3026e2ffa274c4bd0eca51aa26fc3d912091376039946910f6226c443858b0e6a3c44a2a4207840e0024264c28f28d60914261c331049611d61688dda86a71eec7c3413ba53204ec08f420781ae0024039858b13360d4c103847486a700bc1a94475a3ea1dc41f74455805e18aa103c239040e0f643238f711d8e44a21f7d12307630f149014353836201cca0c864f1fbd08ee2f28e04840f079c8fd4189927e51a438a896b115e21ec26f840307cd02c62da8a190985002600480d701ee02c20b8c525099d02c6058800901ae11541a9817107620fbc0c483d91656192c11d41898e96081c1a08188876305c41a984550162002406b83b10c8e0f6423a80650ce911d63a5820700da11d20c4c2ef11aa1ef40c4447580ca022c80843b18012035c1ec864707622d540368f71011640521d8c6470e96081c1a0852305de4a4446689450cfe0cc4288885e868311d423992bc82e30d041a9800901ae05c41d88b2b06a6115425a90ea87632cac86f4171816200240b880d6868302c422a83530012035c0b8834107620bb46b588ea8763195432383d9261a424a1a0c77121c105c60b882ef247e0ec4414420785de248437a882b10a20b349e7923f24fa081c1bd834104f2211442d445586a6002406b845509922cac86b44c98012035c38b83ef936a23ac032827104960fbc872445586a602c422a867106a602c400480d7136a09c4806806d038e422a22ac0b10012035c38b808b136a0194138901100da071c84743e183020f82226c08b01ad0f862ce93c5121e) (q (ReplayFast.packedGroup 6 0x18d210bc53d0dca019c27c84ff05ea0074306869723fa2b5c7f440e5826e14f4372808500ce13e427f94970aee06fc04d80e505ea16bc03882cb06ea483c8fc86970e260e9424081130bf606041d38093042e09b61368a36859704dc372853d0136007404285af00ce13e427f82cb0612165c8564309809604f408942cb85ea01c45f882cb0c6a1a5c0e2911085972fc4428807110621ecc35f8faa84eb4cbc84441378136007409b8275219e433486890ab0416181c3de93cd211109d604d8137003a01c413a85c3235509d613a820b0c1a1a5c895921108464f3213ac0710b86483a09bc09b003a04dc1be83730d2e43b459290b6826f01c409b87ff0d2e45248888f5b228d04de03882ed117e33bc5f887ad069e24043f58a230ffe32740e3869706220a6413a82d1238e47243998bfb0e0e14ac13b409b8572007436d809b061204dc882912b0d2e0e5c7d3802b089e0b2c486439791aa1ef44108f690ef6094a09bc309003a04dc1bed093210a123c84a413786120074038813705de0df434b911105a2157458087d71f590df649a88d4826f1b6c04d910f133a04dc8994309803a0c241be90cf21a21a5c30388cd0f7a23ec497437d8612007403887ff0d2e48445f8882b120224ba184c01d05da0c241b98697216e1ca4168901700da22fa1b9c2ed0ffe235403687bd10a61ca42f99014861300740388bf110560bb464e923f040a09c44eb814929322eec225874509520eec3ca40a18a7a1f843728067037e525c27c85bf06124c7c251873b167e02841cb86bb0d250c2603394970dca14f427c85bf06110b2e30f86170a661d220fcc113017d03962868460816b0b44030c0b51b0100962418ee2803b13d40728025218a018434b87ff00da1724804801d07524d7a0e0c6e517ce10cc03384f8830b197c1ed8f76804b0094372865f00c20f6ca084025804a039603086e70c9a02fa012c4fb00c203940c2865b00e21934666860723be00940fc8782830b01c45f881850cb6240446e81c10b8647ca0e0c64d199a21ec303835b04c60ea482c84831dc63f749458205223e0bc426b418581ca0a1c8f84061830a018429e865f03820622030c18500c242a486190b905a206a46b682f1210d06a603285c880c306a40c286e700c20dcc8ca406181ca06140d482cb0dce01841b991ca80c301c41be91dd05a212847ed802b088a2ffc102865b2776018420e84f30bc60dbc1fe437d8dce2fc442892cd06e64452165d19b23a247bc03882ca8353061407281a9217242a486090c30dce421c16882f1259a212c42488fb11ae104c5fd41a9830a0df421f9193233a1ccc37380e517e2240405f8065060606a406b9103031e0bc45fd8b8b0a3a1d042878ca8887f0df403881850dce0f6c21f91d30cb6190c03387a90e1250647e8443f86fa061421f85330a722fc440f885109d63dcc2c8847708923e9223bc449132510fe373807107b610fc033865b0c8510fe3d484f909fe30d21bec0e5233647448f7807101ca0b2e16882198192446a0c2c4d50cbe1b9410c81850b5e42ea0c2c21909aa197c37283db030a46543e7837c830b135432f86e5043210fc0c280e5059510fe34b85af23bd0b2e1ed82cb00ce11da165c0710dca14f432f9497059613e42bb802b12d62fc424b881f042e4fac47e84c7087e472c2758fd28433135410c90c50d2e03e428f86e50cbe0f6c03690090096190a28fc6e50a7a525c27c857709fe25ac666849710f618b410b421980e21354372865f030a0f6c30686970c86467c8ea82d100ce1b9429e84f909fe0862285c2d10941135626a911f0a130a1c84344d58a1213548f982872185142685c84fb850e475226ac2f109aa467c2d990c489ab0bc434b86070c6a214c5f88f732151134603885c881ff03fc26840e5895a0392268c3db101112b601081e281cb1ee407244ab8dce1a6206ec0f701b911360348778888f195c33e44338dc620ba06dc63901b5107e32286b4877f0cac39240e18cae03821dbc0f713f10df63728a428177001405d42cb8dca2eb215cc6530d190ab603684fa853703dc95940f3857203ca099c4e7026507060338e2a83270ab430d4009839200220b0c0f902c10626372829a830b13d407291d12336355486041558886191c268935081cb2134072409b877e195404d40e58596195407290bb0d1a0b2c85c90a905a2421c86182f1259a377c28588510496081443c84aa81cb0b2c03880e523aa2d548cf40e580e21a5c0728185020e163c372853d0d2e19541ee896b092e085c20f84470896002c0aa84f903824b9a0c2c53d01f605542bb859903120df410b40e58d2e01c4165818501ca041c19e872122064454168813681cb01c46aa9103233a1ed442793bf0662039432a83b7032603ec27b81750a1e0bfc25182ae88632d548ca41858d2e0b2c88991cb030a041c2c789b90e42226c1988e9b174241320c2d1cb00e2195407d80e5030a13dc1dbc5770b3225ac0c48600830b13fc36b84811da9039629c81850b2603920c4c44708960622072c6550a6603920c2c0fb0caa14cc29c8ae5030a039625181d90dc20392165c0310caa07fc2eb854a841f3b5427b418983b203ec2c984f70b962b92072c6cd07361b22066c5df041e09da043c009010e47040c48051216201c48d2865b07b605440668fc90056) (ReplayFast.packedGroup 6 0x4ae09581538e2e0282095c12b09ea476c02890bb029701c4285413780e62482095c01709ea028400e8fd91fa63f6c2d180511f2201c4095800501763e92095c0170142196c4e3815e8083085421a8df51dc60104339814b25a617fa050c1bb003a084409b80a108aa42c2050c1e9003a06ec108812b238204dc88582ed07b6197c323930d1c7a470c22180171f9201c40508ccd19de054c44d833124fe091c240824b08fa1f542bb8d23208904de00e81bb002e3f240f491bf053e084c71e88b105da442a095c01d002e06ec7e481e904220c5c0958137216200bc6af904500da18a218bc2ef237e0a7c1098e3d116108460dd801d042201448584211803a06ec03882111c7a1ffa108c01d037646bc00b8fc903d208445f8882b12020c5c2d181e6862f00740dd891d238108468df829f042638f445a87ff04e201b4a0a904483d306ec18b419f85da067a0ddc21100a2002400b801d03760c6c7cc41bb80e21afc0dd419f905607a4138819e837701c40f28017003a170c0dd421b8db6086c114431b861a43a2108c01d07b610045aa807100e601b49bf80ff042216048294211803a0f6c5c28581042107ee24181fa83773f5c0048ffc80af026c00b8057080201ec29a80028187030c1998067067d030e00b81bb06360ccc033828501850cce1ed88090637100402b807b01fd085e038806d201506ee00b801d09ea473a0ccc0f7036102ee17885270f6a1d8c5a540178176005a0a9c01d0802133400140ff8716000a030c48302a5005e03d801700ae01841d0401780f6005c02b8401011e1f7c5c4408f8c0a000a02fc015005600743f0844f063617c42c6862700bd005e10b83730db2005c03d865f003a168c02b802b07b64584001930d26fa06648b3902d1b1a06ea00bc07b06e6007410b85a300ae00ac1ed916122ca4df4816806d090603fc8b1872d22ce035c00b808e81ff03fc148408f803a4584200872d22ce0e2c06b801d22c2023c164815f82be0cca10bc37300ae01ec8ae41bb8d2e16242418217270e06ea1b9c6d90cc6015c1c3807b00050cce47a8f32862f007427a919880bf15a430f805e842301c40369010838f0b243c340cd887a240c17781bf038e1ccc9e78bfb06720ccc38382110199015e05d8056853f021c00491be80af014402b419987b6049a0bcd1dd082e44520a2c635090634c2093c4f11315030e1c391ca80af026c02b408f8c9a39aa030c01d07b6005c01580c280af018402b808f09ea266c00e91cf2416432c34b8afc81db2f9482f408f80ae018427a8e85003a023c8cc90b123860514885408f9cb6007487491ed17e221445864057803a0184015928109ea05e402b91fd0d2e196c4ea405780ae46d48569195028a441a02bc179011e0f6c02b869723be03b491187e1089e4ddc387837e81db2c9489a408f811e42ec86c812721b5023e0bc8073011e1a5c91291df05de1ca48378d9901da147410587e12445023e0478179803a487c86a91f723b244bc0a2c07305da0282030c061028a0f6c5f383170f16162c0398ed3083d02ae1a480aa828b0184371865f07b64c14030865f028a00ac00e83db033246fc043919917ce05e42a6419980c20c5c0a2802b003a0f6c0048be7111e153422483310efa209c2bb8199217e246c88c41998cbe05e697b80ab851202aa030c01d00c21f8401586550711018614f899b053e196c015801d00c2469490390cb241200244dc91cf11be240c3114061803a00ac0bc910b00120b44030911882f300742d1807300560f6c0bc91c1216246fc178818f010e1fc48cc851d033210849be86ed0906411214cc2990c1105e632d801d00120f1c8f5817921cd0a7e015801d053e47dc8d0912123f647e486380090a4e063c8e589dd0fe10a7e0158373053e441c05a8374853f01cc14f91b3236242b429389a6853f196c015803500120b4414f856723ba07fc2ac429f853e476a1b9c65b003a46bc90e921b225e0dcc96682f11096232447d85a486eb4454004910686e7476400491ae869f36d43da42f58b56181a165c06d03890a96036904084f303e40d8401d80a20072120cbbb07360aba10bc48324ae3a6a0fcc48303ed071e19e81bf930e49f20cfc81f10a2073c12082c68287286c46a41278d2e0cf494840bb8cb6106a050c18f067a163c58d409b802e078a01cc09707cd0076256809b0cb600740048039210a05ec0f290ab017642d4050819e817700247348e6500ca050c03981c70dea3274677829906f60d3c188827880730074093809b0012067c32d86e7017600e42d791068073067c038800900ca050c10b865b02f6019c00486e7264a13e42bb80391236125c198841904920fc413881c72341067e1ed853d038102ee00e809b001202ec882910f026f2fc42fe40bb803a026c00480bb0a3a067c09b8142833f026c9f484ff003a01c432d817b07c20e4c08940bb80e2196c0bd80670dce4f1499284f9037e050c2bb84ff005626e40cf86d710f605dc240848307ce07e421080bb0831085e28e81378f2612948d441278f72026a072c06d200d026e32d801d09b6026c09b853d0dca0b2c07290cd21a242ac84486970416235438c88b119720b7c27c872b0e5e2cfc15283cd05fe049a072c2cb026e1b9429e80850b5e019c17a84f909fe039410b91ab23423f0c34b83099cc2))) (q (ReplayFast.packedGroup 6 0x481c32392e924120a7489241bd802e0a9c4dc8301113601bc19581bd0b1615e4040912a865701bc4dc88870df2226c24e858b19aa289c23c84ff0c224832180cfe31d8e3e9a17dc51510310b160118176854f0d5c03984528527092c1988dda830f11945224177893a26e444d8cd50b1613fc23c88890401020624e8ade802f06d40c384f5234642bc7e380170732002c002807117e21ea442887d30cba0a244a0824904960cc41a382c7058a0b7c16481fd07d60cac1ca8115208605dc0404017830e005c27a91bd234642bc8a8833d0e42442210dc3550435090e00d8292844f10841514187844e13d40c390c9002e090a149c3b71b9e13b2121c07107ba0a9c7f0894104960df4900823785720eba113c4f5030e005c8ff90c9240a162434b807117e225ac48c849705120d8436a8248830f06d427a8017097e438c1138187201d089e34b810e844b03ec36241798302006c0bc418780362df41348ba1076a061c4b341fb85122504261824882030f2c180822681ab162434b81e8815301a406a8ed8804b3f8c1428fde802f005c27a8025015247fc86491a323ea04047f080ab805219741448387015624e46c08293048608941338162820304045f2905c820307ec6a49200815347d42828cd50151009600b84f5004a1e148ff4025802e13d401280a99d1645aa012d0c900e2162c16183ee802f07fc00b84f5215e04048d680a9236e0e2401280290cba0a241c3893922120a4c16f89cf0a3a0622012c3891f8e00941c340a989ea040414489b5046d0096857843d10f602a45f28025022508de3ab9150820313d40808785236d040627a9109051226d412491510662162c72a82c32375005e00b87c70726005c1ae81011aaa09f4807410187b204046dc907320e206f4810856720e9005e1ae8393046e50640f28016846f08dc1cb90d320ce006c89680dd22ea01bc05d9217176214741cf82fb073908de5f2907082eb0d2c0ba4017802e1b8c018878b051236042238236872f3a141c5439380da2d521c5ce8b01ad0e2603280d686bb0e245aa4293803a24ac1ae82930a0e132a1c4c01d00e201cc032909e870f19740bd4097812e3b8a1beca2f1be90dee525870a86d7149431a895b258a0daa1bac65d0b5d0dce2c481cc86d713fc92887c486af197400143538046073219fc0a123490cce8d08fc3207e12cc8d3431b81a63b620f0c42f03c10c5e073801300b90ba62968ce102110b8631491ba859b0bbc85a42cb84e2125c05942bf884e25720bcc51502f249ba159d049221e0b2c8ce429789121e9a072c07101c909f600f85e6816701a40594219884a086212ac887113621ec2024253884e0866466924908124f2c01c4213924221449df82f10a5a0cc46e4834e84234f149f4851d09fe2182099c1330a9217d40b741b98dca25ac0be8930833f029405b829a82f30edc193836a8167035405987ac82bf14549d641538426223209cc8af0dd504ae2178835080d036612d824481831dec45a40bf885e117205ace271e49010666688af113602d4002935116c6120427f8040816b110c93892a90a3a125c09c403f802e002401f801d0c961ba405f4017807e0b4c00b404189c211ec28e815e802f02d406c801723de01440a590c2802f00c4331803f002e010406040d9816a00fc00b8fdb0cc600c406c86970082400a06cc0b5002e3f6c01880d8816b00fc05a8005001600c4017812b080202845b184ff19aa03fc0bc868902a505e60bc8b4b01ba36320bcc6470886147440280a282bf125c051412b816a00bc01880a1025643042b39086825702d4018800b000a04ac050807117e2207c05d84eb223505666c680dd09a1036601f80a10802198c4ea80d8816b00fc2008159016a00fc31582d10256128410c415980e60362020c0410b5d04ae01f80a1002e04ac00280311f4a05642b38fd882b32d8c27f89c71be104e6270847b09fe12040ac412b807e028400b84f50c563f642b38fa481b3066407f408f8b16275431b81cc80830a246c08a0b056609f43b38242807f028420080d900820014005802f011e04ac1088209001200fc877914900e23272095c0a1002e0bbc23584ff1b2e0bbc004812b0d2e4a443ff855311620cf4038806d059227ec14884ed1ef104ae7d6812b1f3d023e020802f01b2028400b808f1fda4364899820917e2067a047c02f0012005c0bc8209279e20ac4568bf1251e00dc86d404181b20024050801d07b6100404785a302be084401f8255210201b44908041103e20ac129403f88d6140410486970b12232c4778635128a22d43e5927705d20bb417088ad122e1d4c94d9409059a0afc14b89d90f36177c29888b90ffa347c09c81b9007d010600487ff0c4a304c66689210f521a5c1ab887b11be207c3e580412471084600e85a30012005c80186970b1218d444c8bf11d360d4c7ce415f85de365c00e85a30012005c1ed862900e201cc03681f30b9a16047c4408f81b2002410892250d2e0f6c20087ff00e601b40af808e8423036441d80d9002e01440bcc0091fde1a5c3068f9482a74314095911e81b3054c27a80a123ba0364002800b005e42ec88a812b80e202ea06cc4f50256028400e80d923be169c34b817883d301c40ddc82d12d503661ed82d100a242ec1aa93770c8a1d945d0807101b2086a0afc58120d9) (q (ReplayFast.packedGroup 6 0x46cc032849d020e17ac883415b814e005c04080f900ca041c0ad849d07ba1b9c9bb8065020e01bc21e83e31262226c8e2851d05de4c94394857715ee11e20adc49d233a17ac88140a781020e2400b849d232646a40ad9104810305e4053808102f20f74372937700e21a5c1f191c683671a5c8cf417981021b9432c81b4814f1a5c8da40818102029c34b91c8814f02040de81790d2e029c8884179810202ce34b91aa814f0bbc29680a6810302cc8d981bd234205e431c801d093a02048d88b19220d02ce0bc849d00e2332c0d991c5009e02cc4a341b382f218e40de801d03de06cc040c6db03ea120411486ab04ce02020fac0cb062a224c210835e809f1b6c31c8ba104d227fc02741b3893a332c0d9910c83df06cc88241bd802e467c34b80f9002e465424e80711996466c0a6896b041e251a0dac38302f905e607c817c82c718d429683228203442c00e910881571a5c16c40818efe185431084b1048100b62388341078a11bc03c402987ee0a4200bc02d005202048558017015646ac08091a70d2e1274144833b00863f0a080d1ab0d2e127466540ab802e00b401490ab010202ac24e8d4917ca469c4f3903e810300b401480172156020405540eda3561a5c24e80f5234d020624e807123421ec49588101235602048a680ed1f86289c88281ef234e0ae48d44101837a4682055c017005a00a48d291050a4a133c8554029802e058c055802d073200a47c78427210a002c080828904920cc411290b50dca05e485b869704a505e6080838900e6058c0168017020202ac32e86e7070633341088d492165040601680ab216202ac0168399005242140808f8e82c702ac0168399215a42140148f8f02c606d485b86970ffe01cc072817906ad06d6055802d215a0e6484280291f1e06f40b1c02d015642c4080c02d0156005c76383570a4a0a247458249216e0cc42c494090af2395445380e5216a49240fa8f3d216502ce24190488157005c0168163016602ac1cc80290572084c038820281570a2418781ff0cba07ec055856f04920d1c08081d504560dc40fe40ab802e00b40558357087a226c24e8081036907ee0168017051202cc1cc802904920cc40fd82138402100415f41fba36646c48838fc5085e08920dad11122b217ac8e44163802e00b40ff81b5015607ec71e8071093a332c4b591bf0aee49b4885821323822df40b141fb802e00b40da80ab073200a434581fa844b14b468e93be836b00b405991af002e00b405980ab01c320748da40ab81c2352407080650166038400b802d036a1974373838306ae01bc21e8887113621ec108849d080a02ac7e5421190f6221c6ca41b5802e00b403880ab040503860708e8b002e00b405981b5235e0d5c21e88870c8a1b6c24e865d0402276c210822d1f91038607081a3002d038600b802d016606d41c5849d0b164af407091b2836b06d4745801706ae01bc059802d0406068c1f191be840746c412a8fc4816706d410180b3066e080c059864b010a197414483af0479080e0de80b384fa02ca0fdcfcf0d2a14947d140b3805a07ec1088fc9208a005c24e8071005a197420080b3144e09c48df83751776526438e85f70405084600b849d00e200b432e84010f5a492437c872320963f3c8e480b3144e471c1ba827117761c744518203840612c400282b683f7005c24e807107b200b420081fb1f9241140598a2704e246fc3538bbb2932121c47641fb802e01c474582c506ad0646183863900ce05f209ccccd027103b61ec8224805b06d4076801703f606447c98237005a4e94863821121a21a5c5f282891282402c125842b090627c424b8bbb219900b611b81fb03223e4c07680171482434434b864b010a433c46688c9005a0ebc86642a7803e124476a860a846f07ec0c890cb01da3a2c8688697002e11c4844419183f603b400b8191093a0cac1aa835d046e010c213869713b62f9443e82a720c908de24e8fe90d2e332c11b8fe486bb10049e293e91a92147427f893b27650d5624e8fdf00ca47f434b80f5046e47e2107c4810a3a15dc107432b802e0d540fd832b0d1601c42e18fe886ab005c24e8071032207ec07691f71d161c8c8fe41638cba2ef4144816283eb197414489430af6058e124834702c504e64438138832303b40c881f5066f192c0af80010eba18f44a082890d4209243659433068e0cda0fac19101da005c20693c4832307ec1958191050e482a0c8c32b002e07ec24e8071080219742d789410dd2092c0c881f502e22cbc89341f59fd23e9c29281f486573a2c076416382c61c6c0ea430180da40320bec49d00e205340be896a854f495477e4255893a289a076c35701da005c153807304aa4e9486386ed09062f948054255854e005c12a90cb00e606f42e190d084ab3b1c84440ed802e0a9c076830100de26e444d849d01020cac1aa91fd03fe09521aac49d00de289c4dc887b1136221c0ff84051a9247e2195cfdf1fd20e1c333848317ca3dfa180c0ed054e01bc00b89b911360c0424e8081144e19742f0865d0b5e1b9c1d7920e805b10bc01643019372226c0408fe9037b1b9c1ba40ed854e005c0de89b9115e21ec180832b23ee109c77e80ec865726e445789110a4a2d3c66a43019fc62de47ef41bd87b201bc15380171372221c44d8301037a12740408a272416) (ReplayFast.packedGroup 6 0x7362178a27028e125c2ca40bf890e114433b40ab809602ac71e910b28d60cc4a0291a48157008c05f81fd0c9603342c48697040e02ac0e69042840f406c0e6c06d0399080e1478202817f0f64011804b238644440fe91bd0a4a0a3ca3594150662412c0368203238e02fc7e7924d01ee46ac93693608407068c32580231776526425782b70fca09aa0fec051009507ee0178e2083eb23344a292a324921a1a0f7c34703a9062e1ec818a83d701b41d2405f8caa017a0efc01d225906fe00e833e82b7009c18b403f839200fa072c01b076d02ee8cc80a78746005a040d45f0929012e040804b014e42c437381350102029c858804b00ca425c1ee86e7003a42bc9bb90b300e60f8c856404b810242dc34b90ab0176005c04090a9014e42c400e90af215a233431a924310f2039485984251dfa401ca0a804b04e20214166923e81cb005c04080a721620f7485482b926ee013c85a9007279e23a477e40bb810242dc05390b1003a42bc066815f0a2a008c072848111c2108434b82e2814f06fc040815b215a02ec85780a7216a148c6c58421084a057485941bf8102056c8568285017642bc05381b303ce42cc2128a3d2109056e04080bb215e005c85480a70e9639941ec864b17ce42d4291802321560bbc379881710562144480849b03da48fc91e82c705321c2a05dc08101761c5c85640bb814e077c25a8081216a005c85480e50cb60b5420d90b3215613047c740a7810242dc34b8589014e02ec06680e4817702041f690b6814f02044e890ac8103020405380bb067e46da05dc15b002e06fc03880bb232a141466a86d72296120c06e903c8177056c00b81bf014e465c8c980bb01fe12d48ce8f0b220502ee00b815b014e465c0df802300e203dc88180bb096a46720dfc01702b60a1c8cf41bd819a40f20d1c64b0379056e053815b2346029c0ad8071034632f48d641a3814e068c0ad8bf1120220ac0388eed0e960f640f5915119aa2ec416191bb037e0bbc37a8521279e48fc3778273047107ae1a588eb03e60b820c5c581043a12440c0809304da0e9a0adc1a30316015c03883db0e9607bc5f88ccd0f6a20ac4288901115e200c0f580d719aa244415a851d02b62de48d08fc523664ec40df82ef0a424f3c3778311059e0ce410682770e0d056e415805707b62f9c1cf815b05be2cc419941eb80e20d2c47581f30e2e07aa0f9c6e30f1608cc5f341ef8346062c03880dd01ae162c2da857b0a9e0eec66a8d990a3a0e7428281eba34218a48d941df80ae09f20c5c1a3002e077c16a84b50c9606f402b865b004601c45f88ccd1056214445781eb01ae335448884ff0a3a515c2519365001639d40c5858683d7015c4da827103d607bc2f982b283df25f47e141df81da068a0e0c5890931068e0d182870e2e46d20dec48d0a3226220d1c1a300e244440e291aa836b1a5c2c48352834701c41f641958a4a440a0bcc5770b16035c1a58195136903861a18de2814f020400b80a701c246640388179238218a48d24179a3320a7c32886e30706079a070c0e1002e05e40d1919482f306f40da8178837b029c0da91a9036616dc88241b581c212740da81a30ede46ca0dac49d014e06cc95d851d073e0b7c5f88b30836715dc2c583b10b05027e4a2895b11a6358c28e809e81c3029c070808107b2005c8cc829f0c8e46947b891c105de12740d980d70bd6442a0d9c8eb136a2ef4138828d044e2252070c01701c2464c07080a7002e1274161919d102e177488140ed8c960b92070c0e101da46a40bcc0a70a461be4441888725461ef448880d7136a09c4946910481db0b0c05340e187b2029c24e864b17ce03843b7910e81c30bb44508960814f0204053849d00e205e4070872301d905e68d78e3d1996251c8df8481090608a41349044819b192c0de40a7819a05e400b8081014e12740388723233e06d432381b3289906d632581b5037b007c2488ba104d20ffc0ef86b30b960d9c3bf41b582f212740388723238e005c8cf80cd0102412c2268fcf003206d417685250b6e1ebc4b0885509fe220c1108b68836b05e424e80710e4644420d9c7ad0db6196452284210b520dfc138870d293105e600b8081019a029c37d91991dea3bc471e849d00e2251c0a6863511aa25ac2d685d5258a1ef451d84bb0aa20e1429740a782f2029c0d9849d0d2e1dbc8e440a78c6a4b1424e80710df2029a0bcc6e9097a47048df849d040d033604080cc81db14143d79110819b469440e91aa8167180c50481d8814f1c8c8e44081814e1e1404040a781020cd4059801d237a005c8cb91bb003a029a059c0810c96364c040864b010a02cc00b860d03661a5c8e482ef000301c424e864b00461454000815f11c218f42408487091a108451d8895110209c495884790aee1f3416b83d6816702043258d930166192c038849d060e05344a3896b000e006428e84810aee13dc76a80ed1f85020600e80170102465c06682b9234605e403291510dce0f7426d92e70f1611b461d84ab03822b2428e827105f20402066c01d010205e400b91972376468c00e806522a20bbc37380711dda0f743949377208646e450e882b019905e6040801d050e46f2053c1f32345020604080a7071201bc23684970dce19641c181890a3a24c20adc39f07020b7c33c86f7247d029e04080a702b6)))) (q (q (ReplayFast.packedGroup 6 0x3a47fc820905b644fa074c651095a46fc00492350cb6489c00a80e920f2120c036869703f2251c5b8849d1e724392074c651095a46fc00492350cb248cc32d92270c7e18f434b8635258a03a4a27820d05de2d12074d0e5093a0a740e640c3836a440c88b80e9047a446c0618fa500a2052c84341b58f3a03a60da80e9223d06d60da9115222e007488c812504c64074475848321e6162c56e41b5a22e03a488f9103036a4452074d117003a03a488c41b580ae007488c81231f4a00fc28282d1032e1f8c88d40e9848a06d480e864b01d106d688b801f049a0a1c8438d91036a01cc59a424d803e445c0338d910a11091669e911481d3162434b824501d24452122c06d036b1d2c0da424187660a6c2f78d22836b447c34b80230482445c0da91190a2a4cc44c4842109020b8a0dac1b5223d090634b8023003a0dcc88c423d80a2007488c908700e201040918697223e065c1694239a1860424843423780f2444a119c4931fb908b6665846710e108ae011881906e601b4828422584d20e9a034d05100d242f20f5c589238d067600091b281d314140f540b7816e03a40ce816e844312b410bc001234108461b38ae6841b233445892492486081491f8dd504e210844fb41fb8d2e43420ebd1f500ae3f7a023d35f008e024209cc06b027103f632682630f0e01dc6b080fd272104ae46a88cb119a1ef4460812a839b4ddc89f412ba49204aa0e0c3290291066e34b913c833317146994191893a28020bac3a7014a1fcc122415fa56e07520a2c483103504ee0368144826b1374866412f87b607ea094c9d717220522086c07106010416282810481b70a145ac40338f161b8c15d86d1187612c42f888fc800300043c2800100121e74025805101b60004004879d009600cc01183d92372054492691a322123f1c176831926a5036e00080090f3a012c019802310d246dc8d180010012012c01188690c8e0f647b8910923760bb47008129166222bc3f7891109ca04bc21c8bcb0aee06340ba40b38046145ca2b40ab90ba503433540338f3a02ac000800900660a3c88289b5234a3b1c21c40ab806600047818033000200243ce843928d60cc416184e9053e162c4639361221d00ce00080090f3a012a014c0e5021a13b2000c79d0052145407c801d00460f6401980010156012a000c0330052145407c801d00460f6400080aba49a068c0af848711c2117c30b85650ae61f3446c811702ca51aa000c023005214540af8481026a036c00e8033016603e400080ab042e23344a492430aee066427b81910e8502ae00e813b021e02aa000c029003a1a5c11280012256483c39c921080031a5c014819b05de000484a873921d9066e34b802921de452417680008333433c13a90cc8277233492181910d0643ac55c909281670cd40144033805200cc0118de50c7a191c3ae84b708a214546a683ad01f20074147813b0fea1f34059836f0bda1b4209dc2d70a9100ce014801d0a2a4a640f2803304f100a63ce8028815741748398b25204100a601480ab0276066434b88d510a616ac90387b3227d066609d8029015648d49058b25228504ee09d80290156066417a8697128a4a8c06694090a4a449c12690248333008c1ec8199019a066c0e0912b1d8e07346c4924c839b434410b849d00f1070610582a1205201b436e419ba41e0a848a34199819a070410581cd0c6e19640cd8199051e0914125820d04210666105802303320ab40eb82119fd2186480141d7885e08420e6c0cd0382075c0e6828f048a092c10682211fd108363128473165d07360118199055a000c0e681771f3d073621781cd0402405a0ccc40103ca00cc0cc41c1a41e070480041d783ae066e105819a83af1a14800419b91aa22d4410819b04e226dc106413b805202ac09d8057044a1a5c46a88530b56075a112d205245e2c9489e41d78f2e480209dc029015603340eb82250d2e04ec46a42259fd24004110cb251f59075e18681d7044218ca0ebd20503ae41da110c05104422fc4418806d202d088690781c183ae41fa09dc8530b563f943d98faa823f2eec2fb9498805300a4055813b0442115c94c84ff03821a5c08f84810c8e008c0fb8307128a0a4442780f709be127c86541c1a41607048a14221827600a40558023044a1a5c3238221128a232c46a946b109e49dc3de8331106e354c7f14225a416450c44f8ffc817f02fc0594221860e232c46a84411f3104ee014813b08ae4a645b684ff226e47fc5278485050504ee01484bd01561ba40aa91371fe247fc5278b08805312f405586e90ca2191c011813b0052115c94c84ff0a3202fc36d837f01661c3439e88a3055e09c43178497177a16a414888a70cd500a625e81550046079401486970346080c05f82a7006602cc0cc879111460a4415682af04e2162c42c84971b4a3eb2014c4bd02aa00a209dc4bd01561ba40aa822108ae4a6427f813b0d2e481489e81c186fe0b44459413b815604ec14880f709be089494c84ff03823c9403888af219237ec846422581ee137c0559205227a438c16882ed0d8d08860148697035900a6323802303ca080c0198199005106b6902913d113e3fda0aac02316c6145c28c84a3014614fc38781550359084e03886be842304e410090ee841f01b4154420d9fd21bf48004207805e0662059c0230165) (q (ReplayFast.packedGroup 6 0x54013814c8067029c027805b00ae067406b801500d604e41ee80f9249a059c88a91d7239642ec24e85eb23ba19640c480330a3a09c42a0890a82cf035c02b83dd002a03e4926804b172e073208cce75023104e60ce80d700ae01ac09c80a70ba2465474080ba8273029c0ce806b01ae015c09c91e123d2476403982c08273029c0ce806b002a015c09c8027107e51ac73a824b04ba09a4198854f027e0714142814da49a0efc922845b0ad64dc451f4139814e067403580d700ae2e5c0e691ca80d700540ce80d7014e0f6432580ed1b262f9c3c4806b02ce04e48e991eb233a0b440a68177218504e63258d93033a035c0538139009602ec8c9946b0b160cc472a91028273192c6c9819d01ae03b405383d917ce1e24035813916aa473a09cc3d90c962f9c07680a7002a364c0b3819d01ae04e43c44167814e06741ec864b17ce03b406b805723ca47842c58166839b47448e682ab2171071623a91ca838307cc123419d8116029c4da828f11d6092c6c6804b00ae067435891cc833b01944da80a7051e067485c90bf1806421a0cec065136a022c053828f1b1a12740ce8237239d067604580a7023726d41478d8d022f2d54025405b814e3f047e884c9002e35547c8404f80b6013c328811b1f82045c3a68fdb138e3f5c7e8803f1faa148c0ce84cf1f2106760a68fd08237013c00480e380fe3f0a02dcb3d002d013e08b894f022e038c32886450e9a1b6c027819b08b2016c0ce811a80b7016c288411b802a0db408d82310381013e00a800b001e39d49bb8765009e0924140862f046204fc3fb41178ca21dda071c6510c8a1b6c41f828f28d62b6473a82690d9a2b24a4c811f06921d9413f81d505464f1c33486ab04621164071800f0b9e34fc0a489ef022d067628d85c703cd04a62aa86e3044605246d98128833700544eb837f121a08bc118856d0ae9057603f8009095a012c14789b51d8610e2043c001220d01fe03f808701d312b4004804b00a220fc134904300da0714884408781d201fc00084ad0012012c14789b5087201cc043819b02ba2eec21084972655066e25681c52219021e25680090096021c0298665095a0024025828f136a10e403981e50c520f8c3d68235236503a603f81cd01d2002425684db00f2012c147946b136a0cc421c858b118e00048d98777236103a60e6807f09b60024256804b02a20a3ca3589b5066210e4074858b033606720e6c1cd00fd079e3be86aa839b0a1400484ad009620fc147946b04ce09a44da8331069210e4039858b118e066c82482b10906471411386ec83370a3c4da883f09b601e4371878b1592079c368869f092e12bc41392bb0b42147430f88fc82a70d042918b6680ff054c0cd807e836b076c6908228835b047c3ca949883371a5c256819b009606b441f828f28d60ac4036848304ce471c376949908420e44151419b85a21a5c256819b00e201cc0368251035a053487690a7202e191436d8bbd04d21abc69086ac835b012c5bf904a833712b4758804b05fa51aa03fc153036a12b434b91bd00fe06b20bcc92117e201b48718b7f20ed01fe34b807f230a01cc0bc407f895a1a5c8de807f21c601c40bcc1c5033501fe07b8015107e092c134807f20ed054e0da869702a6000490c41538d2e054c038806d0002436c5bf906e82a71a5c3148001244a07340bc82a102a507362568001236a0ae49118b2502a506d602884ad01421a5c000819300ae1c5c7f7821321b5064e25681fc82f3000490f4153800244d2074cf65177d01e6074800100f10536a358293107d052e31e86370ac101e6074865d0ca2052c0a9819301da19643c4806d0c6e0534011911d03ea01e42378578829b052c0c9814d02a606d4291863d02f203ba0dac14b0326148c0a681530c7a0d040bc8d988327054c07480ed029605340a9865d0cb6064c8284167a0a201b40b3419380da197432d865923ca18f40bc8167878a445a0a9c14b01d2196c32e863702a6479c34484ff0d2e08aa0a9c0e90046052c07486590cba18dc0a991f30d2e07d488e4153829603a432e863702a600b488f41538d2e1e6203bc23f00ee064c6d4414d8f3a03a20a5c14b0cba19648f5865b23c2446413d814d23da054c26790be82a70a3ca3589b50662473c8b093bf00e6261a0a6c65b0296196432e827b223219448f491eb23c203a434b86070616053431a8719085e42fc96291611fae0a3ca3584df004e0a740b38b9c829700040744087895a021a074c65d01d2052c8ec865d0cb6478432891e9084a080485f883f04d20ac4829414b81d2052c38b86590cba4774016911482971974074865b23ae197432d85050cb2479432891e3239a2ee488b40e98cb6196432884ad01d2052c0a991ad242a485c1058b432259054e0748651095a054c8d8800924461a5c32884ad2362196491088d510a619ec8fc41538c7e194432c865b01d2052c25681b5009646cc29181531f8a00540138e21229e30fc0a89107234246d417b85b0836b03a40da865922662c948fd41b584161ce46ff80e92241052e2569213235e486c90e8739225d03a638b865101d2196c32c84ad053e052c8db92292456082c30387bd279a44da0a5c4ad053e10940a584ad11ba18d434b8e3d108648da0a5d2c5084a21e4a2a82ea81d312b432d86590ca21c5c8df9233244e) (ReplayFast.packedGroup 6 0x10603590bf005242ec282802700d602d485f4037804e232a014c027005200dc03590bf00460f6432583f721322f9c0c590c51b1a0dca014c029217100de86190bd006e3e44013806b217e148c0f090c10046009c323806b0f3242fa01bc02700d642fc86190bd0a4639b402090c10e6618d44a292c5115a23fc382908704724f5401b842d085215fc2818f488083430c03590bf008242ec1428081217a0f6c015937d00bd0206013806b118a42fa020c06b217e4a645b680ed09fe42f445692c7210d00a603090bb0052021401384430c8e01ac85f802324fe421c2408ea72132010414b8081048235648614041804e01ac85f8d8d0081020622180231a6a1464323927f0166195414b80f101460dbc040408589fe008c5b1402980c242ec02b90c101f213fc0138f9100d642fc31a817f113222b402580ab213200a404240f980c242ec02b90b91f22430407c80270cbe01ac85f83db016a05fc862804b0dc64b8a07cc027218201ac85f90c302d6421a030c02700ae3e4403590bf0a0a018407c80fa80c3009c030900881f342e402b8f9101f200fc3aa804a81f303e486283db032e009c03590bf0a0a03ee18490c081f301ac69e90be81db009c31a40e387a6005a06bc0270d090336256804a8193009c23440c3804e1a0204ec02708e101fe01383f280d7027403590bb00fe033204ec0271b1a1ffa035c0270c6a01ac042cd8d124101ae01380c3217218e431e801d217a01ac861807f119a23ec46a88530c6a4b14042909901f603247c884271c0a0f9401c851d0036060424084ff09ee397404984d90139032601390870a5a249c96682f12182012c11782e8818701ac00e90bd07ba009c31a92c5047210949bb90c0810b42e403f90c5004e0cf42c788cf098a245402581f70eb212043ba8ede80d703e419a90bb0572430400e90bd0dca01aa03fc07f002e1b9c1ee8a5680ff009c3ff805b035101ae013821880b712b4004804a805b1ffc013c14d004e00b403580c32225009e0718051010a01fc02d806b004e42fc8ec8071096a47ac8e780c9038e0282013c02701c6014403f806b01fa045c07684b51b1a41348e990b9199a149c1e288af122215dc237915b01ae2c7a08bc08500d6472a07ec02701c601441ed808500fe01ac07e84d11242207c08b8185096a065c0fe84eb23b5045e0718051007e012c27883a9162e03f4042802d00d6070c8ee8f0b22b903f603f80e307b623ac1a58263038200fc0fe40e3810a01fc02d802d00d6445c8f091d707b2192c0768be720a2479413d91cd00da0bc41e28bb1069e15dc8af80d7831a32da042c05b005a01ac042871723c102161ef8051010a012c32681250752098c10d805b00d6009c38b91e90966414a042c051004e016c03580850c8a1c5c85f91e900e22fc43d58435103e0672042c07f07b6016c0358be7007e1c5c8e7407f80b61a5c035814d029201fc38b91de80ff01ac016814d022e01fc0fe80270d2e016c0a4805101c601c466688af0cb600d4325827d20b202cc0d18023094602140c48215015210844708e930831021632d85af02aa0b4a03fc14d0d2e01ac03f80fd23bd01fe035814d0d2e049482c8263075219340168117004e0f7c259821b0311016e016869700d6007402d814d23cd016e00e83dd005a01ac01386e700ca016c8af937700e6478c03f91970552207c27591cc80ff0074035802d00b60f74373937723c6009c326812520a212cc6c991d6805b06b40a6869700d601fc016911f18064752016c07f00d600b4045812501ae3b1c0769114805b01fc035802d222a413c292806d126211bc6cc402d8c960f640358be7005a444c0a9911c805b01ac0168c0323a501fe34b806b004e01fc88f91df23da192c04291f323aa1f04084c79d233d01fe035807f22321e1488a407f804e01ac03f91d907ba1b9c032937722ba476c0398719085e289c4438497021211b48ee407f80d6009c1ec864b0f0a03b45f3905323d6473c03687c10192071c05d405b80b6029a035c00102f201ac004802700fe18cc9628879030e009c213945482f31a5c0358009004e18cc0bc806b004e18cc03f800900a22fc40fd406b895a064c03f869700960a3c0e2843900e600048d1806b234107164da91aa8387475c02890ba835b01ac11d802680d701ac013419d91ba1d4207ec2630c96009c01a825f036a03f20c4c69723e1061e34b91fc82931a5c8f641178d2e479a071c6972189026e692804e80d7109c0c38896804f009c0358697022e01fc04d80572409026e08b807f0d2e01ac04d80e30096009c0c4819d23fa44ac0b8920b0386483c15c8148833b01ac04d80e3004e1a5c08b807f21a106260008117804e053434b91d5004e0534035809b01c61a5c8628071022d05de123824904ce18ba035c06b004e1a5c03f8fe8820f041c0b3c079000501ae0a6802700d505365b980a682934844296881281c7029c013946b051e252c07194150d2e3fa48d5906523aa04640368831241d0466a4c83910a6e08c408c4139872206b208cc1490e7a06b2071c051014e009c34b807f23ce3f7488f8c0300a647b2035c6971fb9016e027821f10c9013e1e78259068a2862013c4ad004d00ce131883e804f013c019800901c60024025805300020a3c4da8051107e0464134802702a205748d34027827e))) (q (ReplayFast.packedGroup 6 0x10ec7ea403b808a000401d82c30f3a029c02491cd00ae0b4c7e891d1006e49dc5c68df4809300ec00082c3008a1e74053803f0f0a47948f08049129e3f540068023034602fc27490510f1a047c02082cb055d01268f180f9222d0116000803b0f3a029c0258207232d00ee000879d014e011c3c2864b0f3a029c16184e900be00ec9249193009602ec8cd919d0052148c79e8122807700ec8e8804523dd011e0598040808b01f4178911a8077039c059884f008200ec02291d300460502022c1550542048a01dd1cf23d64b3488c40298a5a047200bc0b30051004e05091ce801b004c006801b0315004e05c800d8116003407280130b8e0892009c00d01ca004c00b818101ee09a40529415017a146c01d816e8027005c006801b0302004c07289e901ee0112009c00d01ca005c0c080f700b2004c022c1a90a35004e30a85bf15c9003600b80f7008e003402c937d002604fc06e80e101c60112023c269014a0e9ca0a883f0fe5005e00d818101ee4d7c02a85130a1e005c05b8093008e069424540478036060407b935f00aa144c2878017016e024c048829b02de0dbc11f80ce802f09a40ba804b0102005c02a850f0a26145427f801b26be00740c080f7014a0e9c009819f008e034c0248481072a07642cc89ed1a4605bc0998363031a13f416e863d0c720ca4a0a869104e202bc06080d901d6082c95892150196435a057c04100e202bc3ec87db24aa224c1f480cb23ad05d6040818100360984023818281c7096c0f7408184d205d200bc3dd01ee005c071808104de0ef41da419f814a134c1d34055824a067c02a41a98c3e185c2cf8ae4808b060400d80f71a460a6c2f7859f0c3e16fc2e080e5012601145bb419f89da039419383dd0b02090c9848363033d004e07b80a5008a004a02ac24301ee060427683b906c60152091cfa50246505a0d3c0731b590686241806a804f009c119419d804e1cc20c8c027045904ae013812a821f009c087418f804e06420c4c02703c1025e01380968277009c09d4187804e1a0a0bec02702f905fe013830882f3009c1bd4173804e0daa0b6c02703d105ae0138252811f009c0474163804e06ea0afc0270d6d056e01381b88073009c01c4155804e05fa0a9c0270579053601383f681df009c0774149804e18c20a1c02711dd050601387988197009c0654121804e0de208ec027124d037e01380de81eb009c07a4115804e21d2088c027280903f6013873481f3009c0b540f3804e21c2078c0270f6d03ae01388d081cf009c4a240d9804e233a058c02708fd02ae013875881472dfc0204043804e010a04cc02703e901f60138df680eb0b44013814280bb009c46a4059801a513a009c013001a004202ac1731c2e05b2006c63b06b6015409f805d00b20034009807500c60f741ec80e50ad616fc28d407580b2039c02a405d96fe016402a83dd001e0f6409f80e503022b9430a86170a35016602a83c30776017404c83dd015618fc001811124ca0d34a3580410246069c38840558af60f74055809900fa017493281110c7e000c0098075006a02c4132894b0ab6091c1c6804b06ce0d8c4d6809112ca260c07e85bd00b201544c889570abe0c4c05140b1801a18bc0a08977194a02ac020818f024501f6070857b0c5e057a02ec5b500ba15ec09f854e80bb16d403e854f001a004c0758b7b00b901f604c83dd0156048c05880410c820f6c31f8013077601f406c8003031e03c428e8547023a1e2c39382df139d03c61ee83db073a09ec4ba40d98162037203ec641034e0bfc0d7834b00f902c604c83dd01560f6c05883bb01e203e409181150a8e09ec4c2813f02b60f244aa823102424d344ba8395035502c607980d9016105064a58249071e0752073c3250729030601388b48133009c009809901ce04741ee800d0c820f6c31f81490e56068420a861d028210dc10280c08293026419080e7022a0c74025863f072a045c001411d801a0f641ed832d065e1cfc39e845a822b0f7432083db0c7e045407c872b0342150c30985ba822b0cb4197815a81cf0f7405583db0a8e0c0c073814901ce0f740558303022a095c3bd80fa822b009c1ee83db0a8e18fc08a912322120bbc0048a250aa644f44a28331067a0b24951837700050456291814d130a00244e540e7804e18fc08e910f0012045476180e702a6000a08ec02707ba02ac18183db0a8e02640aa809d240646ec17686b700122614916811d046204fc0ad4155804e0f741ed9229241247041768ca3041a01c4873415384d202920a6c523130a0bbc37f912a8293009c1ee83db05ee261429685270d0647fa08ec02707ba045408e85d321cd047601383db0a4a174c870411587ba0f6c89d9093229220748a04099a82a004c079805b0132038431740f380260a2c1328211048d0266134863f000601cc12385db06ce0d8c04c80910902012c1ee81110c7e000c1ee800f07b2045408e80f309fe03f436b9280822f009c39b40fd930625ec0e5897e81f7009c42340f986420c7c0ad40f1864e0c940ad40b5804e3b0a059c0270c1902ae31d863f018e029a051c359049d027e01383aa810b009c0b140618c9a098c0308a468103008432681b680d7009c1f24061843e4e6c0ee405f804e2332020c06b004e42fc01490bb2172010486280610a0a42f4179809f2185) (q (ReplayFast.packedGroup 6 0x3c88f800b003a479c7ee802523be00548f880850a7647ca005c02b021200ac010800b005647b400f801a8057477c8f6800b001a00aa010d1e7004247b201ec00700b200947ee402ba2ce3a148ea402983920012013d24d00810096213802503424162012c427004a5054134828f008201c40a984810452289c8f84025893a028a00dc01b001a459a00dc0230082009c7ee80250035009e020806f003a47b4011802b011d0096037821506fa092c0129059043a12442108094804b085400e91ed01521084325809f07f5007e003801f1b22479c010d11f0042416429284db01ce4a8c272800d24c9008632580211fba006404c402180da21fc00dd1f1002b003c00a91ed22ce191c011814c802b00748f386470242080c020400f801a002e0879058800b001c0668d910042001406680071b2200547e0801b207a00bc241800b0caa04ea005c097233500160058005005e010403891cb03c610c2005c007003a47648e583db00c24a148ca4007800e0294142802500c6003c0ff800b0142078c8ca400b800e078c007803d0822197c03383f903fe018c0148025014a002c0288041009601c416884a1004e36c201ec03d03fe003c031802509e200fc8ce403d810200a62788063014a029c02a803d23e2003c01491ef0cbe002c2c4816d00c900f6007802900c60154053841123dd00a6007806300aa009437d8029014e00fc8cd402980c601540148dc300c60154052828500f6476a014c029014a019c003803d029a003c331804d043e01540278dc6807b003c331804d043e01540528285009e488a014c03d0052029a01ec025014a01f417885270b62018c02a8dc280530094052807d05e2149c2d8800f0cc6013410f8055014a0a141e880ad04b201dc8bc400f804a01f4007800700ce00a4052805500c6478c05381c9001600f449e82f1008a48bc29385b12481011602a80630052003c8f180a700ce026a01ec029001e015403180af23c5003e052802500fa03e401e80630052003c8f380af2461003e02280890116018c0148067001e4ba4018915e811701ec052408980520294018807b230501160318029014a0a148eb80a7008a0206052802501f201f2022c08b242d00f60ff8063005202941428067000e475c022808120a100a60148089017a00f2014c0bd014e02dc0458055004a029426d807d017202fc01482e6817f01f40528055050a031405f80f7173645e205fc025005201f205cc07d014a149402a8285244206247f640b7814e019c32e80c6815f022c05340ad93c20d0c12c4089814a0224763807c8113029414280bd0c1d0156057806300aa002c00380ad011203dc8af80a500ce0532057c0a5000e02fc056c0f7014a018c02a8285016a4572031c0b7004a01f4176923f04e229bc0578024807b009403e82ed016e48fc0f680ed040a09c403e80a50a4a009417682850016001c96287ef081225841a8812d0842125c0c680ad026200f406880631f2902de921805e80ab002c0038545014d009605284db016e0a1425691a10172015406591f501ae015c01240cb81da01f40528525050a02dc25691a109b602e402a80091ce247f205fc0bf00f902de052807d02e602dc0058007011202e400091cc816f02e405b80a5050a474400091f8817f019c04c40b9814a0a1405b800b000e029c2a291f900ce053453640b7817e02dc00381e3014e02e205fc0b7014a136c0ff8054817b01f40b980a4817302940338007029a36ba05bc07d014a02dc29284db095a054414280b90e9e47f205cc07d014a05cc05bc0a5050a02dc25680a5050a085c02b80a509b6000406b8024816f00048fa40af822201f2026c0670016001c02640a5814a02bc061807c815f07fc05a8b98814b02d4081408b8cc2022a04ac31b01290286142800b00c1027e24080f0812710f402e409181da0644490407d895a01f2045c0670016097c1e7814e80fb01f4045809100e60f52048c08b00e6036a045c0a700fa022c07e911481170a1405380fd16a10206036866e80fb001c0f180a7000202d459a407b80ce001c0a64069801a413a032c0510081018601f865f0392007420081c302da06cc2d34013803a004a02dc2630c9a076c0da83c306d205da022c2fb23c2042c0224049a39a04948cb804900e2132485e404996aa4732022c00d22bd00ee0d3802c8063016c0188e8b009100c6018803b0252029a01dc05b001a043c8264031808a00c401d840101d100ee02280310012015c4f2803b2342469c7e1808b096640fa018c04500ae00742008e8b007600c48e791cb23a201847e840459d16019402284ad001203a48d1406580b63a2c01d806523964744158800d20990196745804900b73c0c02d4055a39e0a148e54049801a279408d4031807601241ed8031001a01943718185032e197c321811300f6028402a8717232a0b4403440559fa6141402a406980da128408291da80cb0034024803100ca00fc034807d095a06fa03ec50500fa00bc04f407d8a0a056409e905707824072034c049006200ec256919480cb0124018803b0caa01ec0768065004204bc5f8804080cb00fc05091951f82466c030c50502fd01567e9813d1ef900c6053866300620182024ce8b008b01142569196808b011403291e0808b00ec8eb8285011623ac78190510496010403484830faa) (ReplayFast.packedGroup 6 0xb5000e001400c8003000247dc061912e8003000c00c801300020034086802c800300242648000801300640008003000a00248fe800b07b6003c2c480ed115a22dc890400b80060064000801d003200140008009000647f42c4818f001600448634001800a000425680150006453c0038005095a000c8d791a10096003400b800f005e197c152815d02c616248da4017800e000c00284ad234246bc0258f0328d646d419888e7220d00560018005095a000400a914f001a001c00284ad000646bc8d991a102ba46d42c482a5078a441a00ac003000a000400a8017003645a200ec00b03ad006e003800500020034001905b001247f48fb806d0b120f148904017800a061c00ac0050002000c8bd800500020034001810f20d9000e00b800300ea001c00284ad009620fca35836500a2003c147815d00363f2400a9045090603cc08c91be80370014256815d009651ac1988051001e006c7e7858926c23e8a00dc4ad00960144007801500360074241806d010607ac064401d8122411a00dc4ad009651ac41f8365051e0462001c4ad0006012c7e180150035000e003801f107e51ac1b2828f000a002402e85ab00063f8c08c92068007001c002801d001e007c02e85ab00f212b408780b5013a000c8938021001a3dfa010c005107e51ac1b2828f0012046200fc007003a003c0028009003e02cc865401f803e0274844401f903a05c4895401d80a2015c0598f92802f002c00b8193001d006e087903e802f109c002811500d5003e0028001002e12b40078017022e03b4256800d026e454200bc017021e417400d8007000a030c89b401b9a7a001400e80090035007600284ad003a05748de401d895a0514821401b821e41da00bc0b522ea003408790668027001c25681668023007c7ef4007800a12b400d81070022004c003801700120f74895858f031e4224005801f1f4d006e0068013003a00440038017203e006c06f848300be1b9424b806b01e623ec89484210806138c893401d800a000400880172241004603a8012800f00140008021000a004c01b927705a21d4c009802105a2001400e803724ee03b443c80170046294489c8fa90022006c77e86e50842001a008c021002e00747d49021001a0042011c01703bd008600e9123002f0014073884f00be490c010801700260074011815f247e09c415c82491ad24802011c005006e49dc0108017002600741768023039e082c0124023800a008c009824b039613bc0604023800a00dc93b8021002e004c00e81d10416008c176802585724802011c03724ee004c0e9824b000a1af402f40218042005c3728013095a0f7402e80270e32041c01180250036003480594171efd008e00284ad00ba1c6408380170dca009c0108013001600041ee90c7282e3f7a010c0c30009005e00984ad07ba00b4038807300da041c00b80210046003483140239616001200bc013000a2c2c00b40218a5a001417b819d00be061c0bc80fb028649243c0827100560a7432893c0802f00b403680710026001400e83dd2406432417b81430041004e0028017095a012ca3583310222004c043401780260884002401387ba12b4009804b051e51ac00b801f004603b443c80291f9623e47bd4029800a12b4009804b051e51ac00b8023084e0094035863d090604ac8234023895a2dfc025401980020012008c01d07ba007c0084013895a00748d18005095a136c06181008023423404990f8801f0034083400b81ae001625680a7000a004425680bb01da017438c9161041e003a002c00b00260064002914b0b1606540774019801619341ad803a8017043c009800b00d21e7401881bc801700fc4758d3d0015004e0e4801301da02d40838147001a4072009c09d000b008c002802f008d001600280290026045c07f4005804600640024013802600c400540138046004c0288041002201e406a40138052004c011402980461e740144011803a0044011c10f0092414200bc6510e9a0ae409c94988023005c0198011008600e424e802301ea476a011c0170c9230f402d4017802200e48ca803d239500460218035002e008c373804526724c9c00884a7095e158a008c6e726720a3c41f82c328d60f74026878d0ec212e4008808d07ea052c0bd404d8ed61a7c3674045a8d615dc3b4804d0a3a139c207838900e6013c24b8044809f102c92c80b0808b0a3c41f946b04d20112026c6e70609008e0218017051e51ac01a80ed258a1454011804d0c7a18e437293310842101c20484970a3a1b440f887cc809b008c28a87a502c232a40b28198808b1b3c14a8169019d010e023803907ba010c093879d1fa5010ea35833100a63f0402e88531aa63f4201cc0b3008251ac41f83310496011421380d900ba010c012806b0072245441084630dce120c01f81d300161bc4055404581660104029804d008a3f02026c0b3006700cc020404581660104029883f049607244e3807e807f09a4131903c807b35542648040800f001c0cd402b800e04d2013c00702f90096003816a8043001c0ab401f800e30fa00dc0070291006600381b0802b001c02c4011800e0042007c00d20a5002e003800f23be002c00e91e7223e043c82c803d008201c424e87ad24920a740ad91f2801f001c007800b07ba02cc00c8026801f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41264 : (runProg 6 (evenMask 217) (s41264,get4 s41264 0) p41264).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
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
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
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
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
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
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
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
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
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
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4129 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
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
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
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
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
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
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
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
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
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
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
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
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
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
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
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
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5891 := (m.poolC false [10] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6057 := (m.poolC false [5, 24] [15] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 24] [63] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 51] [15] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 51] [63] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6117 := (m.poolC false [6, 18] [15] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6163 := (m.poolC false [6, 58] [63] 0 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [63] 0 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6325 := (m.poolC false [12, 51] [15] 0 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6327 := (m.poolC false [12, 51] [63] 0 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 40] [63] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6505 := (m.poolC false [24, 40] [15] 0 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6507 := (m.poolC false [24, 40] [63] 0 0 (by decide))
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
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6545 := (m.poolC false [33, 51] [15] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h37 h50 h51 h57 h58 h69 h74 h75 h85 h89 h117 h118 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u37 := posOk (f:=f) (i:=37) ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mpr h37)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u101 := (R u37 Z1871 37)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u55 := (R u119 Z2787 119)
  have u122 := (R u58 Z2946 58)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u33 := (R u49 (R u37 (R u1 Z1678 1) 37) 49)
  have good : Claims4 f s41264 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z3445,Z6873,(R u1 Z13 1)⟩,⟨(R Z986 u81 81),Z4843,(R Z7699 u89 89),(R Z986 u81 81)⟩,⟨Z1765,Z5369,Z1765,Z1765⟩,⟨(R u48 Z2458 48),Z5956,(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨(R Z268 u2 2),Z3645,Z7036,(R Z268 u2 2)⟩,⟨(R u119 (R u85 Z1178 85) 119),Z4959,(R u119 (R u85 Z1178 85) 119),(R u119 (R u85 Z1178 85) 119)⟩,⟨Z1924,Z5473,Z1924,Z1924⟩,⟨Z2670,Z6144,Z2670,Z2670⟩⟩,⟨⟨(R u74 Z489 74),Z3856,(R Z7306 u75 75),(R u74 Z489 74)⟩,⟨(R (R Z1409 u75 75) u89 89),Z5077,(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨Z2138,Z5618,Z2138,Z2138⟩,⟨Z3009,Z6396,Z3009,Z3009⟩⟩,⟨⟨(R u74 Z702 74),Z4397,Z7455,(R u74 Z702 74)⟩,⟨(R u32 Z1578 32),Z5247,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2307,Z5733,Z2307,Z2307⟩,⟨Z3211,Z6721,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3496,(R Z6923 u75 75),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1018,Z4900,Z7757,Z1018⟩,⟨Z1818,Z5391,Z1818,Z1818⟩,⟨(R u112 Z2478 112),Z5996,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z308,Z3680,Z7075,Z308⟩,⟨(R u32 Z1215 32),Z4984,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R Z2002 u55 55),Z5502,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R u118 Z2776 118),(R Z6258 u75 75),(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨Z518,Z3876,(R (R Z7343 u75 75) u89 89),Z518⟩,⟨(R u96 Z1445 96),Z5133,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2201,Z5650,Z2201,Z2201⟩,⟨Z3044,Z6444,Z3044,Z3044⟩⟩,⟨⟨Z748,Z4625,(R Z7512 u89 89),Z748⟩,⟨(R u32 Z1628 32),Z5276,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R Z2343 u101 101),Z5765,(R Z2343 u101 101),(R Z2343 u101 101)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z6764 u75 75),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3536,Z6949,(R (R Z164 u2 2) u3 3)⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z4920,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨Z1846,Z5417,Z1846,Z1846⟩,⟨(R u113 Z2518 113),(R Z6057 u89 89),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z336,Z3760,Z7101,Z336⟩,⟨(R Z1275 u9 9),Z5014,(R Z1275 u9 9),(R Z1275 u9 9)⟩,⟨(R u48 Z2047 48),Z5543,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u119 Z2830 119),Z6314,(R u119 Z2830 119),(R u119 Z2830 119)⟩⟩,⟨⟨Z611,Z4017,(R Z7381 u75 75),Z611⟩,⟨(R Z1490 u21 21),Z5158,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨Z2236,Z5671,Z2236,Z2236⟩,⟨(R Z3099 u122 122),(R Z6532 u89 89),(R Z3099 u122 122),(R Z3099 u122 122)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4738,Z7550,(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1647 96),Z5317,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2376 112),Z5813,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3333,Z6793,Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z190,Z3613,(R Z6986 u89 89),Z190⟩,⟨(R u85 Z1127 85),Z4940,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z1870,Z5447,Z1870,Z1870⟩,⟨(R u113 Z2616 113),(R Z6108 u75 75),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z377,Z3823,Z7143,Z377⟩,⟨Z1362,Z5056,Z1362,Z1362⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z5595,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R u119 Z2872 119),(R Z6359 u89 89),(R u119 Z2872 119),(R u119 Z2872 119)⟩⟩,⟨⟨Z648,Z4148,Z7416,Z648⟩,⟨(R u32 Z1535 32),Z5191,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2261 48),Z5704,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3135,Z6576,Z3135,Z3135⟩⟩,⟨⟨(R Z933 u81 81),Z4769,Z7598,(R Z933 u81 81)⟩,⟨Z1723,Z5346,Z1723,Z1723⟩,⟨(R u48 Z2408 48),Z5862,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3392,(R Z6830 u89 89),Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3452,Z6888,(R u65 Z23 65)⟩,⟨Z992,Z4851,(R Z7716 u89 89),Z992⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5373,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2464 48),(R Z5968 u75 75),(R u48 Z2464 48),(R u48 Z2464 48)⟩⟩,⟨⟨Z287,Z3653,(R (R Z7057 u75 75) u89 89),Z287⟩,⟨(R u119 (R u85 Z1187 85) 119),Z4967,(R u119 (R u85 Z1187 85) 119),(R u119 (R u85 Z1187 85) 119)⟩,⟨Z1963,Z5478,Z1963,Z1963⟩,⟨Z2674,Z6163,Z2674,Z2674⟩⟩,⟨⟨(R u74 Z499 74),Z3860,(R Z7311 u75 75),(R u74 Z499 74)⟩,⟨Z1413,Z5090,Z1413,Z1413⟩,⟨(R u58 Z2153 58),Z5625,(R u58 Z2153 58),(R u58 Z2153 58)⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z6406 u89 89),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R u74 Z715 74),Z4509,Z7472,(R u74 Z715 74)⟩,⟨(R u32 Z1582 32),Z5253,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u37 Z2312 37),Z5743,(R u37 Z2312 37),(R u37 Z2312 37)⟩,⟨(R Z3236 u55 55),Z6730,(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3503,(R Z6931 u75 75),(R u65 Z117 65)⟩,⟨Z1023,Z4905,Z7780,Z1023⟩,⟨Z1824,Z5397,Z1824,Z1824⟩,⟨(R u112 Z2482 112),Z6006,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z315,Z3701,Z7082,Z315⟩,⟨(R u32 Z1221 32),Z4993,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u119 Z2020 119),Z5507,(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨(R u118 Z2780 118),(R Z6270 u75 75),(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z3880,(R (R Z7351 u75 75) u89 89),(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1452 96),Z5137,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2206,Z5654,Z2206,Z2206⟩,⟨Z3048,(R Z6498 u89 89),Z3048,Z3048⟩⟩,⟨⟨(R Z772 u75 75),Z4689,(R Z7520 u89 89),(R Z772 u75 75)⟩,⟨(R u32 Z1633 32),Z5280,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R Z2347 u101 101),Z5778,(R Z2347 u101 101),(R Z2347 u101 101)⟩,⟨Z3317,(R Z6770 u75 75),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z174,Z3553,Z6957,Z174⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z4925,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨Z1851,Z5423,Z1851,Z1851⟩,⟨(R u113 Z2552 113),Z6066,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z347 u69 69),Z3764,(R Z7119 u89 89),(R Z347 u69 69)⟩,⟨Z1307,Z5022,Z1307,Z1307⟩,⟨(R u112 Z2061 112),Z5559,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u119 (R Z2834 u117 117) 119),Z6325,(R u119 (R Z2834 u117 117) 119),(R u119 (R Z2834 u117 117) 119)⟩⟩,⟨⟨Z621,Z4056,(R Z7397 u75 75),Z621⟩,⟨(R u85 Z1507 85),Z5167,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R Z2240 u75 75),Z5682,(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨(R Z3104 u122 122),Z6536,(R Z3104 u122 122),(R Z3104 u122 122)⟩⟩,⟨⟨Z883,Z4744,Z7566,Z883⟩,⟨(R u96 Z1651 96),Z5321,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2386 112),Z5831,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3341,Z6799,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3617,Z6994,(R u1 Z195 1)⟩,⟨(R u118 (R u85 Z1131 85) 118),Z4945,(R u118 (R u85 Z1131 85) 118),(R u118 (R u85 Z1131 85) 118)⟩,⟨(R u37 Z1879 37),Z5454,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2646,Z6115,Z2646,Z2646⟩⟩,⟨⟨Z383,Z3829,Z7157,Z383⟩,⟨Z1371,Z5060,Z1371,Z1371⟩,⟨Z2112,Z5600,Z2112,Z2112⟩,⟨(R (R Z2942 u89 89) u122 122),Z6363,(R (R Z2942 u89 89) u122 122),(R (R Z2942 u89 89) u122 122)⟩⟩,⟨⟨Z660,Z4212,(R Z7434 u89 89),Z660⟩,⟨(R u96 Z1549 96),Z5198,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2275 112),Z5712,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3147,Z6596,Z3147,Z3147⟩⟩,⟨⟨(R Z958 u51 51),Z4778,Z7612,(R Z958 u51 51)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5351,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2428 112),Z5866,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3399,(R Z6838 u89 89),Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3458,Z6894,(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨Z998,Z4861,(R Z7732 u89 89),Z998⟩,⟨Z1798,Z5377,Z1798,Z1798⟩,⟨(R u48 Z2469 48),Z5976,(R u48 Z2469 48),(R u48 Z2469 48)⟩⟩,⟨⟨(R Z294 u69 69),Z3661,(R Z7062 u75 75),(R Z294 u69 69)⟩,⟨Z1191,Z4971,Z1191,Z1191⟩,⟨(R u118 Z1969 118),Z5487,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨Z2678,(R Z6238 u75 75),Z2678,Z2678⟩⟩,⟨⟨(R u74 Z504 74),Z3866,(R Z7319 u75 75),(R u74 Z504 74)⟩,⟨(R u32 Z1424 32),Z5104,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2167,Z5637,Z2167,Z2167⟩,⟨Z3029,Z6412,Z3029,Z3029⟩⟩,⟨⟨Z736,Z4572,Z7488,Z736⟩,⟨(R u96 Z1602 96),Z5260,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2327,Z5747,Z2327,Z2327⟩,⟨(R u119 Z3254 119),Z6735,(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3512,Z6936,(R u65 Z130 65)⟩,⟨Z1035,Z4909,Z7796,Z1035⟩,⟨Z1830,Z5407,Z1830,Z1830⟩,⟨(R u112 Z2487 112),Z6026,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨(R Z322 u3 3),Z3708,Z7088,(R Z322 u3 3)⟩,⟨(R u96 Z1236 96),Z4997,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R Z2025 u101 101),Z5513,(R Z2025 u101 101),(R Z2025 u101 101)⟩,⟨(R u118 (R Z2784 u117 117) 118),(R Z6290 u75 75),(R u118 (R Z2784 u117 117) 118),(R u118 (R Z2784 u117 117) 118)⟩⟩,⟨⟨Z565,Z3884,(R Z7356 u75 75),Z565⟩,⟨Z1466,Z5141,Z1466,Z1466⟩,⟨Z2214,Z5661,Z2214,Z2214⟩,⟨Z3052,(R Z6507 u89 89),Z3052,Z3052⟩⟩,⟨⟨Z777,Z4720,Z7525,Z777⟩,⟨(R u32 Z1638 32),Z5303,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2352 48),Z5785,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3321,Z6780,Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z180,Z3560,Z6962,Z180⟩,⟨(R (R Z1117 u21 21) u54 54),Z4931,(R (R Z1117 u21 21) u54 54),(R (R Z1117 u21 21) u54 54)⟩,⟨Z1856,Z5434,Z1856,Z1856⟩,⟨(R u119 (R u113 Z2602 113) 119),Z6078,(R u119 (R u113 Z2602 113) 119),(R u119 (R u113 Z2602 113) 119)⟩⟩,⟨⟨(R Z352 u69 69),Z3771,(R Z7127 u89 89),(R Z352 u69 69)⟩,⟨(R u58 Z1316 58),Z5035,(R u58 Z1316 58),(R u58 Z1316 58)⟩,⟨(R u112 Z2070 112),Z5571,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u119 (R Z2839 u117 117) 119),Z6342,(R u119 (R Z2839 u117 117) 119),(R u119 (R Z2839 u117 117) 119)⟩⟩,⟨⟨Z633,Z4089,Z7402,Z633⟩,⟨(R u32 Z1521 32),Z5178,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2247 48),Z5693,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3115,Z6546,Z3115,Z3115⟩⟩,⟨⟨(R (R Z907 u2 2) u50 50),Z4748,(R Z7582 u89 89),(R (R Z907 u2 2) u50 50)⟩,⟨(R u96 Z1655 96),Z5331,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2390 112),Z5837,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3359,(R Z6807 u89 89),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3632,Z7002,(R u37 (R u1 Z207 1) 37)⟩,⟨Z1148,Z4951,Z1148,Z1148⟩,⟨(R u37 Z1886 37),Z5459,(R u37 Z1886 37),(R u37 Z1886 37)⟩,⟨(R (R Z2650 u50 50) u51 51),Z6120,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩⟩,⟨⟨Z403,Z3842,(R Z7293 u75 75),Z403⟩,⟨Z1376,Z5064,Z1376,Z1376⟩,⟨Z2122,Z5607,Z2122,Z2122⟩,⟨(R u58 Z2965 58),Z6373,(R u58 Z2965 58),(R u58 Z2965 58)⟩⟩,⟨⟨(R Z668 u69 69),Z4228,(R Z7442 u89 89),(R Z668 u69 69)⟩,⟨(R u96 Z1559 96),Z5210,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2285 112),Z5716,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R Z3156 u117 117),Z6652,(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨Z967,Z4794,Z7622,Z967⟩,⟨Z1752,Z5355,Z1752,Z1752⟩,⟨(R u112 Z2432 112),Z5870,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3430,Z6849,Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3488,(R Z6917 u75 75),(R u65 Z65 65)⟩,⟨Z1014,Z4878,Z7740,Z1014⟩,⟨Z1812,Z5383,Z1812,Z1812⟩,⟨(R u112 Z2474 112),(R Z5986 u89 89),(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨(R Z298 u69 69),Z3668,Z7069,(R Z298 u69 69)⟩,⟨(R u32 Z1206 32),Z4980,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u37 Z1978 37),Z5494,(R u37 Z1978 37),(R u37 Z1978 37)⟩,⟨(R u118 Z2771 118),(R (R Z6250 u75 75) u89 89),(R u118 Z2771 118),(R u118 Z2771 118)⟩⟩,⟨⟨(R u74 Z508 74),Z3871,(R Z7325 u75 75),(R u74 Z508 74)⟩,⟨(R u32 Z1431 32),Z5122,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u74 Z2180 74),Z5646,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z3034,Z6425,Z3034,Z3034⟩⟩,⟨⟨Z741,Z4600,Z7494,Z741⟩,⟨(R u96 Z1606 96),Z5265,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2334,Z5752,Z2334,Z2334⟩,⟨(R u48 (R u32 Z3274 32) 48),Z6741,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨Z159,Z3530,Z6944,Z159⟩,⟨Z1039,Z4913,Z7842,Z1039⟩,⟨Z1840,Z5413,Z1840,Z1840⟩,⟨(R u113 Z2508 113),Z6042,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z332,Z3724,(R Z7096 u89 89),Z332⟩,⟨(R u96 Z1244 96),Z5007,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2039 48),Z5534,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u119 Z2820 119),Z6300,(R u119 Z2820 119),(R u119 Z2820 119)⟩⟩,⟨⟨(R Z588 u10 10),Z3981,(R Z7364 u75 75),(R Z588 u10 10)⟩,⟨Z1478,Z5146,Z1478,Z1478⟩,⟨Z2226,Z5666,Z2226,Z2226⟩,⟨Z3077,(R Z6525 u89 89),Z3077,Z3077⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4733,Z7533,(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1643 96),Z5309,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2362 48),Z5791,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3326,Z6786,Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z186,Z3591,Z6970,Z186⟩,⟨(R u85 Z1122 85),Z4935,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z1864,Z5442,Z1864,Z1864⟩,⟨(R u119 (R u113 Z2612 113) 119),Z6096,(R u119 (R u113 Z2612 113) 119),(R u119 (R u113 Z2612 113) 119)⟩⟩,⟨⟨Z359,Z3794,Z7135,Z359⟩,⟨(R u74 Z1347 74),Z5048,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u112 Z2076 112),Z5588,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z2866 u54 54),Z6350,(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨(R Z640 u9 9),Z4120,Z7410,(R Z640 u9 9)⟩,⟨(R u32 Z1531 32),Z5186,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2254 48),Z5699,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R Z3130 u57 57),Z6566,(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z927,Z4756,Z7590,Z927⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5342,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2404 48),Z5851,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3382,Z6812,Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z261,Z3639,Z7016,Z261⟩,⟨(R (R Z1172 u21 21) u55 55),Z4955,(R (R Z1172 u21 21) u55 55),(R (R Z1172 u21 21) u55 55)⟩,⟨(R u37 (R Z1893 u33 33) 37),Z5466,(R u37 (R Z1893 u33 33) 37),(R u37 (R Z1893 u33 33) 37)⟩,⟨Z2665,Z6132,Z2665,Z2665⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z3850,(R Z7298 u75 75),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1395,Z5069,Z1395,Z1395⟩,⟨Z2133,Z5611,Z2133,Z2133⟩,⟨(R u58 (R (R Z2971 u50 50) u57 57) 58),Z6377,(R u58 (R (R Z2971 u50 50) u57 57) 58),(R u58 (R (R Z2971 u50 50) u57 57) 58)⟩⟩,⟨⟨Z679,Z4252,Z7447,Z679⟩,⟨(R u32 Z1573 32),Z5224,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u37 Z2300 37),Z5724,(R u37 Z2300 37),(R u37 Z2300 37)⟩,⟨(R u58 Z3165 58),Z6713,(R u58 Z3165 58),(R u58 Z3165 58)⟩⟩,⟨⟨Z980,Z4833,(R Z7691 u89 89),Z980⟩,⟨Z1760,Z5360,Z1760,Z1760⟩,⟨(R u112 Z2436 112),(R Z5891 u75 75),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3436,Z6863,Z3436,Z3436⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33),Z3446,Z6883,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33)⟩,⟨(R Z988 u81 81),Z4844,(R Z7703 u89 89),(R Z988 u81 81)⟩,⟨Z1770,Z5370,Z1770,Z1770⟩,⟨(R u48 Z2460 48),Z5958,(R u48 Z2460 48),(R u48 Z2460 48)⟩⟩,⟨⟨(R Z270 u2 2),Z3647,(R Z7053 u75 75),(R Z270 u2 2)⟩,⟨(R u119 Z1181 119),Z4960,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R u37 Z1931 37),Z5474,(R u37 Z1931 37),(R u37 Z1931 37)⟩,⟨Z2671,Z6146,Z2671,Z2671⟩⟩,⟨⟨(R u74 Z491 74),Z3857,(R Z7307 u75 75),(R u74 Z491 74)⟩,⟨(R (R Z1410 u75 75) u89 89),Z5079,(R (R Z1410 u75 75) u89 89),(R (R Z1410 u75 75) u89 89)⟩,⟨(R u58 Z2142 58),Z5619,(R u58 Z2142 58),(R u58 Z2142 58)⟩,⟨Z3018,Z6397,Z3018,Z3018⟩⟩,⟨⟨(R u74 Z703 74),Z4452,Z7459,(R u74 Z703 74)⟩,⟨(R u32 Z1579 32),Z5249,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u37 Z2309 37),Z5737,(R u37 Z2309 37),(R u37 Z2309 37)⟩,⟨Z3223,Z6722,Z3223,Z3223⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3498,(R Z6925 u75 75),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1019,Z4902,Z7758,Z1019⟩,⟨Z1820,Z5393,Z1820,Z1820⟩,⟨(R u112 Z2479 112),Z6002,(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z309,Z3684,Z7076,Z309⟩,⟨(R u32 Z1216 32),Z4985,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u119 Z2009 119),Z5504,(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨(R u118 Z2777 118),(R Z6260 u75 75),(R u118 Z2777 118),(R u118 Z2777 118)⟩⟩,⟨⟨Z519,Z3877,(R (R Z7344 u75 75) u89 89),Z519⟩,⟨(R u96 Z1446 96),Z5134,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2203,Z5651,Z2203,Z2203⟩,⟨Z3045,Z6446,Z3045,Z3045⟩⟩,⟨⟨Z749,Z4652,(R Z7513 u89 89),Z749⟩,⟨(R u32 Z1629 32),Z5277,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2344,Z5767,Z2344,Z2344⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z6765 u75 75),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3539,Z6950,(R (R Z165 u2 2) u3 3)⟩,⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z4921,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨Z1847,Z5418,Z1847,Z1847⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u117 117),(R Z6058 u89 89),(R (R u113 (R Z2521 u81 81) 113) u117 117),(R (R u113 (R Z2521 u81 81) 113) u117 117)⟩⟩,⟨⟨Z343,Z3761,Z7105,Z343⟩,⟨(R (R Z1278 u9 9) u57 57),Z5015,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨(R u48 Z2048 48),Z5544,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u119 Z2831 119),Z6316,(R u119 Z2831 119),(R u119 Z2831 119)⟩⟩,⟨⟨(R Z616 u75 75),Z4025,(R Z7382 u75 75),(R Z616 u75 75)⟩,⟨(R u85 Z1500 85),Z5160,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨(R Z2237 u75 75),Z5675,(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨(R Z3100 u122 122),Z6533,(R Z3100 u122 122),(R Z3100 u122 122)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4740,Z7551,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u96 Z1648 96),Z5318,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2377 112),Z5815,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3335,(R Z6795 u89 89),Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z191,Z3614,(R Z6990 u89 89),Z191⟩,⟨(R u118 (R u85 Z1128 85) 118),Z4942,(R u118 (R u85 Z1128 85) 118),(R u118 (R u85 Z1128 85) 118)⟩,⟨(R u37 Z1873 37),Z5449,(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨(R u113 Z2617 113),Z6110,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z378,Z3826,Z7144,Z378⟩,⟨Z1364,Z5057,Z1364,Z1364⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z5597,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R u113 Z2930 113),(R Z6360 u89 89),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z650,Z4153,Z7417,Z650⟩,⟨(R u96 Z1546 96),Z5192,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2269 112),Z5706,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3137,Z6578,Z3137,Z3137⟩⟩,⟨⟨(R Z934 u81 81),Z4772,Z7599,(R Z934 u81 81)⟩,⟨(R (R Z1733 u33 33) u50 50),Z5347,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2409 48),Z5863,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3394,(R Z6832 u89 89),Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3454,(R Z6890 u89 89),(R u65 Z25 65)⟩,⟨Z993,Z4854,(R Z7717 u89 89),Z993⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5374,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2465 48),Z5970,(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨Z288,Z3654,(R Z7058 u75 75),Z288⟩,⟨(R u85 Z1188 85),Z4968,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u118 Z1966 118),Z5480,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨Z2675,Z6164,Z2675,Z2675⟩⟩,⟨⟨(R u74 Z500 74),Z3861,(R Z7313 u75 75),(R u74 Z500 74)⟩,⟨(R u32 Z1414 32),Z5091,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R Z2158 u10 10),Z5627,(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z6408 u89 89),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z721,Z4512,Z7473,Z721⟩,⟨(R u96 Z1599 96),Z5255,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u37 Z2313 37),Z5744,(R u37 Z2313 37),(R u37 Z2313 37)⟩,⟨(R u119 Z3248 119),(R Z6732 u75 75),(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3505,Z6932,(R u65 Z118 65)⟩,⟨Z1024,Z4906,Z7781,Z1024⟩,⟨Z1825,Z5398,Z1825,Z1825⟩,⟨(R u112 Z2483 112),Z6008,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z316,Z3703,(R Z7084 u89 89),Z316⟩,⟨(R u96 Z1229 96),Z4994,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2021,Z5508,Z2021,Z2021⟩,⟨(R u118 (R Z2781 u117 117) 118),(R Z6272 u75 75),(R u118 (R Z2781 u117 117) 118),(R u118 (R Z2781 u117 117) 118)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z3881,(R (R Z7352 u75 75) u89 89),(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1456 96),Z5138,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2208,Z5656,Z2208,Z2208⟩,⟨Z3049,(R Z6500 u89 89),Z3049,Z3049⟩⟩,⟨⟨(R Z773 u75 75),Z4692,(R Z7521 u89 89),(R Z773 u75 75)⟩,⟨(R u32 Z1634 32),Z5287,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u48 Z2349 48),Z5781,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3318,(R Z6773 u75 75),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z175,Z3555,Z6958,Z175⟩,⟨Z1095,Z4926,Z1095,Z1095⟩,⟨Z1852,Z5424,Z1852,Z1852⟩,⟨(R u118 (R u113 Z2554 113) 118),Z6074,(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩⟩,⟨⟨(R Z348 u69 69),Z3765,(R Z7121 u89 89),(R Z348 u69 69)⟩,⟨(R u58 Z1311 58),Z5023,(R u58 Z1311 58),(R u58 Z1311 58)⟩,⟨(R u112 Z2064 112),Z5561,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u119 (R Z2835 u117 117) 119),Z6326,(R u119 (R Z2835 u117 117) 119),(R u119 (R Z2835 u117 117) 119)⟩⟩,⟨⟨Z622,Z4065,Z7398,Z622⟩,⟨(R u85 Z1512 85),Z5171,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨(R Z2241 u75 75),Z5683,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3105,Z6542,Z3105,Z3105⟩⟩,⟨⟨Z894,Z4745,(R Z7578 u89 89),Z894⟩,⟨(R u96 Z1652 96),Z5322,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2387 112),Z5832,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3351,Z6800,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3618,Z6995,(R u1 Z199 1)⟩,⟨(R u118 Z1134 118),Z4946,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R u37 Z1880 37),Z5455,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2647,Z6116,Z2647,Z2647⟩⟩,⟨⟨Z391,Z3830,Z7161,Z391⟩,⟨Z1373,Z5061,Z1373,Z1373⟩,⟨Z2115,Z5601,Z2115,Z2115⟩,⟨(R u58 Z2958 58),Z6364,(R u58 Z2958 58),(R u58 Z2958 58)⟩⟩,⟨⟨Z663,Z4213,(R Z7435 u89 89),Z663⟩,⟨(R u96 Z1556 96),Z5199,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2279 112),Z5713,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R Z3152 u117 117),Z6632,(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z4779,Z7616,(R (R Z959 u3 3) u51 51)⟩,⟨Z1749,Z5352,Z1749,Z1749⟩,⟨(R u112 Z2429 112),Z5867,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3424,Z6842,Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3460,Z6895,(R u65 Z62 65)⟩,⟨Z999,Z4867,Z7734,Z999⟩,⟨Z1799,Z5379,Z1799,Z1799⟩,⟨(R u48 Z2471 48),Z5977,(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨(R Z295 u69 69),Z3663,(R Z7066 u75 75),(R Z295 u69 69)⟩,⟨(R u119 Z1192 119),Z4972,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨(R u118 Z1970 118),Z5488,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨Z2679,(R Z6240 u75 75),Z2679,Z2679⟩⟩,⟨⟨(R u74 Z505 74),Z3868,(R (R Z7321 u75 75) u89 89),(R u74 Z505 74)⟩,⟨(R u32 Z1425 32),Z5108,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u74 Z2169 74),Z5638,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z3030,Z6414,Z3030,Z3030⟩⟩,⟨⟨Z737,Z4577,(R Z7490 u89 89),Z737⟩,⟨(R u96 Z1603 96),Z5262,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2328,Z5748,Z2328,Z2328⟩,⟨(R u119 Z3255 119),(R Z6737 u89 89),(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩⟩,⟨⟨⟨(R Z139 u75 75),Z3514,Z6937,(R Z139 u75 75)⟩,⟨Z1036,Z4910,Z7821,Z1036⟩,⟨Z1832,Z5409,Z1832,Z1832⟩,⟨(R u49 Z2501 49),Z6030,(R u49 Z2501 49),(R u49 Z2501 49)⟩⟩,⟨⟨(R Z323 u3 3),Z3710,Z7089,(R Z323 u3 3)⟩,⟨(R u96 Z1238 96),Z5001,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2032 48),Z5514,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u118 (R Z2785 u117 117) 118),Z6293,(R u118 (R Z2785 u117 117) 118),(R u118 (R Z2785 u117 117) 118)⟩⟩,⟨⟨Z574,Z3885,(R Z7360 u75 75),Z574⟩,⟨Z1472,Z5143,Z1472,Z1472⟩,⟨Z2217,Z5662,Z2217,Z2217⟩,⟨(R u58 Z3054 58),(R Z6508 u89 89),(R u58 Z3054 58),(R u58 Z3054 58)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4728,Z7529,(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1639 32),Z5304,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u48 Z2359 48),Z5786,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3322,(R Z6782 u89 89),Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z183,Z3561,Z6964,Z183⟩,⟨(R (R Z1119 u21 21) u54 54),Z4932,(R (R Z1119 u21 21) u54 54),(R (R Z1119 u21 21) u54 54)⟩,⟨Z1857,Z5435,Z1857,Z1857⟩,⟨(R u113 Z2603 113),Z6079,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z353,Z3773,Z7128,Z353⟩,⟨(R u58 Z1322 58),Z5041,(R u58 Z1322 58),(R u58 Z1322 58)⟩,⟨(R u112 Z2071 112),Z5583,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2840,Z6344,Z2840,Z2840⟩⟩,⟨⟨Z634,Z4096,Z7404,Z634⟩,⟨(R u32 Z1522 32),Z5183,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2248 48),Z5694,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3120,Z6548,Z3120,Z3120⟩⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z4749,(R Z7586 u89 89),(R (R Z908 u2 2) u50 50)⟩,⟨(R u96 Z1656 96),Z5332,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2401,Z5842,Z2401,Z2401⟩,⟨Z3372,Z6808,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3633,Z7003,(R u37 (R u1 Z212 1) 37)⟩,⟨Z1154,Z4952,Z1154,Z1154⟩,⟨(R u37 Z1887 37),Z5463,(R u37 Z1887 37),(R u37 Z1887 37)⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z6126 u89 89),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z404,Z3847,(R Z7294 u75 75),Z404⟩,⟨Z1378,Z5065,Z1378,Z1378⟩,⟨Z2125,Z5608,Z2125,Z2125⟩,⟨(R u58 (R (R Z2967 u50 50) u57 57) 58),Z6374,(R u58 (R (R Z2967 u50 50) u57 57) 58),(R u58 (R (R Z2967 u50 50) u57 57) 58)⟩⟩,⟨⟨(R Z669 u69 69),Z4229,(R Z7443 u89 89),(R Z669 u69 69)⟩,⟨(R u96 Z1560 96),Z5211,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2286 112),Z5718,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R Z3157 u117 117),Z6668,(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨Z968,Z4803,Z7632,Z968⟩,⟨Z1756,Z5356,Z1756,Z1756⟩,⟨(R u112 Z2433 112),Z5871,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3432,Z6850,Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3489,(R Z6918 u75 75),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1015,Z4882,Z7748,Z1015⟩,⟨Z1814,Z5384,Z1814,Z1814⟩,⟨(R u112 Z2475 112),Z5990,(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z300,Z3670,(R Z7071 u89 89),Z300⟩,⟨(R u32 Z1209 32),Z4981,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u37 Z1988 37),Z5498,(R u37 Z1988 37),(R u37 Z1988 37)⟩,⟨(R u118 Z2773 118),(R (R Z6252 u75 75) u89 89),(R u118 Z2773 118),(R u118 Z2773 118)⟩⟩,⟨⟨(R u74 Z509 74),Z3873,(R Z7326 u75 75),(R u74 Z509 74)⟩,⟨(R u32 Z1432 32),Z5127,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R Z2183 u122 122),Z5647,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z3035,Z6426,Z3035,Z3035⟩⟩,⟨⟨Z742,Z4604,Z7495,Z742⟩,⟨(R u96 Z1607 96),Z5266,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2337,Z5754,Z2337,Z2337⟩,⟨(R u48 (R u32 Z3280 32) 48),Z6742,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨Z160,Z3531,Z6945,Z160⟩,⟨Z1040,Z4915,Z1040,Z1040⟩,⟨Z1843,Z5414,Z1843,Z1843⟩,⟨(R u113 Z2509 113),Z6046,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z333,Z3756,Z7097,Z333⟩,⟨(R u96 Z1245 96),Z5011,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2041 48),Z5535,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u119 Z2821 119),(R Z6306 u89 89),(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨Z590,Z3984,(R Z7368 u75 75),Z590⟩,⟨Z1482,Z5147,Z1482,Z1482⟩,⟨Z2227,Z5667,Z2227,Z2227⟩,⟨Z3086,(R Z6526 u89 89),Z3086,Z3086⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4734,Z7537,(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1644 96),Z5310,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2363 48),Z5797,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3327,Z6787,Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z187,Z3594,(R Z6982 u89 89),Z187⟩,⟨(R u85 Z1124 85),Z4937,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z1865,Z5443,Z1865,Z1865⟩,⟨(R u119 (R u113 Z2613 113) 119),Z6098,(R u119 (R u113 Z2613 113) 119),(R u119 (R u113 Z2613 113) 119)⟩⟩,⟨⟨Z365,Z3797,Z7136,Z365⟩,⟨(R u74 Z1350 74),Z5052,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2083,Z5589,Z2083,Z2083⟩,⟨(R u119 (R u118 Z2867 118) 119),Z6352,(R u119 (R u118 Z2867 118) 119),(R u119 (R u118 Z2867 118) 119)⟩⟩,⟨⟨(R Z643 u9 9),Z4124,(R Z7412 u89 89),(R Z643 u9 9)⟩,⟨(R u32 Z1532 32),Z5188,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2255 48),Z5700,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R Z3131 u57 57),Z6568,(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨(R Z930 u81 81),Z4757,Z7591,(R Z930 u81 81)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5343,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2405 48),Z5852,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3384,Z6816,Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z262,Z3641,Z7020,Z262⟩,⟨(R Z1173 u55 55),Z4956,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R u37 (R Z1894 u33 33) 37),Z5467,(R u37 (R Z1894 u33 33) 37),(R u37 (R Z1894 u33 33) 37)⟩,⟨Z2666,Z6134,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z450 65),Z3852,(R Z7300 u75 75),(R u65 Z450 65)⟩,⟨Z1404,Z5070,Z1404,Z1404⟩,⟨Z2134,Z5614,Z2134,Z2134⟩,⟨Z2999,Z6378,Z2999,Z2999⟩⟩,⟨⟨(R Z692 u10 10),Z4296,Z7451,(R Z692 u10 10)⟩,⟨(R u32 Z1574 32),Z5226,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2302,Z5727,Z2302,Z2302⟩,⟨(R Z3182 u54 54),Z6717,(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨(R Z983 u81 81),Z4838,(R Z7695 u89 89),(R Z983 u81 81)⟩,⟨Z1761,Z5362,Z1761,Z1761⟩,⟨(R u112 Z2437 112),Z5895,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3437,Z6867,Z3437,Z3437⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3447,Z6886,(R u65 Z19 65)⟩,⟨Z989,Z4846,(R Z7704 u89 89),Z989⟩,⟨(R (R Z1787 u3 3) u33 33),Z5371,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u48 Z2461 48),Z5960,(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨(R Z272 u2 2),Z3649,(R Z7054 u75 75),(R Z272 u2 2)⟩,⟨(R u85 Z1185 85),Z4965,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R Z1950 u54 54),Z5475,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨Z2672,Z6148,Z2672,Z2672⟩⟩,⟨⟨(R u74 Z495 74),Z3858,(R (R Z7309 u75 75) u89 89),(R u74 Z495 74)⟩,⟨(R Z1411 u75 75),Z5083,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨(R u58 Z2144 58),Z5620,(R u58 Z2144 58),(R u58 Z2144 58)⟩,⟨(R (R Z3020 u51 51) u57 57),Z6398,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R u74 Z704 74),Z4492,Z7460,(R u74 Z704 74)⟩,⟨(R u32 Z1580 32),Z5250,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u37 Z2310 37),Z5738,(R u37 Z2310 37),(R u37 Z2310 37)⟩,⟨Z3234,Z6724,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3500,(R Z6926 u75 75),(R u65 Z71 65)⟩,⟨Z1021,Z4903,Z7768,Z1021⟩,⟨Z1821,Z5394,Z1821,Z1821⟩,⟨(R u112 Z2480 112),Z6004,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z310,Z3697,Z7080,Z310⟩,⟨(R u32 Z1218 32),Z4990,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2010,Z5505,Z2010,Z2010⟩,⟨(R u118 Z2778 118),(R Z6266 u75 75),(R u118 Z2778 118),(R u118 Z2778 118)⟩⟩,⟨⟨Z522,Z3878,(R (R Z7346 u75 75) u89 89),Z522⟩,⟨(R u96 Z1450 96),Z5135,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2204,Z5652,Z2204,Z2204⟩,⟨Z3046,Z6448,Z3046,Z3046⟩⟩,⟨⟨Z765,Z4672,(R Z7515 u89 89),Z765⟩,⟨(R u32 Z1630 32),Z5278,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R Z2345 u101 101),Z5771,(R Z2345 u101 101),(R Z2345 u101 101)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z6766 u75 75),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨Z172,Z3540,Z6952,Z172⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z4922,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨Z1848,Z5421,Z1848,Z1848⟩,⟨(R u118 (R u113 Z2549 113) 118),(R Z6059 u89 89),(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩⟩,⟨⟨Z344,Z3762,Z7106,Z344⟩,⟨(R (R Z1279 u9 9) u57 57),Z5016,(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨(R u48 Z2050 48),Z5550,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u119 Z2832 119),Z6322,(R u119 Z2832 119),(R u119 Z2832 119)⟩⟩,⟨⟨Z618,Z4032,(R Z7386 u75 75),Z618⟩,⟨(R u85 Z1501 85),Z5162,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R Z2238 u75 75),Z5679,(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨(R Z3101 u122 122),Z6534,(R Z3101 u122 122),(R Z3101 u122 122)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4741,Z7555,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u96 Z1649 96),Z5319,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2378 112),Z5816,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3337,Z6796,Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z192,Z3615,(R Z6991 u89 89),Z192⟩,⟨(R u85 Z1129 85),Z4943,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u37 Z1874 37),Z5451,(R u37 Z1874 37),(R u37 Z1874 37)⟩,⟨Z2628,Z6113,Z2628,Z2628⟩⟩,⟨⟨Z379,Z3827,Z7152,Z379⟩,⟨Z1368,Z5058,Z1368,Z1368⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z5598,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R u113 Z2933 113),Z6361,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z654,Z4172,Z7421,Z654⟩,⟨(R u96 Z1547 96),Z5196,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2273 112),Z5707,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3138,Z6580,Z3138,Z3138⟩⟩,⟨⟨Z936,Z4773,Z7603,Z936⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5349,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2410 48),Z5864,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3395,(R Z6833 u89 89),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3455,Z6891,(R u65 Z27 65)⟩,⟨Z995,Z4859,(R Z7721 u89 89),Z995⟩,⟨Z1796,Z5375,Z1796,Z1796⟩,⟨(R u48 Z2466 48),Z5973,(R u48 Z2466 48),(R u48 Z2466 48)⟩⟩,⟨⟨Z289,Z3656,(R Z7059 u75 75),Z289⟩,⟨(R u119 (R u85 Z1189 85) 119),Z4969,(R u119 (R u85 Z1189 85) 119),(R u119 (R u85 Z1189 85) 119)⟩,⟨(R u118 Z1967 118),Z5481,(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨Z2676,(R Z6234 u75 75),Z2676,Z2676⟩⟩,⟨⟨(R u74 Z501 74),Z3862,(R Z7314 u75 75),(R u74 Z501 74)⟩,⟨(R u32 Z1418 32),Z5097,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2164,Z5631,Z2164,Z2164⟩,⟨Z3026,Z6409,Z3026,Z3026⟩⟩,⟨⟨Z724,Z4536,Z7477,Z724⟩,⟨(R u96 Z1600 96),Z5258,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2314,Z5745,Z2314,Z2314⟩,⟨(R u119 Z3251 119),Z6733,(R u119 Z3251 119),(R u119 Z3251 119)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3506,Z6933,(R u65 Z126 65)⟩,⟨Z1025,Z4907,Z7785,Z1025⟩,⟨Z1826,Z5402,Z1826,Z1826⟩,⟨(R u112 Z2484 112),Z6022,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z320,Z3704,Z7085,Z320⟩,⟨(R u96 Z1232 96),Z4995,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u119 Z2022 119),Z5511,(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨(R u118 (R Z2782 u117 117) 118),(R Z6286 u75 75),(R u118 (R Z2782 u117 117) 118),(R u118 (R Z2782 u117 117) 118)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z3882,(R Z7353 u75 75),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1457 96),Z5139,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2209,Z5657,Z2209,Z2209⟩,⟨Z3050,(R Z6505 u89 89),Z3050,Z3050⟩⟩,⟨⟨Z774,Z4704,Z7522,Z774⟩,⟨(R u32 Z1636 32),Z5293,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2350 48),Z5782,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3319,(R Z6778 u75 75),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z176,Z3557,(R Z6960 u89 89),Z176⟩,⟨Z1107,Z4927,Z1107,Z1107⟩,⟨Z1853,Z5430,Z1853,Z1853⟩,⟨(R u118 (R u113 Z2555 113) 118),Z6076,(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩⟩,⟨⟨(R Z349 u69 69),Z3767,(R Z7122 u89 89),(R Z349 u69 69)⟩,⟨Z1312,Z5028,Z1312,Z1312⟩,⟨(R u112 Z2065 112),Z5565,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u119 (R Z2836 u117 117) 119),Z6327,(R u119 (R Z2836 u117 117) 119),(R u119 (R Z2836 u117 117) 119)⟩⟩,⟨⟨Z628,Z4084,(R Z7400 u89 89),Z628⟩,⟨(R Z1515 u89 89),Z5173,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨Z2242,Z5684,Z2242,Z2242⟩,⟨Z3108,Z6543,Z3108,Z3108⟩⟩,⟨⟨(R Z905 u50 50),Z4746,(R Z7579 u89 89),(R Z905 u50 50)⟩,⟨(R u96 Z1653 96),Z5325,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2388 112),Z5834,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3352,Z6804,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3619,Z6999,(R u37 (R u1 Z201 1) 37)⟩,⟨(R u118 Z1137 118),Z4947,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R u37 Z1881 37),Z5456,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2648,Z6117,Z2648,Z2648⟩⟩,⟨⟨Z398,Z3831,Z7162,Z398⟩,⟨Z1374,Z5062,Z1374,Z1374⟩,⟨Z2116,Z5602,Z2116,Z2116⟩,⟨(R u58 Z2959 58),Z6365,(R u58 Z2959 58),(R u58 Z2959 58)⟩⟩,⟨⟨(R Z665 u69 69),Z4216,(R Z7437 u89 89),(R Z665 u69 69)⟩,⟨(R u96 Z1557 96),Z5202,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2280 112),Z5714,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R Z3153 u117 117),Z6646,(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z4787,Z7617,(R (R Z960 u3 3) u51 51)⟩,⟨Z1750,Z5353,Z1750,Z1750⟩,⟨(R u112 Z2430 112),Z5868,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3427,Z6846,Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3465,Z6899,(R u74 (R u65 Z63 65) 74)⟩,⟨Z1005,Z4869,Z7735,Z1005⟩,⟨Z1800,Z5381,Z1800,Z1800⟩,⟨(R u112 Z2472 112),Z5978,(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨(R Z296 u69 69),Z3665,(R Z7067 u75 75),(R Z296 u69 69)⟩,⟨(R u119 Z1193 119),Z4978,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R Z1972 u101 101),Z5489,(R Z1972 u101 101),(R Z1972 u101 101)⟩,⟨Z2680,(R Z6242 u75 75),Z2680,Z2680⟩⟩,⟨⟨(R u74 Z506 74),Z3869,(R Z7322 u75 75),(R u74 Z506 74)⟩,⟨(R u32 Z1426 32),Z5110,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u74 Z2171 74),Z5642,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z3031,Z6416,Z3031,Z3031⟩⟩,⟨⟨Z739,Z4588,Z7491,Z739⟩,⟨(R u96 Z1604 96),Z5263,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2331,Z5750,Z2331,Z2331⟩,⟨Z3260,Z6738,Z3260,Z3260⟩⟩⟩,⟨⟨⟨Z141,Z3527,Z6939,Z141⟩,⟨Z1037,Z4911,Z7822,Z1037⟩,⟨Z1834,Z5410,Z1834,Z1834⟩,⟨(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),Z6032,(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57)⟩⟩,⟨⟨(R Z326 u3 3),Z3716,Z7093,(R Z326 u3 3)⟩,⟨(R u96 Z1241 96),Z5004,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2035 48),Z5520,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u119 Z2818 119),Z6294,(R u119 Z2818 119),(R u119 Z2818 119)⟩⟩,⟨⟨(R Z586 u10 10),Z3886,(R Z7361 u75 75),(R Z586 u10 10)⟩,⟨Z1473,Z5144,Z1473,Z1473⟩,⟨Z2218,Z5664,Z2218,Z2218⟩,⟨(R u58 Z3055 58),(R Z6510 u89 89),(R u58 Z3055 58),(R u58 Z3055 58)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4729,Z7530,(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1640 32),Z5305,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2360 48),Z5787,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3323,Z6783,Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z184,Z3564,Z6965,Z184⟩,⟨(R (R Z1120 u21 21) u54 54),Z4933,(R (R Z1120 u21 21) u54 54),(R (R Z1120 u21 21) u54 54)⟩,⟨Z1858,Z5436,Z1858,Z1858⟩,⟨(R u113 Z2604 113),Z6080,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z354,Z3774,Z7130,Z354⟩,⟨(R u58 Z1325 58),Z5046,(R u58 Z1325 58),(R u58 Z1325 58)⟩,⟨(R u112 Z2073 112),Z5586,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R (R Z2864 u54 54) u55 55),Z6346,(R (R Z2864 u54 54) u55 55),(R (R Z2864 u54 54) u55 55)⟩⟩,⟨⟨Z638,Z4100,Z7405,Z638⟩,⟨(R u32 Z1523 32),Z5184,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2249 48),Z5695,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3121,Z6561,Z3121,Z3121⟩⟩,⟨⟨Z920,Z4750,(R Z7587 u89 89),Z920⟩,⟨(R u96 Z1657 96),Z5333,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2402 48),Z5846,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3375,Z6809,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z247,Z3635,Z7007,Z247⟩,⟨Z1165,Z4953,Z1165,Z1165⟩,⟨(R u37 Z1891 37),Z5464,(R u37 Z1891 37),(R u37 Z1891 37)⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z6128 u89 89),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨Z405,Z3848,(R (R Z7296 u75 75) u89 89),Z405⟩,⟨Z1379,Z5067,Z1379,Z1379⟩,⟨Z2130,Z5609,Z2130,Z2130⟩,⟨(R u58 (R (R Z2968 u50 50) u57 57) 58),Z6375,(R u58 (R (R Z2968 u50 50) u57 57) 58),(R u58 (R (R Z2968 u50 50) u57 57) 58)⟩⟩,⟨⟨(R Z670 u69 69),Z4232,Z7444,(R Z670 u69 69)⟩,⟨(R u96 Z1561 96),Z5213,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2287 112),Z5719,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3158,Z6672,Z3158,Z3158⟩⟩,⟨⟨Z971,Z4816,(R Z7688 u89 89),Z971⟩,⟨Z1758,Z5357,Z1758,Z1758⟩,⟨(R u112 Z2434 112),Z5872,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3433,Z6854,Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3493,(R Z6919 u75 75),(R u65 Z67 65)⟩,⟨Z1016,Z4888,Z7752,Z1016⟩,⟨Z1815,Z5385,Z1815,Z1815⟩,⟨(R u112 Z2476 112),Z5992,(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z302,Z3672,Z7072,Z302⟩,⟨(R u32 Z1210 32),Z4982,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u37 Z1990 37),Z5499,(R u37 Z1990 37),(R u37 Z1990 37)⟩,⟨(R u118 Z2774 118),(R Z6254 u75 75),(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨(R u74 Z510 74),Z3874,(R Z7330 u75 75),(R u74 Z510 74)⟩,⟨(R u96 Z1440 96),Z5129,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2189,Z5648,Z2189,Z2189⟩,⟨Z3038,Z6428,Z3038,Z3038⟩⟩,⟨⟨Z746,Z4617,Z7499,Z746⟩,⟨(R u96 Z1608 96),Z5267,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2340,Z5760,Z2340,Z2340⟩,⟨(R u48 (R u32 Z3283 32) 48),Z6746,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨Z161,Z3533,Z6946,Z161⟩,⟨Z1041,Z4916,Z1041,Z1041⟩,⟨Z1844,Z5415,Z1844,Z1844⟩,⟨(R u113 Z2512 113),Z6048,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z334,Z3758,Z7098,Z334⟩,⟨(R u96 Z1247 96),Z5012,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2044 48),Z5537,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u119 Z2822 119),(R Z6308 u89 89),(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨(R Z591 u10 10),Z3989,(R Z7369 u75 75),(R Z591 u10 10)⟩,⟨Z1485,Z5152,Z1485,Z1485⟩,⟨Z2229,Z5668,Z2229,Z2229⟩,⟨Z3087,(R Z6528 u89 89),Z3087,Z3087⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4735,Z7538,(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1645 96),Z5311,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2364 48),Z5799,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3328,Z6791,Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z188,Z3595,(R Z6983 u89 89),Z188⟩,⟨(R u118 (R u85 Z1125 85) 118),Z4938,(R u118 (R u85 Z1125 85) 118),(R u118 (R u85 Z1125 85) 118)⟩,⟨Z1866,Z5444,Z1866,Z1866⟩,⟨(R u119 (R u113 Z2614 113) 119),Z6100,(R u119 (R u113 Z2614 113) 119),(R u119 (R u113 Z2614 113) 119)⟩⟩,⟨⟨Z374,Z3799,Z7138,Z374⟩,⟨(R (R Z1355 u89 89) u122 122),Z5053,(R (R Z1355 u89 89) u122 122),(R (R Z1355 u89 89) u122 122)⟩,⟨Z2084,Z5590,Z2084,Z2084⟩,⟨(R u119 (R u118 Z2869 118) 119),(R Z6357 u89 89),(R u119 (R u118 Z2869 118) 119),(R u119 (R u118 Z2869 118) 119)⟩⟩,⟨⟨(R Z644 u9 9),Z4129,Z7413,(R Z644 u9 9)⟩,⟨(R u32 Z1533 32),Z5189,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2259 48),Z5701,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3132,Z6574,Z3132,Z3132⟩⟩,⟨⟨(R Z931 u81 81),Z4763,Z7595,(R Z931 u81 81)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5344,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2406 48),Z5859,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3385,Z6817,Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z263,Z3642,Z7025,Z263⟩,⟨(R u85 Z1175 85),Z4957,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u37 (R Z1896 u33 33) 37),Z5468,(R u37 (R Z1896 u33 33) 37),(R u37 (R Z1896 u33 33) 37)⟩,⟨Z2667,Z6136,Z2667,Z2667⟩⟩,⟨⟨(R u74 Z486 74),Z3854,(R Z7301 u75 75),(R u74 Z486 74)⟩,⟨(R (R Z1407 u75 75) u89 89),Z5071,(R (R Z1407 u75 75) u89 89),(R (R Z1407 u75 75) u89 89)⟩,⟨Z2135,Z5616,Z2135,Z2135⟩,⟨Z3005,Z6380,Z3005,Z3005⟩⟩,⟨⟨(R Z694 u10 10),Z4333,Z7452,(R Z694 u10 10)⟩,⟨(R u32 Z1575 32),Z5230,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u37 Z2303 37),Z5728,(R u37 Z2303 37),(R u37 Z2303 37)⟩,⟨(R u118 Z3192 118),Z6718,(R u118 Z3192 118),(R u118 Z3192 118)⟩⟩,⟨⟨(R Z984 u81 81),Z4839,(R Z7696 u89 89),(R Z984 u81 81)⟩,⟨Z1762,Z5363,Z1762,Z1762⟩,⟨(R u48 Z2456 48),Z5930,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3439,Z6868,Z3439,Z3439⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3451,Z6887,(R u65 Z21 65)⟩,⟨Z990,Z4848,(R Z7712 u89 89),Z990⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5372,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2462 48),(R Z5966 u75 75),(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨Z285,Z3651,(R Z7055 u75 75),Z285⟩,⟨(R u85 Z1186 85),Z4966,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u118 Z1962 118),Z5476,(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨Z2673,Z6162,Z2673,Z2673⟩⟩,⟨⟨(R u74 Z497 74),Z3859,(R Z7310 u75 75),(R u74 Z497 74)⟩,⟨(R (R Z1412 u75 75) u89 89),Z5086,(R (R Z1412 u75 75) u89 89),(R (R Z1412 u75 75) u89 89)⟩,⟨(R u58 Z2150 58),Z5624,(R u58 Z2150 58),(R u58 Z2150 58)⟩,⟨(R (R Z3021 u51 51) u57 57),Z6400,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R u74 Z714 74),Z4496,Z7468,(R u74 Z714 74)⟩,⟨(R u32 Z1581 32),Z5252,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2311,Z5742,Z2311,Z2311⟩,⟨(R Z3235 u55 55),Z6729,(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3501,(R Z6930 u75 75),(R u65 Z115 65)⟩,⟨Z1022,Z4904,Z7776,Z1022⟩,⟨Z1822,Z5396,Z1822,Z1822⟩,⟨(R u112 Z2481 112),Z6005,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z314,Z3699,Z7081,Z314⟩,⟨(R u32 Z1219 32),Z4992,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u119 Z2013 119),Z5506,(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨(R u118 Z2779 118),(R Z6268 u75 75),(R u118 Z2779 118),(R u118 Z2779 118)⟩⟩,⟨⟨Z531,Z3879,(R (R Z7347 u75 75) u89 89),Z531⟩,⟨(R u96 Z1451 96),Z5136,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2205,Z5653,Z2205,Z2205⟩,⟨Z3047,(R Z6494 u89 89),Z3047,Z3047⟩⟩,⟨⟨(R Z771 u75 75),Z4677,(R Z7516 u89 89),(R Z771 u75 75)⟩,⟨(R u32 Z1632 32),Z5279,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R Z2346 u101 101),Z5773,(R Z2346 u101 101),(R Z2346 u101 101)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z6768 u75 75) u89 89),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨Z173,Z3542,Z6953,Z173⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z4924,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨Z1850,Z5422,Z1850,Z1850⟩,⟨(R u113 Z2551 113),Z6062,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z345,Z3763,(R Z7118 u89 89),Z345⟩,⟨(R (R Z1280 u9 9) u57 57),Z5020,(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨(R u112 Z2058 112),Z5552,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u119 Z2833 119),Z6324,(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨Z620,Z4052,(R Z7387 u75 75),Z620⟩,⟨(R u85 Z1506 85),Z5166,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨(R Z2239 u75 75),Z5681,(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨Z3103,Z6535,Z3103,Z3103⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4742,Z7556,(R u49 (R u1 Z850 1) 49)⟩,⟨(R u96 Z1650 96),Z5320,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2385 112),Z5830,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3339,Z6797,Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z193,Z3616,Z6992,Z193⟩,⟨(R u118 (R u85 Z1130 85) 118),Z4944,(R u118 (R u85 Z1130 85) 118),(R u118 (R u85 Z1130 85) 118)⟩,⟨(R u37 Z1875 37),Z5453,(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨Z2645,Z6114,Z2645,Z2645⟩⟩,⟨⟨Z380,Z3828,Z7156,Z380⟩,⟨Z1369,Z5059,Z1369,Z1369⟩,⟨Z2110,Z5599,Z2110,Z2110⟩,⟨(R u113 Z2936 113),Z6362,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z656,Z4208,Z7422,Z656⟩,⟨(R u96 Z1548 96),Z5197,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2274 112),Z5711,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3144,Z6594,Z3144,Z3144⟩⟩,⟨⟨Z941,Z4775,Z7604,Z941⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5350,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2411 48),Z5865,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3397,(R Z6837 u89 89),Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3456,Z6892,(R u65 Z32 65)⟩,⟨Z996,Z4860,(R Z7722 u89 89),Z996⟩,⟨Z1797,Z5376,Z1797,Z1797⟩,⟨(R u48 Z2468 48),Z5974,(R u48 Z2468 48),(R u48 Z2468 48)⟩⟩,⟨⟨Z293,Z3658,(R Z7061 u75 75),Z293⟩,⟨(R u119 (R u85 Z1190 85) 119),Z4970,(R u119 (R u85 Z1190 85) 119),(R u119 (R u85 Z1190 85) 119)⟩,⟨Z1968,Z5483,Z1968,Z1968⟩,⟨Z2677,(R Z6236 u75 75),Z2677,Z2677⟩⟩,⟨⟨(R u74 Z503 74),Z3863,(R Z7318 u75 75),(R u74 Z503 74)⟩,⟨(R u32 Z1419 32),Z5100,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u74 Z2166 74),Z5633,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z3028,Z6410,Z3028,Z3028⟩⟩,⟨⟨Z735,Z4568,Z7478,Z735⟩,⟨(R u96 Z1601 96),Z5259,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u37 Z2315 37),Z5746,(R u37 Z2315 37),(R u37 Z2315 37)⟩,⟨(R u119 Z3252 119),Z6734,(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3510,(R Z6935 u89 89),(R u65 Z127 65)⟩,⟨Z1031,Z4908,Z7786,Z1031⟩,⟨Z1828,Z5403,Z1828,Z1828⟩,⟨(R u112 Z2485 112),Z6024,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨(R Z321 u3 3),Z3706,Z7086,(R Z321 u3 3)⟩,⟨(R u96 Z1235 96),Z4996,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u119 Z2023 119),Z5512,(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨(R u118 (R Z2783 u117 117) 118),(R Z6288 u75 75),(R u118 (R Z2783 u117 117) 118),(R u118 (R Z2783 u117 117) 118)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z3883,(R Z7355 u75 75),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1458 96),Z5140,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2212,Z5658,Z2212,Z2212⟩,⟨Z3051,(R Z6506 u89 89),Z3051,Z3051⟩⟩,⟨⟨(R Z775 u75 75),Z4717,Z7524,(R Z775 u75 75)⟩,⟨(R u32 Z1637 32),Z5298,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u48 Z2351 48),Z5784,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3320,Z6779,Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z177,Z3559,Z6961,Z177⟩,⟨(R Z1116 u21 21),Z4928,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨Z1854,Z5433,Z1854,Z1854⟩,⟨(R u113 Z2558 113),Z6077,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z350 u69 69),Z3769,(R Z7126 u89 89),(R Z350 u69 69)⟩,⟨(R u58 Z1314 58),Z5030,(R u58 Z1314 58),(R u58 Z1314 58)⟩,⟨(R u112 Z2067 112),Z5567,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u119 (R Z2837 u117 117) 119),Z6328,(R u119 (R Z2837 u117 117) 119),(R u119 (R Z2837 u117 117) 119)⟩⟩,⟨⟨Z632,Z4088,Z7401,Z632⟩,⟨(R u32 Z1520 32),Z5177,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2243 48),Z5692,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3109,Z6545,Z3109,Z3109⟩⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z4747,(R Z7581 u89 89),(R (R Z906 u2 2) u50 50)⟩,⟨(R u96 Z1654 96),Z5330,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2389 112),Z5836,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3357,Z6805,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3620,Z7000,(R u1 Z205 1)⟩,⟨(R u118 Z1140 118),Z4950,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R u37 Z1885 37),Z5457,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R (R Z2649 u50 50) u51 51),Z6118,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩⟩,⟨⟨Z401,Z3832,Z7172,Z401⟩,⟨Z1375,Z5063,Z1375,Z1375⟩,⟨Z2121,Z5603,Z2121,Z2121⟩,⟨(R u58 Z2962 58),Z6366,(R u58 Z2962 58),(R u58 Z2962 58)⟩⟩,⟨⟨(R Z666 u69 69),Z4220,(R Z7438 u89 89),(R Z666 u69 69)⟩,⟨(R u96 Z1558 96),Z5203,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2281 112),Z5715,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R Z3155 u117 117),Z6648,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z4789,Z7621,(R (R Z962 u3 3) u51 51)⟩,⟨Z1751,Z5354,Z1751,Z1751⟩,⟨(R u112 Z2431 112),Z5869,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3428,Z6847,Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3467,Z6900,(R u65 Z64 65)⟩,⟨Z1010,Z4873,Z7739,Z1010⟩,⟨Z1809,Z5382,Z1809,Z1809⟩,⟨(R u112 Z2473 112),Z5980,(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨(R Z297 u69 69),Z3666,Z7068,(R Z297 u69 69)⟩,⟨(R u32 Z1203 32),Z4979,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1977,Z5493,Z1977,Z1977⟩,⟨(R u49 (R u37 Z2698 37) 49),(R Z6244 u75 75),(R u49 (R u37 Z2698 37) 49),(R u49 (R u37 Z2698 37) 49)⟩⟩,⟨⟨(R u74 Z507 74),Z3870,(R Z7323 u75 75),(R u74 Z507 74)⟩,⟨(R u32 Z1430 32),Z5116,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u74 Z2177 74),Z5644,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z3032,Z6422,Z3032,Z3032⟩⟩,⟨⟨Z740,Z4596,Z7492,Z740⟩,⟨(R u96 Z1605 96),Z5264,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2333,Z5751,Z2333,Z2333⟩,⟨Z3264,Z6739,Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z158,Z3528,Z6940,Z158⟩,⟨Z1038,Z4912,Z7832,Z1038⟩,⟨Z1839,Z5411,Z1839,Z1839⟩,⟨(R u113 Z2506 113),(R Z6038 u75 75),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z331,Z3719,Z7094,Z331⟩,⟨(R u96 Z1242 96),Z5006,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2038 48),Z5526,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u119 Z2819 119),Z6298,(R u119 Z2819 119),(R u119 Z2819 119)⟩⟩,⟨⟨(R Z587 u10 10),Z3977,(R Z7363 u75 75),(R Z587 u10 10)⟩,⟨Z1476,Z5145,Z1476,Z1476⟩,⟨Z2223,Z5665,Z2223,Z2223⟩,⟨(R u58 Z3056 58),(R Z6512 u89 89),(R u58 Z3056 58),(R u58 Z3056 58)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4732,Z7532,(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1642 32),Z5306,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2361 48),Z5788,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3325,Z6784,Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z185,Z3589,Z6969,Z185⟩,⟨(R Z1121 u54 54),Z4934,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨Z1860,Z5437,Z1860,Z1860⟩,⟨(R u113 Z2605 113),Z6094,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z357,Z3793,Z7131,Z357⟩,⟨(R Z1328 u10 10),Z5047,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨(R u112 Z2074 112),Z5587,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z2865 u55 55),Z6349,(R Z2865 u55 55),(R Z2865 u55 55)⟩⟩,⟨⟨(R Z639 u9 9),Z4104,Z7409,(R Z639 u9 9)⟩,⟨(R u32 Z1530 32),Z5185,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2253 48),Z5697,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R Z3127 u57 57),Z6564,(R Z3127 u57 57),(R Z3127 u57 57)⟩⟩,⟨⟨Z924,Z4751,Z7588,Z924⟩,⟨(R u96 Z1658 96),Z5334,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2403 48),Z5849,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3380,Z6811,Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z249,Z3637,Z7008,Z249⟩,⟨(R Z1169 u21 21),Z4954,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u37 (R Z1892 u33 33) 37),Z5465,(R u37 (R Z1892 u33 33) 37),(R u37 (R Z1892 u33 33) 37)⟩,⟨Z2664,Z6130,Z2664,Z2664⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z3849,(R Z7297 u75 75),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1380,Z5068,Z1380,Z1380⟩,⟨Z2131,Z5610,Z2131,Z2131⟩,⟨(R u58 (R (R Z2970 u50 50) u57 57) 58),Z6376,(R u58 (R (R Z2970 u50 50) u57 57) 58),(R u58 (R (R Z2970 u50 50) u57 57) 58)⟩⟩,⟨⟨Z671,Z4236,Z7446,Z671⟩,⟨Z1572,Z5217,Z1572,Z1572⟩,⟨Z2295,Z5720,Z2295,Z2295⟩,⟨(R u58 Z3164 58),Z6712,(R u58 Z3164 58),(R u58 Z3164 58)⟩⟩,⟨⟨Z979,Z4821,(R Z7690 u89 89),Z979⟩,⟨Z1759,Z5359,Z1759,Z1759⟩,⟨(R u112 Z2435 112),Z5879,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3434,Z6855,Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3495,(R (R Z6921 u75 75) u89 89),(R u65 Z68 65)⟩,⟨Z1017,Z4893,Z7753,Z1017⟩,⟨Z1817,Z5389,Z1817,Z1817⟩,⟨(R u112 Z2477 112),Z5994,(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z304,Z3675,Z7073,Z304⟩,⟨(R u32 Z1212 32),Z4983,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u37 Z1992 37),Z5500,(R u37 Z1992 37),(R u37 Z1992 37)⟩,⟨(R u118 Z2775 118),(R Z6255 u75 75),(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨(R u74 Z511 74),Z3875,(R Z7331 u75 75),(R u74 Z511 74)⟩,⟨(R u96 Z1444 96),Z5132,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2200,Z5649,Z2200,Z2200⟩,⟨Z3041,Z6442,Z3041,Z3041⟩⟩,⟨⟨Z747,Z4620,Z7500,Z747⟩,⟨(R u32 Z1627 32),Z5272,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R Z2342 u101 101),Z5764,(R Z2342 u101 101),(R Z2342 u101 101)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z6747,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3534,(R Z6948 u89 89),(R (R Z162 u2 2) u3 3)⟩,⟨(R u85 Z1070 85),Z4918,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1845,Z5416,Z1845,Z1845⟩,⟨(R u113 Z2513 113),Z6050,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z335,Z3759,Z7100,Z335⟩,⟨Z1255,Z5013,Z1255,Z1255⟩,⟨(R u48 Z2045 48),Z5542,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u119 Z2823 119),Z6310,(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨(R u74 Z605 74),Z4013,(R Z7377 u75 75),(R u74 Z605 74)⟩,⟨(R Z1488 u21 21),Z5156,(R Z1488 u21 21),(R Z1488 u21 21)⟩,⟨Z2232,Z5669,Z2232,Z2232⟩,⟨Z3088,(R Z6530 u89 89),Z3088,Z3088⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4736,Z7546,(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1646 96),Z5312,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2375 112),Z5801,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3331,Z6792,Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z189,Z3596,(R Z6985 u89 89),Z189⟩,⟨(R u85 Z1126 85),Z4939,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z1869,Z5445,Z1869,Z1869⟩,⟨(R u113 Z2615 113),(R Z6106 u75 75),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z375,Z3800,Z7139,Z375⟩,⟨Z1360,Z5055,Z1360,Z1360⟩,⟨(R (R Z2105 u9 9) u33 33),Z5591,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R u119 (R u118 Z2870 118) 119),(R Z6358 u89 89),(R u119 (R u118 Z2870 118) 119),(R u119 (R u118 Z2870 118) 119)⟩⟩,⟨⟨Z647,Z4144,Z7414,Z647⟩,⟨(R u32 Z1534 32),Z5190,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2260 48),Z5702,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3134,Z6575,Z3134,Z3134⟩⟩,⟨⟨(R Z932 u81 81),Z4768,Z7596,(R Z932 u81 81)⟩,⟨Z1712,Z5345,Z1712,Z1712⟩,⟨(R u48 Z2407 48),Z5861,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3388,(R Z6829 u89 89),Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z267,Z3644,Z7026,Z267⟩,⟨(R u85 Z1177 85),Z4958,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u37 (R Z1897 u33 33) 37),Z5472,(R u37 (R Z1897 u33 33) 37),(R u37 (R Z1897 u33 33) 37)⟩,⟨Z2668,Z6142,Z2668,Z2668⟩⟩,⟨⟨(R u74 Z488 74),Z3855,(R Z7305 u75 75),(R u74 Z488 74)⟩,⟨(R Z1408 u89 89),Z5072,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2136,Z5617,Z2136,Z2136⟩,⟨Z3006,Z6393,Z3006,Z3006⟩⟩,⟨⟨(R Z697 u10 10),Z4352,Z7454,(R Z697 u10 10)⟩,⟨(R u32 Z1576 32),Z5242,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u37 Z2306 37),Z5729,(R u37 Z2306 37),(R u37 Z2306 37)⟩,⟨(R Z3207 u122 122),(R Z6720 u89 89),(R Z3207 u122 122),(R Z3207 u122 122)⟩⟩,⟨⟨(R Z985 u81 81),Z4840,(R Z7698 u89 89),(R Z985 u81 81)⟩,⟨Z1763,Z5368,Z1763,Z1763⟩,⟨(R u48 Z2457 48),Z5951,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3443,Z6872,Z3443,Z3443⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41264 ok41264)
