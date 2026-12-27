import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1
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
private def s29144 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 981870486713819164) (lf 90117) (lf 90117)) (node (lf 12416622757) (lf 9298275998224501112872) (lf 12416622757) (lf 12416622757)) (node (lf 16711885015) (lf 1157562559563251828) (lf 16711885015) (lf 16711885015)) (node (lf 13946306040904549089338) (lf 9224416987425234813010) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 5436219409) (lf 1135026961187029059) (lf 5436219409) (lf 5436219409)) (node (lf 9224227824150620029082) (lf 9298140900131284402234) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6376054863) (lf 909811792090447886) (lf 6376054863) (lf 6376054863)) (lf 3293449)) (node (node (lf 52228882915343) (lf 9298113859841822457880) (lf 52228882915343) (lf 52228882915343)) (node (lf 15369609417) (lf 945844441829752844) (lf 15369609417) (lf 15369609417)) (node (lf 136905372803273) (lf 1098962979258679322) (lf 136905372803273) (lf 136905372803273)) (lf 3350935)) (node (node (lf 3020201997) (lf 7822230222052832739358) (lf 3020201997) (lf 3020201997)) (node (lf 16174948557) (lf 1107975679092113444) (lf 16174948557) (lf 16174948557)) (node (lf 139104664576213) (lf 945853783786012710) (lf 139104664576213) (lf 139104664576213)) (lf 3277173))) (node (node (node (lf 4899282969) (lf 900814488306475052) (lf 4899282969) (lf 4899282969)) (node (lf 135802102669491) (lf 9150548926545760272430) (lf 135802102669491) (lf 135802102669491)) (node (lf 67626072694859) (lf 7748326142271943819276) (lf 67626072694859) (lf 67626072694859)) (lf 8389615709)) (node (node (lf 1302681) (lf 7526974222785304559632) (lf 1302681) (lf 1302681)) (node (lf 16980091061) (lf 9371909869724328706120) (lf 16980091061) (lf 16980091061)) (node (lf 778329) (lf 4697931790) (lf 778329) (lf 778329)) (lf 3424537)) (node (node (lf 1319057) (lf 6862945485923151052828) (lf 1319057) (lf 1319057)) (node (lf 7047094345) (lf 10805100558) (lf 7047094345) (lf 7047094345)) (node (lf 8389533773) (lf 8560199061995336056858) (lf 8389533773) (lf 8389533773)) (lf 3244363)) (node (node (lf 1564847) (lf 9371783745845017919518) (lf 1564847) (lf 1564847)) (node (lf 133055538430163) (lf 141303619682342) (lf 133055538430163) (lf 133055538430163)) (node (lf 69827109511255) (lf 1098993765584617510) (lf 69827109511255) (lf 69827109511255)) (lf 3539321))) (node (node (node (lf 42334217707533) (lf 1080962874132160564) (lf 42334217707533) (lf 42334217707533)) (node (lf 8120639513) (lf 8855337975369133785142) (lf 8120639513) (lf 8120639513)) (node (lf 138003407790235) (lf 945832893064986636) (lf 138003407790235) (lf 138003407790235)) (lf 17114816703)) (node (node (lf 1269787) (lf 9150341744470226436112) (lf 1269787) (lf 1269787)) (node (lf 12819325087) (lf 9150666037728258162766) (lf 12819325087) (lf 12819325087)) (node (lf 1777825) (lf 127550328717326) (lf 1777825) (lf 1777825)) (lf 3195173)) (node (node (lf 125356406538405) (lf 8043618171436002656284) (lf 125356406538405) (lf 125356406538405)) (node (lf 6241755149) (lf 141297579245594) (lf 6241755149) (lf 6241755149)) (node (lf 139654084739278) (lf 1098968476816818212) (lf 139654084739278) (lf 139654084739278)) (lf 3424599)) (node (node (lf 11879653521) (lf 9372026940224896368670) (lf 11879653521) (lf 11879653521)) (node (lf 1777877) (lf 141300800766022) (lf 1777877) (lf 1777877)) (node (lf 9150697582724241866934) (lf 9076707909254282559538) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 3473791))) (node (node (node (lf 25840603766799) (lf 1117004865827602467) (lf 25840603766799) (lf 25840603766799)) (node (lf 67623924949019) (lf 8043681238323460374586) (lf 67623924949019) (lf 67623924949019)) (node (lf 8389369885) (lf 8560199054298754662412) (lf 8389369885) (lf 8389369885)) (lf 3219847)) (node (node (lf 119857371906203) (lf 5829873772398985314328) (lf 119857371906203) (lf 119857371906203)) (node (lf 2105535) (lf 9372063014101892137072) (lf 2105535) (lf 2105535)) (node (lf 1876133) (lf 1126034055449444366) (lf 1876133) (lf 1876133)) (lf 3506479)) (node (node (lf 7046832169) (lf 9372026939125384740892) (lf 7046832169) (lf 7046832169)) (node (lf 14966972619) (lf 90162503909409) (lf 14966972619) (lf 14966972619)) (node (lf 16846348531) (lf 8560199067492894195748) (lf 16846348531) (lf 16846348531)) (lf 3178857)) (node (node (lf 1482805) (lf 7600959370658021179432) (lf 1482805) (lf 1482805)) (node (lf 14967038163) (lf 1107996569813041226) (lf 14967038163) (lf 14967038163)) (node (lf 9445854497302006923448) (lf 1126015363751493702) (lf 9445854497302006923448) (lf 9445854497302006923448)) (lf 963849490866397200)))) (node (node (node (node (lf 548875) (lf 963857187447529502) (lf 548875) (lf 548875)) (node (lf 16443154597) (lf 8043618180232095678508) (lf 16443154597) (lf 16443154597)) (node (lf 14564368537) (lf 801717702841450508) (lf 14564368537) (lf 14564368537)) (lf 140204578857179)) (node (node (lf 936845490254913676) (lf 1135039055815114787) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 8389107771) (lf 9372062984415078187066) (lf 8389107771) (lf 8389107771)) (node (lf 6375989279) (lf 1107970178647539726) (lf 6375989279) (lf 6375989279)) (lf 3244301)) (node (node (lf 10551960982613844549646) (lf 6420178592157042720796) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 15302492360) (lf 1107974028415385612) (lf 15302492360) (lf 15302492360)) (node (lf 9150666052579048063176) (lf 7453286331179692605466) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3473729)) (node (node (lf 11879686285) (lf 9150404802561591132190) (lf 11879686285) (lf 11879686285)) (node (lf 16174948497) (lf 97859890626593) (lf 16174948497) (lf 16174948497)) (node (lf 136905641205941) (lf 1125997771565187110) (lf 136905641205941) (lf 136905641205941)) (lf 3211639))) (node (node (node (lf 1188989886728962052) (lf 1080958476085461027) (lf 1188989886728962052) (lf 1188989886728962052)) (node (lf 16577454263) (lf 9372062977818008420398) (lf 16577454263) (lf 16577454263)) (node (lf 104575551798932480008470554) (lf 738667307253137420) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (lf 1153060609606975708)) (node (node (lf 1761433) (lf 6346391609265000529936) (lf 1761433) (lf 1761433)) (node (lf 4228341815) (lf 9372026963314640552008) (lf 4228341815) (lf 4228341815)) (node (lf 106390194915959185433296928) (lf 134148203528206) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3244315)) (node (node (lf 1351717) (lf 6715398554930970476572) (lf 1351717) (lf 1351717)) (node (lf 1663051) (lf 115459526115342) (lf 1663051) (lf 1663051)) (node (lf 1639378441600843852) (lf 8560235090792355086362) (lf 1639378441600843852) (lf 1639378441600843852)) (lf 3391821)) (node (node (lf 3288702993) (lf 8043708244528061857822) (lf 3288702993) (lf 3288702993)) (node (lf 64327672045651) (lf 141304022384678) (lf 64327672045651) (lf 64327672045651)) (node (lf 1684415537923154006) (lf 1126027458379579430) (lf 1684415537923154006) (lf 1684415537923154006)) (lf 3244411))) (node (node (node (lf 81000834017453136398098442) (lf 981884780365135907) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 16711622839) (lf 9150512902146787754038) (lf 16711622839) (lf 16711622839)) (node (lf 9224371956933029609626) (lf 1125976880844161036) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 9445881521099733975230)) (node (node (lf 32437539397643) (lf 7527109330774125920272) (lf 32437539397643) (lf 32437539397643)) (node (lf 17114325175) (lf 9372026969911710318676) (lf 17114325175) (lf 17114325175)) (node (lf 876611) (lf 945866977925742606) (lf 876611) (lf 876611)) (lf 3326245)) (node (node (lf 10846928735012546469922) (lf 9371783744745506291740) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 14832738507) (lf 141297579507738) (lf 14832738507) (lf 14832738507)) (node (lf 139653413453998) (lf 7453286336677250744356) (lf 139653413453998) (lf 139653413453998)) (lf 3375457)) (node (node (lf 32439284441139) (lf 7379481348182792060968) (lf 32439284441139) (lf 32439284441139)) (node (lf 2007253) (lf 141301337702470) (lf 2007253) (lf 2007253)) (node (lf 66528440393833) (lf 9224416969833048768562) (lf 66528440393833) (lf 66528440393833)) (lf 702640711203520528))) (node (node (node (lf 43433863536651) (lf 1144026463994478659) (lf 43433863536651) (lf 43433863536651)) (node (lf 12685107379) (lf 9150503897146556252218) (lf 12685107379) (lf 12685107379)) (node (lf 14832853149) (lf 9076743917160580661260) (lf 14832853149) (lf 14832853149)) (lf 3285391)) (node (node (lf 1286173) (lf 6198817661073102192664) (lf 1286173) (lf 1286173)) (node (lf 2105533) (lf 17247551521) (lf 2105533) (lf 2105533)) (node (lf 1908841) (lf 738675005982015514) (lf 1908841) (lf 1908841)) (lf 3277107)) (node (node (lf 101166882300068) (lf 8043537107742221467678) (lf 101166882300068) (lf 101166882300068)) (node (lf 7583965263) (lf 801730904430362660) (lf 7583965263) (lf 7583965263)) (node (lf 16846315699) (lf 8560235096289913225252) (lf 16846315699) (lf 16846315699)) (lf 3178861)) (node (node (lf 11363464596172608782372) (lf 9298059825442386935848) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 1777753) (lf 1044950573076250706) (lf 1777753) (lf 1777753)) (node (lf 69827377979483) (lf 1126034055449444422) (lf 69827377979483) (lf 69827377979483)) (lf 1116971880478433296)))) (node (node (node (node (lf 2483134469) (lf 783718698635870248) (lf 2483134469) (lf 2483134469)) (node (lf 65424767508519) (lf 9372026947921477763116) (lf 65424767508519) (lf 65424767508519)) (node (lf 1794139) (lf 1044912086343335948) (lf 1794139) (lf 1794139)) (lf 1144052860663513306)) (node (node (lf 14295474329) (lf 5829855753602429288464) (lf 14295474329) (lf 14295474329)) (node (lf 4094009373) (lf 8855365006862502707272) (lf 4094009373) (lf 4094009373)) (node (lf 17114587355) (lf 90164651393038) (lf 17114587355) (lf 17114587355)) (lf 3162383)) (node (node (lf 1318945) (lf 7600770212876601507868) (lf 1318945) (lf 1318945)) (node (lf 12027664488512367419458) (lf 141297579147278) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 9150666052579047833768) (lf 9224173762259030786074) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3162439)) (node (node (lf 103915460010125) (lf 7527109338470707314718) (lf 103915460010125) (lf 103915460010125)) (node (lf 1522263958689046594) (lf 10805100582) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 139104664330421) (lf 134148203790374) (lf 139104664330421) (lf 139104664330421)) (lf 3309943))) (node (node (node (lf 1812062219) (lf 1135001672419401772) (lf 1812062219) (lf 1812062219)) (node (lf 3825655849) (lf 9371864822732938641460) (lf 3825655849) (lf 3825655849)) (node (lf 122610245066955) (lf 7748371178268217606156) (lf 122610245066955) (lf 122610245066955)) (lf 1153060609204125884)) (node (node (lf 14429905055) (lf 7895918111459421437968) (lf 14429905055) (lf 14429905055)) (node (lf 4228309039) (lf 9371900864724097204300) (lf 4228309039) (lf 4228309039)) (node (lf 2105567) (lf 909824986230177806) (lf 2105567) (lf 2105567)) (lf 3391773)) (node (node (lf 10773096719422698307588) (lf 8043591149838238384156) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 99740291233317385788735498) (lf 134151224066062) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 17114734823) (lf 9224416956638909235226) (lf 17114734823) (lf 17114734823)) (lf 3195219)) (node (node (lf 7583703057) (lf 8043735266125826129950) (lf 7583703057) (lf 7583703057)) (node (lf 14564368595) (lf 1157536166854606898) (lf 14564368595) (lf 14564368595)) (node (lf 140204444672243) (lf 909824986230341682) (lf 140204444672243) (lf 140204444672243)) (lf 3416479))) (node (node (node (lf 112711552868493) (lf 1117002666804314147) (lf 112711552868493) (lf 112711552868493)) (node (lf 12416524441) (lf 9298140897932261146678) (lf 12416524441) (lf 12416524441)) (node (lf 6241869909) (lf 8560090967907697573900) (lf 6241869909) (lf 6241869909)) (lf 1056889)) (node (node (lf 50031738740763) (lf 7896107262643771342864) (lf 50031738740763) (lf 50031738740763)) (node (lf 516157) (lf 9372026971011221946454) (lf 516157) (lf 516157)) (node (lf 1990885) (lf 1126010965704917006) (lf 1990885) (lf 1990885)) (lf 3260711)) (node (node (lf 1384489) (lf 9298077833243826683932) (lf 1384489) (lf 1384489)) (node (lf 14832738445) (lf 1157540563290570778) (lf 14832738445) (lf 14832738445)) (node (lf 13577380161131920359472) (lf 9224173767756588924964) (lf 13577380161131920359472) (lf 13577380161131920359472)) (lf 3514795)) (node (node (lf 102816619602099) (lf 8855256902879259574312) (lf 102816619602099) (lf 102816619602099)) (node (lf 65426781003847) (lf 137449758998598) (lf 65426781003847) (lf 65426781003847)) (node (lf 113643749955258445950812216) (lf 945866977925742662) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 774698305241579536))) (node (node (node (lf 9961593105863934074890) (lf 1135023662652096579) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 16845873339) (lf 9150512904345811009594) (lf 16845873339) (lf 16845873339)) (node (lf 16980353229) (lf 9224416948942327840780) (lf 16980353229) (lf 16980353229)) (lf 3350935)) (node (node (lf 10537361549) (lf 8043492068447412797464) (lf 10537361549) (lf 10537361549)) (node (lf 1450145) (lf 88520081391628) (lf 1450145) (lf 1450145)) (node (lf 66527500509225) (lf 9002749782979330211866) (lf 66527500509225) (lf 66527500509225)) (lf 3424565)) (node (node (lf 127555698294953) (lf 6862972508620426952734) (lf 127555698294953) (lf 127555698294953)) (node (lf 7583965257) (lf 141298250596388) (lf 7583965257) (lf 7583965257)) (node (lf 68727597867093) (lf 9003056033251550101540) (lf 68727597867093) (lf 68727597867093)) (lf 3342701)) (node (node (lf 101716973740197) (lf 9150512894450206359592) (lf 101716973740197) (lf 101716973740197)) (node (lf 5973401625) (lf 1157560358258262098) (lf 5973401625) (lf 5973401625)) (node (lf 68727731871803) (lf 9076743951245441122378) (lf 68727731871803) (lf 68727731871803)) (lf 1143993478645571600)))) (node (node (node (node (lf 4899282949) (lf 1080956277062393896) (lf 4899282949) (lf 4899282949)) (node (lf 65425170161703) (lf 8855337970971087274030) (lf 65425170161703) (lf 65425170161703)) (node (lf 52232909905995) (lf 693631310979350540) (lf 52232909905995) (lf 52232909905995)) (lf 1144052310303523002)) (node (node (lf 14228357272) (lf 8043465042451602014224) (lf 14228357272) (lf 14228357272)) (node (lf 12685107373) (lf 8043744296414825070664) (lf 12685107373) (lf 12685107373)) (node (lf 14967038111) (lf 1098968476816801806) (lf 14967038111) (lf 14967038111)) (lf 3440913)) (node (node (lf 270353) (lf 8855148809891132719132) (lf 270353) (lf 270353)) (node (lf 1646665) (lf 8657354766) (lf 1646665) (lf 1646665)) (node (lf 8255266891) (lf 1098962979258941466) (lf 8255266891) (lf 8255266891)) (lf 3293511)) (node (node (lf 11142112670088899641358) (lf 8043618172535514284062) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 133605361361107) (lf 141300800765990) (lf 133605361361107) (lf 133605361361107)) (node (lf 9150688575524852891828) (lf 1098989367538040870) (lf 9150688575524852891828) (lf 9150688575524852891828)) (lf 3424633))) (node (node (node (lf 15944059559941) (lf 981880382318559267) (lf 15944059559941) (lf 15944059559941)) (node (lf 3825639449) (lf 9372026952319524274228) (lf 3825639449) (lf 3825639449)) (node (lf 122610245001371) (lf 9224110704167666089996) (lf 122610245001371) (lf 122610245001371)) (lf 115457138711704186634616894)) (node (node (lf 1261056277933719577) (lf 9297870661063897497616) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 8523341871) (lf 9372026965513663807564) (lf 8523341871) (lf 8523341871)) (node (lf 2105565) (lf 1107983372787269646) (lf 2105565) (lf 2105565)) (lf 3359007)) (node (node (lf 125906229502117) (lf 7379535384781250838556) (lf 125906229502117) (lf 125906229502117)) (node (lf 14631403723) (lf 137449758998542) (lf 14631403723) (lf 14631403723)) (node (lf 17114652879) (lf 90164651409444) (lf 17114652879) (lf 17114652879)) (lf 3342675)) (node (node (lf 16174686383) (lf 9298140884738121613342) (lf 16174686383) (lf 16174686383)) (node (lf 16443416787) (lf 1157559256599134258) (lf 16443416787) (lf 16443416787)) (node (lf 140204310192311) (lf 1125997771565350962) (lf 140204310192311) (lf 140204310192311)) (lf 3359103))) (node (node (node (lf 112161729937549) (lf 963882476215304227) (lf 112161729937549) (lf 112161729937549)) (node (lf 67624059232307) (lf 9298276005921082507318) (lf 67624059232307) (lf 67624059232307)) (node (lf 8389369941) (lf 945832893065248780) (lf 8389369941) (lf 8389369941)) (lf 2105593)) (node (node (lf 120407194837147) (lf 8043708236831480463376) (lf 120407194837147) (lf 120407194837147)) (node (lf 1564861) (lf 9372026973210245202010) (lf 1564861) (lf 1564861)) (node (lf 1908965) (lf 1126015363751493646) (lf 1908965) (lf 1908965)) (lf 3359023)) (node (node (lf 3288670247) (lf 8855419025868775440412) (lf 3288670247) (lf 3288670247)) (node (lf 43435743043599) (lf 1107974029354909722) (lf 43435743043599) (lf 43435743043599)) (node (lf 16577896691) (lf 1098968476817080356) (lf 16577896691) (lf 16577896691)) (lf 3228003)) (node (node (lf 1089973376620331187) (lf 7600896320263237877800) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 12618104422856315822162) (lf 1044946171204288545) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 136905775554777) (lf 1126010965704917062) (lf 136905775554777) (lf 136905775554777)) (lf 900799095143424016))) (node (node (node (lf 26939175854093) (lf 1144031961552699427) (lf 26939175854093) (lf 26939175854093)) (node (lf 12550824091) (lf 9298122885732774887482) (lf 12550824091) (lf 12550824091)) (node (lf 6376087639) (lf 738675003700232206) (lf 6376087639) (lf 6376087639)) (lf 3514795)) (node (node (lf 14832345229) (lf 8043537104443686584344) (lf 14832345229) (lf 14832345229)) (node (lf 581699) (lf 801729253753634828) (lf 581699) (lf 581699)) (node (lf 1621361843598065704) (lf 84667093270554) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3522871)) (node (node (lf 1425580) (lf 9150368773764572102686) (lf 1425580) (lf 1425580)) (node (lf 14027448521) (lf 945846090358997028) (lf 14027448521) (lf 14027448521)) (node (lf 1675407239156768852) (lf 9224471005331995918372) (lf 1675407239156768852) (lf 1675407239156768852)) (lf 3482023)) (node (node (lf 12685058227) (lf 8855419032465845207080) (lf 12685058227) (lf 12685058227)) (node (lf 5973286937) (lf 1157560359734657128) (lf 5973286937) (lf 5973286937)) (node (lf 67627146502203) (lf 9224416983027188301898) (lf 67627146502203) (lf 67627146502203)) (lf 711654507528044572))))) (node (node (node (node (node (lf 286725) (lf 1134992876326379548) (lf 286725) (lf 286725)) (node (lf 16443187381) (lf 9372062974519473537064) (lf 16443187381) (lf 16443187381)) (node (lf 14564384921) (lf 1157562559697469558) (lf 14564384921) (lf 14564384921)) (node (lf 140204713140467) (lf 9224471030620763357266) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 82209907429036952849072140) (lf 1144034160575987747) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 4094124085) (lf 9371927876426256826426) (lf 4094124085) (lf 4094124085)) (node (lf 8523604055) (lf 945840589646282766) (lf 8523604055) (lf 8523604055)) (lf 3326217)) (node (node (lf 52231030431771) (lf 9372026936926361485336) (lf 52231030431771) (lf 52231030431771)) (node (lf 15369674957) (lf 1157540562351046668) (lf 15369674957) (lf 15369674957)) (node (lf 136905372803241) (lf 1107970178647638042) (lf 136905372803241) (lf 136905372803241)) (lf 3375425)) (node (node (lf 4094009357) (lf 8043591150937750011934) (lf 4094009357) (lf 4094009357)) (node (lf 14027432081) (lf 1157560355171254308) (lf 14027432081) (lf 14027432081)) (node (lf 139104664576181) (lf 1044932977064558630) (lf 139104664576181) (lf 139104664576181)) (lf 3309941))) (node (node (node (lf 1188972293469110276) (lf 918828887084204067) (lf 1188972293469110276) (lf 1188972293469110276)) (node (lf 16577405111) (lf 9371909855430677545006) (lf 16577405111) (lf 16577405111)) (node (lf 50033349713947) (lf 8559982881516640485388) (lf 50033349713947) (lf 50033349713947)) (lf 8389566557)) (node (node (lf 12282224793) (lf 7600761199080276983824) (lf 12282224793) (lf 12282224793)) (node (lf 12684992669) (lf 8855419050058031251528) (lf 12684992669) (lf 12684992669)) (node (lf 778321) (lf 111055640772622) (lf 778321) (lf 778321)) (lf 3490073)) (node (node (lf 303139) (lf 8043537106642709839900) (lf 303139) (lf 303139)) (node (lf 15638077641) (lf 17247551502) (lf 15638077641) (lf 15638077641)) (node (lf 8389533741) (lf 9002920919765170602010) (lf 8389533741) (lf 8389533741)) (lf 3260747)) (node (node (lf 1450033) (lf 8043681222930297585694) (lf 1450033) (lf 1450033)) (node (lf 133055538446547) (lf 135250735710246) (lf 133055538446547) (lf 133055538446547)) (node (lf 69827109511223) (lf 1126015363751493670) (lf 69827109511223) (lf 69827109511223)) (lf 3162491))) (node (node (node (lf 42334217805837) (lf 1135006070465912884) (lf 42334217805837) (lf 42334217805837)) (node (lf 12416639157) (lf 9150485880549023481910) (lf 12416639157) (lf 12416639157)) (node (lf 9224371956933029675210) (lf 1044912086343532556) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 140204578693311)) (node (node (lf 17044376608779) (lf 9297915697060171284496) (lf 17044376608779) (lf 17044376608779)) (node (lf 17114325179) (lf 9372026966613175435342) (lf 17114325179) (lf 17114325179)) (node (lf 2105553) (lf 134148203790350) (lf 2105553) (lf 2105553)) (lf 3227941)) (node (node (lf 125356406571173) (lf 8855274910680699322396) (lf 125356406571173) (lf 125356406571173)) (node (lf 12249052440094493458444) (lf 801729254693158938) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 139654084739246) (lf 1107975676205776932) (lf 139654084739246) (lf 139654084739246)) (lf 3473751)) (node (node (lf 16174686377) (lf 9298275992726942973982) (lf 16174686377) (lf 16174686377)) (node (lf 16443449557) (lf 115454224416801) (lf 16443449557) (lf 16443449557)) (node (lf 9372063017957162926262) (lf 9224281861844227407922) (lf 9372063017957162926262) (lf 9372063017957162926262)) (lf 3506559))) (node (node (node (lf 43432789811215) (lf 1135019264605519907) (lf 43432789811215) (lf 43432789811215)) (node (lf 11584834534455804051482) (lf 8855337977568157040698) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 14832853205) (lf 9076707888363561631756) (lf 14832853205) (lf 14832853205)) (lf 3227907)) (node (node (lf 981886983952629915) (lf 6198808653873847435288) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1548473) (lf 9372081028500401651824) (lf 1548473) (lf 1548473)) (node (lf 1908967) (lf 1126035154961088526) (lf 1908967) (lf 1908967)) (lf 3162419)) (node (node (lf 7046897705) (lf 9372062967922403770396) (lf 7046897705) (lf 7046897705)) (node (lf 122059751022794) (lf 90170758316068) (lf 122059751022794) (lf 122059751022794)) (node (lf 16577880275) (lf 9002920925262728740900) (lf 16577880275) (lf 16577880275)) (lf 3211625)) (node (node (lf 64325255864371) (lf 7896107275837910876200) (lf 64325255864371) (lf 64325255864371)) (node (lf 16577650899) (lf 1157560357721391178) (lf 16577650899) (lf 16577650899)) (node (lf 9445854496202495295672) (lf 1099005860212703302) (lf 9445854496202495295672) (lf 9445854496202495295672)) (lf 981863889644052496)))) (node (node (node (node (lf 1161964990027087876) (lf 981871586225446942) (lf 1161964990027087876) (lf 1161964990027087876)) (node (lf 9002857885867424759972) (lf 9371864818334892130348) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16711885001) (lf 76970511679500) (lf 16711885001) (lf 16711885001)) (lf 140204578857147)) (node (node (lf 114361021759633) (lf 1135039055815114819) (lf 114361021759633) (lf 114361021759633)) (node (lf 4094074925) (lf 9372080998813587701818) (lf 4094074925) (lf 4094074925)) (node (lf 8523603999) (lf 1125984577425457166) (lf 8523603999) (lf 8523603999)) (lf 3260685)) (node (node (lf 12819095707) (lf 6641539521041959993372) (lf 12819095707) (lf 12819095707)) (node (lf 15302557896) (lf 1125988426924900364) (lf 15302557896) (lf 15302557896)) (node (lf 9150666052579048063144) (lf 7748434236359582302234) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3506497)) (node (node (lf 12684992677) (lf 9297978755151535980574) (lf 12684992677) (lf 12684992677)) (node (lf 1728595) (lf 97867339808806) (lf 1728595) (lf 1728595)) (node (lf 136905641074869) (lf 111055641034790) (lf 136905641074869) (lf 136905641074869)) (lf 3228023))) (node (node (node (lf 1006739467) (lf 1080958476085649452) (lf 1006739467) (lf 1006739467)) (node (lf 1107989974287311026) (lf 9372080992216517935150) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 121510733439179) (lf 6567779557548658819084) (lf 121510733439179) (lf 121510733439179)) (lf 1153060609606975676)) (node (node (lf 14429905049) (lf 6420178585559972954128) (lf 14429905049) (lf 14429905049)) (node (lf 4228341807) (lf 9298276015816687157320) (lf 4228341807) (lf 4228341807)) (node (lf 1827037) (lf 135247849373710) (lf 1827037) (lf 1827037)) (lf 3277083)) (node (node (lf 29140078370853) (lf 6862972507520915324956) (lf 29140078370853) (lf 29140078370853)) (node (lf 58829979639883) (lf 141301337702414) (lf 58829979639883) (lf 58829979639883)) (node (lf 1639378441600843820) (lf 9002956948562189631514) (lf 1639378441600843820) (lf 1639378441600843820)) (lf 3359055)) (node (node (lf 7583703085) (lf 8855364983772758523934) (lf 7583703085) (lf 7583703085)) (node (lf 1531274456747122770) (lf 97867339972658) (lf 1531274456747122770) (lf 1531274456747122770)) (node (lf 1684415537923153974) (lf 1108019656671526950) (lf 1684415537923153974) (lf 1684415537923153974)) (lf 3277179))) (node (node (node (lf 81000834017453136196747268) (lf 963872580610506787) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 12416622761) (lf 9371900852629469298742) (lf 12416622761) (lf 12416622761)) (node (lf 9224362949183415074970) (lf 801717704183922700) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 2105473)) (node (node (lf 50029725442059) (lf 8043618164838932889616) (lf 50029725442059) (lf 50029725442059)) (node (lf 12819226783) (lf 9298140915524447191126) (lf 12819226783) (lf 12819226783)) (node (lf 876579) (lf 1044946171204288526) (lf 876579) (lf 876579)) (lf 3162407)) (node (node (lf 1324083581899038754) (lf 8043681221830785957916) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 13758980237) (lf 909815645750247450) (lf 13758980237) (lf 13758980237)) (node (lf 1974385) (lf 7748434241857140441124) (lf 1974385) (lf 1974385)) (lf 3408225)) (node (node (lf 1378131176279400482) (lf 8855220874082240544808) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 1761367) (lf 141302814277702) (lf 1761367) (lf 1761367)) (node (lf 66528440393817) (lf 9076897060438632464434) (lf 66528440393817) (lf 66528440393817)) (lf 711647908310794256))) (node (node (node (lf 43433863667727) (lf 981897974504865827) (lf 43433863667727) (lf 43433863667727)) (node (lf 103916399648923) (lf 9298077849736501100602) (lf 103916399648923) (lf 103916399648923)) (node (lf 14832804045) (lf 9224317869750525509644) (lf 14832804045) (lf 14832804045)) (lf 3293443)) (node (node (lf 10478164998020239958042) (lf 6420178589958019465240) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1515697) (lf 141303619682337) (lf 1515697) (lf 1515697)) (node (lf 66528037642313) (lf 7453223280784909303834) (lf 66528037642313) (lf 66528037642313)) (lf 3309875)) (node (node (lf 1044936280432255140) (lf 9150341752166807830558) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 5436465169) (lf 90164651393057) (lf 5436465169) (lf 5436465169)) (node (lf 16309182643) (lf 9002956954059747770404) (lf 16309182643) (lf 16309182643)) (lf 3244397)) (node (node (lf 93091568025198314593337380) (lf 9371846801737359360040) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5973401685) (lf 1157552661676752978) (lf 5973401685) (lf 5973401685)) (node (lf 69827377979451) (lf 1126035154961088582) (lf 69827377979451) (lf 69827377979451)) (lf 1116971880478695440)))) (node (node (node (node (lf 1677860869) (lf 900812289283219496) (lf 1677860869) (lf 1677860869)) (node (lf 34638307680295) (lf 7896026214343152943150) (lf 34638307680295) (lf 34638307680295)) (node (lf 67626206978131) (lf 1098955282677088268) (lf 67626206978131) (lf 67626206978131)) (lf 1144052860663513274)) (node (node (lf 14295670937) (lf 6198790635077291409424) (lf 14295670937) (lf 14295670937)) (node (lf 8389107757) (lf 9150512912042392404040) (lf 8389107757) (lf 8389107757)) (node (lf 14967070879) (lf 909817289648668686) (lf 14967070879) (lf 14967070879)) (lf 3211535)) (node (node (lf 270367) (lf 7822131141761518780444) (lf 270367) (lf 270367)) (node (lf 1468216364308684866) (lf 90162369667086) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 9150666052578913616040) (lf 909811792090808346) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3211591)) (node (node (lf 846773498580074636) (lf 7600896314765679738910) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1522266157712302146) (lf 17247551526) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 9298276040563618513108) (lf 137447141326886) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 3342711))) (node (node (node (lf 5033287691) (lf 918829986595848227) (lf 5033287691) (lf 5033287691)) (node (lf 3825655833) (lf 9298086853637220974644) (lf 3825655833) (lf 3825655833)) (node (lf 138003676356819) (lf 8560027917512914272268) (lf 138003676356819) (lf 138003676356819)) (lf 2089087)) (node (node (lf 1761463) (lf 8043492064049366286352) (lf 1761463) (lf 1761463)) (node (lf 4228309023) (lf 9371909871923351961676) (lf 4228309023) (lf 4228309023)) (node (lf 1826977) (lf 945853783786012686) (lf 1826977) (lf 1826977)) (lf 3440925)) (node (node (lf 10773132748219717271556) (lf 6863008536317934354460) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 120410416455883) (lf 141303619682318) (lf 120410416455883) (lf 120410416455883)) (node (lf 17114734799) (lf 9224470999834437779482) (lf 17114734799) (lf 17114734799)) (lf 3227987)) (node (node (lf 11879702701) (lf 8043744273325080887326) (lf 11879702701) (lf 11879702701)) (node (lf 14564368595) (lf 945853789087875122) (lf 14564368595) (lf 14564368595)) (node (lf 140204444672215) (lf 945853783786176562) (lf 140204444672215) (lf 140204444672215)) (lf 3473789))) (node (node (node (lf 112711552966797) (lf 1117002666804314179) (lf 112711552966797) (lf 112711552966797)) (node (lf 16711622825) (lf 9371927874227233570870) (lf 16711622825) (lf 16711622825)) (node (lf 6241869901) (lf 9076599801972504543244) (lf 6241869901) (lf 6241869901)) (lf 1056881)) (node (node (lf 50031738707979) (lf 9150485859658302554128) (lf 50031738707979) (lf 50031738707979)) (node (lf 516153) (lf 9298276023513268551766) (lf 516153) (lf 516153)) (node (lf 1990887) (lf 1044950569250865166) (lf 1990887) (lf 1990887)) (lf 3309863)) (node (node (lf 26940786663461) (lf 8043708243428550230044) (lf 26940786663461) (lf 26940786663461)) (node (lf 990906280989769868) (lf 1044923634571608090) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 16175145169) (lf 909817289648947236) (lf 16175145169) (lf 16175145169)) (lf 3539297)) (node (node (lf 133602945179827) (lf 9150404808059149271080) (lf 133602945179827) (lf 133602945179827)) (node (lf 65427317907527) (lf 141304022384710) (lf 65427317907527) (lf 65427317907527)) (node (lf 113643749955258445145505848) (lf 1044946171204288582) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 783705503086960656))) (node (node (node (lf 9961593105864873598986) (lf 981902372551442467) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 12819325107) (lf 8043735281518988918842) (lf 12819325107) (lf 12819325107)) (node (lf 14832738461) (lf 9076897039547911536652) (lf 14832738461) (lf 14832738461)) (lf 3416479)) (node (node (lf 12684861595) (lf 8855148807692109463576) (lf 12684861595) (lf 12684861595)) (node (lf 2105521) (lf 725164211797442572) (lf 2105521) (lf 2105521)) (node (lf 1621361844068098120) (lf 9076536759274302636058) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3359031)) (node (node (lf 1044936280432255140) (lf 7600842271570151194654) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 5436416017) (lf 1157536165915082788) (lf 5436416017) (lf 5436416017)) (node (lf 68727597867061) (lf 9076843009546522525732) (lf 68727597867061) (lf 68727597867061)) (lf 3285391)) (node (node (lf 12416622771) (lf 9298086847040151207976) (lf 12416622771) (lf 12416622771)) (node (lf 8120901717) (lf 1126015366369067090) (lf 8120901717) (lf 8120901717)) (node (lf 69827243630683) (lf 9224317903835385970762) (lf 69827243630683) (lf 69827243630683)) (lf 756688304778575896)))) (node (node (node (node (lf 2751668241) (lf 1116985074618007587) (lf 2751668241) (lf 2751668241)) (node (lf 11437260579666835947558) (lf 9150485876150976970798) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 67626341195859) (lf 6567734521552385032204) (lf 67626341195859) (lf 67626341195859)) (lf 2072701)) (node (node (lf 116560313417880) (lf 5829873768000938803216) (lf 116560313417880) (lf 116560313417880)) (node (lf 16980091067) (lf 8855401035659521736776) (lf 16980091067) (lf 16980091067)) (node (lf 17114587343) (lf 1107975676205760526) (lf 17114587343) (lf 17114587343)) (lf 3490065)) (node (node (lf 1319071) (lf 9150296715071022415900) (lf 1319071) (lf 1319071)) (node (lf 57729796874311) (lf 17247289358) (lf 57729796874311) (lf 57729796874311)) (node (lf 8389533803) (lf 1107970178647900186) (lf 8389533803) (lf 8389533803)) (lf 3342663)) (node (node (lf 1360121175547961382) (lf 8855274911780210950174) (lf 1360121175547961382) (lf 1360121175547961382)) (node (lf 133605361377491) (lf 115459526115366) (lf 133605361377491) (lf 133605361377491)) (node (lf 9298262528114529304756) (lf 1107996566926999590) (lf 9298262528114529304756) (lf 9298262528114529304756)) (lf 3449251))) (node (node (node (lf 24740152582149) (lf 1135002771931029550) (lf 24740152582149) (lf 24740152582149)) (node (lf 8120639541) (lf 8043618185729653817398) (lf 8120639541) (lf 8120639541)) (node (lf 138003407855819) (lf 801717702841647116) (lf 138003407855819) (lf 138003407855819)) (lf 14093889002893577273406)) (node (node (lf 1515673) (lf 6862945479326081286160) (lf 1515673) (lf 1515673)) (node (lf 8523341855) (lf 9298276018015710412876) (lf 8523341855) (lf 8523341855)) (node (lf 1810593) (lf 1125997771565187086) (lf 1810593) (lf 1810593)) (lf 3408159)) (node (node (lf 98967590600869) (lf 7600896313666168111132) (lf 98967590600869) (lf 98967590600869)) (node (lf 14631420107) (lf 141304022384654) (lf 14631420107) (lf 14631420107)) (node (lf 17114652847) (lf 909817289648685092) (lf 17114652847) (lf 17114652847)) (lf 3391829)) (node (node (lf 11879686313) (lf 9371927861033094037534) (lf 11879686313) (lf 11879686313)) (node (lf 1745107) (lf 1157560356110778418) (lf 1745107) (lf 1745107)) (node (lf 9372063017957968363734) (lf 7748542335944778924082) (lf 9372063017957968363734) (lf 9372063017957968363734)) (lf 3383707))) (node (node (node (lf 918828892453732493) (lf 981896874993221667) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 67624059232283) (lf 9372062982216054931510) (lf 67624059232283) (lf 67624059232283)) (node (lf 6241820701) (lf 1107962482066505740) (lf 6241820701) (lf 6241820701)) (lf 2105585)) (node (node (lf 120409073885339) (lf 9298113855443775946768) (lf 120409073885339) (lf 120409073885339)) (node (lf 1564857) (lf 9298276025712291807322) (lf 1564857) (lf 1564857)) (node (lf 15638241445) (lf 1108013059601661966) (lf 15638241445) (lf 15638241445)) (lf 3408175)) (node (node (lf 57727649128487) (lf 9150566931048665137180) (lf 57727649128487) (lf 57727649128487)) (node (lf 12322848423588720623686) (lf 1157560354500165658) (lf 12322848423588720623686) (lf 12322848423588720623686)) (node (lf 16846332147) (lf 1107975676206039076) (lf 16846332147) (lf 16846332147)) (lf 3260771)) (node (node (lf 133053122248883) (lf 8043618178033072422952) (lf 133053122248883) (lf 133053122248883)) (node (lf 135804250415315) (lf 1157552661139882058) (lf 135804250415315) (lf 135804250415315)) (node (lf 136905775325369) (lf 1044950569250865222) (lf 136905775325369) (lf 136905775325369)) (lf 918813493921603600))) (node (node (node (lf 44531361898509) (lf 1080983764853276707) (lf 44531361898509) (lf 44531361898509)) (node (lf 16845856947) (lf 9371909862027747311674) (lf 16845856947) (lf 16845856947)) (node (lf 6376087631) (lf 84664945688590) (lf 6376087631) (lf 6376087631)) (lf 3547567)) (node (node (lf 8117414157133615939724) (lf 9371765728147973521432) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 614467) (lf 1157522970164740108) (lf 614467) (lf 614467)) (node (lf 132506789404873) (lf 909811792090546202) (lf 132506789404873) (lf 132506789404873)) (lf 3359035)) (node (node (lf 1523884) (lf 9297942726354516951070) (lf 1523884) (lf 1523884)) (node (lf 16174948559) (lf 1157540563961659428) (lf 16174948559) (lf 16174948559)) (node (lf 1675407239156768820) (lf 9224480012531250675748) (lf 1675407239156768820) (lf 1675407239156768820)) (lf 3506545)) (node (node (lf 12148170917) (lf 9150566937645734903848) (lf 12148170917) (lf 12148170917)) (node (lf 8120901657) (lf 1126027460996972648) (lf 8120901657) (lf 8120901657)) (node (lf 13946306041455445885018) (lf 9076897073632771997770) (lf 13946306041455445885018) (lf 13946306041455445885018)) (lf 774704902311346204))))) (node (node (node (node (node (lf 548869) (lf 783713199668355102) (lf 548869) (lf 548869)) (node (lf 12685058213) (lf 9372080988917983051816) (lf 12685058213) (lf 12685058213)) (node (lf 14564368585) (lf 738667307118739468) (lf 14564368585) (lf 14564368585)) (node (lf 140204713140443) (lf 9224480056511715786868) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 96767761850508) (lf 1117024657037197347) (lf 96767761850508) (lf 96767761850508)) (node (lf 4094124077) (lf 9150666026733141884986) (lf 4094124077) (lf 4094124077)) (node (lf 6376054815) (lf 1044919782924828686) (lf 6376054815) (lf 6376054815)) (lf 3178765)) (node (node (lf 10551960982613844549658) (lf 6198817663272125448220) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 125358554317000) (lf 1157552656979132428) (lf 125358554317000) (lf 125358554317000)) (node (lf 132506789159081) (lf 1125984577425555482) (lf 132506789159081) (lf 132506789159081)) (lf 3408193)) (node (node (lf 11068316686594672459788) (lf 6863008537417445982238) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 16174948553) (lf 1125990077601628196) (lf 16174948553) (lf 16174948553)) (node (lf 139104933028053) (lf 1098976173398310950) (lf 139104933028053) (lf 139104933028053)) (lf 3342709))) (node (node (node (lf 1188989885655154692) (lf 918828887084392492) (lf 1188989885655154692) (lf 1188989885655154692)) (node (lf 12819292339) (lf 9150666020136072118318) (lf 12819292339) (lf 12819292339)) (node (lf 67626072694811) (lf 9002704739286475030540) (lf 67626072694811) (lf 67626072694811)) (lf 8389566525)) (node (node (lf 14429708441) (lf 8043483056850111528976) (lf 14429708441) (lf 14429708441)) (node (lf 16980091053) (lf 9150566955237920948296) (lf 16980091053) (lf 16980091053)) (node (lf 761945) (lf 115454224154638) (lf 761945) (lf 761945)) (lf 3522841)) (node (node (lf 319523) (lf 7895981168451274506268) (lf 319523) (lf 319523)) (node (lf 15638143177) (lf 111061479538702) (lf 15638143177) (lf 15638143177)) (node (lf 7583932461) (lf 9076707896060143026202) (lf 7583932461) (lf 7583932461)) (lf 3293515)) (node (node (lf 3288719377) (lf 9150485867354883948574) (lf 3288719377) (lf 3288719377)) (node (lf 1744981) (lf 141303753916454) (lf 1744981) (lf 1744981)) (node (lf 66528440148023) (lf 1099005860212703270) (lf 66528440148023) (lf 66528440148023)) (lf 3187075))) (node (node (node (lf 80999653353768227677749252) (lf 918834384642424867) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12416639145) (lf 9371846809433940754486) (lf 12416639145) (lf 12416639145)) (node (lf 8191345281055680184474) (lf 1098955282677284876) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 17114783967)) (node (node (lf 32437673631771) (lf 9297969740255699828752) (lf 32437673631771) (lf 32437673631771)) (node (lf 12819292335) (lf 9372062995410194464846) (lf 12819292335) (lf 12819292335)) (node (lf 1712289) (lf 135247849635854) (lf 1712289) (lf 1712289)) (lf 3260709)) (node (node (lf 30239724216359) (lf 9150422815860589019164) (lf 30239724216359) (lf 30239724216359)) (node (lf 14027432139) (lf 1157522971104264218) (lf 14027432139) (lf 14027432139)) (node (lf 131956832059566) (lf 1125990074983694372) (lf 131956832059566) (lf 131956832059566)) (lf 3440987)) (node (node (lf 16174686353) (lf 9372062969021915398174) (lf 16174686353) (lf 16174686353)) (node (lf 16443482325) (lf 115459526115398) (lf 16443482325) (lf 16443482325)) (node (lf 9372058511608756486326) (lf 9224317890641246437426) (lf 9372058511608756486326) (lf 9372058511608756486326)) (lf 3539327))) (node (node (node (lf 43433863553039) (lf 1135019264605519939) (lf 43433863553039) (lf 43433863553039)) (node (lf 11585104751533025091634) (lf 9150485882748046737466) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 14832853197) (lf 9224281840953506480140) (lf 14832853197) (lf 14832853197)) (lf 3252619)) (node (node (lf 119859250954395) (lf 6862891440528599253016) (lf 119859250954395) (lf 119859250954395)) (node (lf 1548465) (lf 9372081032898448162936) (lf 1548465) (lf 1548465)) (node (lf 16577798375) (lf 738675003834531866) (lf 16577798375) (lf 16577798375)) (lf 3195187)) (node (node (lf 128104984289445) (lf 6862945487022662680606) (lf 128104984289445) (lf 128104984289445)) (node (lf 1712209) (lf 90168610832420) (lf 1712209) (lf 1712209)) (node (lf 16577880243) (lf 9076707901557701165092) (lf 16577880243) (lf 16577880243)) (lf 3309929)) (node (node (lf 64325524299827) (lf 8043681228427855724584) (lf 64325524299827) (lf 64325524299827)) (node (lf 16577716439) (lf 1126010968322555978) (lf 16577716439) (lf 16577716439)) (node (lf 2056315) (lf 1108013059601662022) (lf 2056315) (lf 2056315)) (lf 981863889644314640)))) (node (node (node (node (lf 106501) (lf 1134993975838007326) (lf 106501) (lf 106501)) (node (lf 1499191) (lf 9150512896649229615148) (lf 1499191) (lf 1499191)) (node (lf 14564270233) (lf 909804095508955148) (lf 14564270233) (lf 14564270233)) (lf 140204578660539)) (node (node (lf 936845490254913676) (lf 1135043453861691459) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 4094074909) (lf 9371864833728054919240) (lf 4094074909) (lf 4094074909)) (node (lf 14967070935) (lf 90162503909390) (lf 14967070935) (lf 14967070935)) (lf 3293453)) (node (node (lf 14966579355) (lf 6862900449926877265948) (lf 14966579355) (lf 14966579355)) (node (lf 15302557900) (lf 1157562552583929868) (lf 15302557900) (lf 15302557900)) (node (lf 8855486620552901755048) (lf 8560090975604278968346) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3522881)) (node (node (lf 11611185293) (lf 9371765731446508404766) (lf 11611185293) (lf 11611185293)) (node (lf 50033618231379) (lf 97865192325158) (lf 50033618231379) (lf 50033618231379)) (node (lf 139104664461525) (lf 115454224416806) (lf 139104664461525) (lf 139104664461525)) (lf 3252619))) (node (node (node (lf 1812045835) (lf 1116987273641484332) (lf 1812045835) (lf 1812045835)) (node (lf 1515577) (lf 9371765743541136310324) (lf 1515577) (lf 1515577)) (node (lf 138003542139091) (lf 738667309400621068) (lf 138003542139091) (lf 138003542139091)) (lf 9445872513900345000124)) (node (node (lf 1499295) (lf 6862900443329807499280) (lf 1499295) (lf 1499295)) (node (lf 4228341791) (lf 9372062992111659581512) (lf 4228341791) (lf 4228341791)) (node (lf 1827033) (lf 137447141064718) (lf 1827033) (lf 1827033)) (lf 3293467)) (node (node (lf 88253503491431971867082756) (lf 8043564128240474112028) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 99740291179273090748661770) (lf 127554154201102) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1639371844128178220) (lf 9076743924857162055706) (lf 1639371844128178220) (lf 1639371844128178220)) (lf 3457359)) (node (node (lf 3288670225) (lf 9150512888952648220702) (lf 3288670225) (lf 3288670225)) (node (lf 12544308438262711230546) (lf 141299190120498) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 1684412239320891446) (lf 1126034055449444390) (lf 1684412239320891446) (lf 1684412239320891446)) (lf 3342715))) (node (node (node (lf 95118293082253) (lf 981886979388424227) (lf 95118293082253) (lf 95118293082253)) (node (lf 12416622745) (lf 9298122883533751631926) (lf 12416622745) (lf 12416622745)) (node (lf 9224371956382669815962) (lf 7453286323483111211020) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 1056895)) (node (node (lf 50031738724379) (lf 9297996761853464100880) (lf 50031738724379) (lf 50031738724379)) (node (lf 17114325167) (lf 9371927891819419615318) (lf 17114325167) (lf 17114325167)) (node (lf 194620672196642) (lf 1098989367538040846) (lf 194620672196642) (lf 194620672196642)) (lf 3211559)) (node (node (lf 1324087979945549858) (lf 8043699236229295472668) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 121509793849485) (lf 1157536165243994138) (lf 121509793849485) (lf 121509793849485)) (node (lf 7584161873) (lf 8560090981101837107236) (lf 7584161873) (lf 7584161873)) (lf 3440993)) (node (node (lf 1378133375302656034) (lf 9150368779262130241576) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 52232641470535) (lf 141303619682374) (lf 52232641470535) (lf 52232641470535)) (node (lf 66528440393785) (lf 9224471013028577312818) (lf 66528440393785) (lf 66528440393785)) (lf 756683904920084496))) (node (node (node (lf 9961448981879765196810) (lf 1135020364117164099) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 138001394393267) (lf 9371864826031473524794) (lf 138001394393267) (lf 138001394393267)) (node (lf 16980353237) (lf 9003056020057410568204) (lf 16980353237) (lf 16980353237)) (lf 3318163)) (node (node (lf 85837127663781805736280076) (lf 6862900447727854010392) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1515681) (lf 141303753916449) (lf 1515681) (lf 1515681)) (node (lf 66528037642281) (lf 7748371185964799000602) (lf 66528037642281) (lf 66528037642281)) (lf 3326259)) (node (node (lf 127555161366692) (lf 6862963501421172195358) (lf 127555161366692) (lf 127555161366692)) (node (lf 5436448841) (lf 90170758578212) (lf 5436448841) (lf 5436448841)) (node (lf 9224480056519836713138) (lf 9076743930354720194596) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3260781)) (node (node (lf 11363716799950966136882) (lf 9371864816135868874792) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 5973401673) (lf 1098993768604794962) (lf 5973401673) (lf 5973401673)) (node (lf 68727732002907) (lf 8560235117180634153034) (lf 68727732002907) (lf 68727732002907)) (lf 1134986279256612880)))) (node (node (node (node (lf 4899086341) (lf 918826688061136936) (lf 4899086341) (lf 4899086341)) (node (lf 65425170161715) (lf 9150404811357684154414) (lf 65425170161715) (lf 65425170161715)) (node (lf 51133398278171) (lf 1107962482066046988) (lf 51133398278171) (lf 51133398278171)) (lf 1144052860663316666)) (node (node (lf 14295670941) (lf 6862873421732043227152) (lf 14295670941) (lf 14295670941)) (node (lf 8389107741) (lf 9298086864632337252424) (lf 8389107741) (lf 8389107741)) (node (lf 14967038159) (lf 945846087204503566) (lf 14967038159) (lf 14967038159)) (lf 3244303)) (node (node (lf 270365) (lf 7895918118056491204636) (lf 270365) (lf 270365)) (node (lf 1468220762355195970) (lf 90170758299662) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 1007723) (lf 945840589646643226) (lf 1007723) (lf 1007723)) (lf 3227975)) (node (node (lf 1433647) (lf 7822257243650597011486) (lf 1433647) (lf 1433647)) (node (lf 1522266157846519874) (lf 111055640772641) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 9298276040563618513076) (lf 945866977925742630) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 3375481))) (node (node (node (lf 5033385995) (lf 927837185984806947) (lf 5033385995) (lf 5033385995)) (node (lf 8120639543) (lf 8855419039062914973748) (lf 8120639543) (lf 8120639543)) (node (lf 122610245066907) (lf 9002749775282748817420) (lf 122610245066907) (lf 122610245066907)) (lf 14093889002893577470046)) (node (node (lf 117659959279768) (lf 8855148803294062952464) (lf 117659959279768) (lf 117659959279768)) (node (lf 8523341879) (lf 9298140910026889052236) (lf 8523341879) (lf 8523341879)) (node (lf 1810649) (lf 1044932977064558606) (lf 1810649) (lf 1810649)) (lf 3473693)) (node (node (lf 10773132750418740527108) (lf 9150404801462079504412) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 119860593524939) (lf 135250735710222) (lf 119860593524939) (lf 119860593524939)) (node (lf 17114734767) (lf 9224480007033692536858) (lf 17114734767) (lf 17114734767)) (lf 3277139)) (node (node (lf 11879702697) (lf 8855419026968287068190) (lf 11879702697) (lf 11879702697)) (node (lf 14832804051) (lf 1157540564901183538) (lf 14832804051) (lf 14832804051)) (node (lf 140204444672183) (lf 1044932977064722482) (lf 140204444672183) (lf 140204444672183)) (lf 3506557))) (node (node (node (lf 94568470151309) (lf 1135017065582231619) (lf 94568470151309) (lf 94568470151309)) (node (lf 16711622809) (lf 9150666024534118629430) (lf 16711622809) (lf 16711622809)) (node (lf 8389369947) (lf 9224173754562449391628) (lf 8389369947) (lf 8389369947)) (lf 2105599)) (node (node (lf 10404369013426366930954) (lf 9298077826646756917264) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 1056831) (lf 9150666044325327929434) (lf 1056831) (lf 1056831)) (node (lf 16242229476) (lf 1098993765584617486) (lf 16242229476) (lf 16242229476)) (lf 3326247)) (node (node (lf 2751782949) (lf 8043735265026314502172) (lf 2751782949) (lf 2751782949)) (node (lf 1695823) (lf 1157552657918656538) (lf 1695823) (lf 1695823)) (node (lf 16174948529) (lf 945846087204782116) (lf 16174948529) (lf 16174948529)) (lf 3162467)) (node (node (lf 133603213631667) (lf 9371765736944066543656) (lf 133603213631667) (lf 133603213631667)) (node (lf 103367511432038939215151174) (lf 945866983227408458) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 113643749955257345633878072) (lf 1098989367538040902) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 783705504496336912))) (node (node (node (lf 1187857) (lf 1135024762163740707) (lf 1187857) (lf 1187857)) (node (lf 12819325083) (lf 8043744288718243676218) (lf 12819325083) (lf 12819325083)) (node (lf 16980353181) (lf 9224470992137856385036) (lf 16980353181) (lf 16980353181)) (lf 3449251)) (node (node (lf 121506572230797) (lf 9150296712871999160344) (lf 121506572230797) (lf 121506572230797)) (node (lf 2105505) (lf 88520081588236) (lf 2105505) (lf 2105505)) (node (lf 1621361844068098088) (lf 9224110711864247484442) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3424567)) (node (node (lf 12550791341) (lf 8043564129339985739806) (lf 12550791341) (lf 12550791341)) (node (lf 7583965201) (lf 945846087204503585) (lf 7583965201) (lf 7583965201)) (node (lf 66528305913909) (lf 9224416962136467374116) (lf 66528305913909) (lf 66528305913909)) (lf 3375473)) (node (node (lf 134702591025331) (lf 8855401018067335692328) (lf 134702591025331) (lf 134702591025331)) (node (lf 5973385241) (lf 1157562557281550418) (lf 5973385241) (lf 5973385241)) (node (lf 69827243630651) (lf 9003056054142271029322) (lf 69827243630651) (lf 69827243630651)) (lf 783709902542848024)))) (node (node (node (node (lf 4899151889) (lf 1116985074618228776) (lf 4899151889) (lf 4899151889)) (node (lf 11437512784544570728498) (lf 9371864819434403758126) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 52232909905947) (lf 693631313126834188) (lf 52232909905947) (lf 52232909905947)) (lf 8389615733)) (node (node (lf 14228553880) (lf 6198808649475800924176) (lf 14228553880) (lf 14228553880)) (node (lf 12685058221) (lf 9150548940839411433544) (lf 12685058221) (lf 12685058221)) (node (lf 14966972575) (lf 1125990074983677966) (lf 14966972575) (lf 14966972575)) (lf 3522833)) (node (node (lf 1319069) (lf 9297870667660967264284) (lf 1319069) (lf 1319069)) (node (lf 57730333745223) (lf 97867339808782) (lf 57730333745223) (lf 57730333745223)) (node (lf 7584178221) (lf 1125984577425817626) (lf 7584178221) (lf 7584178221)) (lf 3162443)) (node (node (lf 1360121175547961358) (lf 9150422816960100646942) (lf 1360121175547961358) (lf 1360121175547961358)) (node (lf 119861130461395) (lf 141301337702438) (lf 119861130461395) (lf 119861130461395)) (node (lf 9298276040562678857908) (lf 1126010965704917030) (lf 9298276040562678857908) (lf 9298276040562678857908)) (lf 3473785))) (node (node (node (lf 24740957921293) (lf 918833285130903604) (lf 24740957921293) (lf 24740957921293)) (node (lf 3825541145) (lf 9150422830154240180278) (lf 3825541145) (lf 3825541145)) (node (lf 120410684874907) (lf 76970511876108) (lf 120410684874907) (lf 120410684874907)) (lf 14093889002893308837950)) (node (node (lf 1777817) (lf 7379454313390888255504) (lf 1777817) (lf 1777817)) (node (lf 12819325111) (lf 9372062994310682837068) (lf 12819325111) (lf 12819325111)) (node (lf 1777873) (lf 111055641034766) (lf 1777873) (lf 1777873)) (lf 3490079)) (node (node (lf 1026919682631073957) (lf 7822257242551085383708) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 1679437) (lf 738678859909857306) (lf 1679437) (lf 1679437)) (node (lf 15503843503) (lf 945846087204519972) (lf 15503843503) (lf 15503843503)) (lf 3424597)) (node (node (lf 11879686289) (lf 9150666011339979096094) (lf 11879686289) (lf 11879686289)) (node (lf 16443416787) (lf 1125997774183022642) (lf 16443416787) (lf 16443416787)) (node (lf 9372063017957968363702) (lf 8560199075189475590194) (lf 9372063017957968363702) (lf 9372063017957968363702)) (lf 3408255))) (node (node (node (lf 112161730035853) (lf 1080976068271767587) (lf 112161730035853) (lf 112161730035853)) (node (lf 67624193450035) (lf 9372080996614564446262) (lf 67624193450035) (lf 67624193450035)) (node (lf 8389369933) (lf 1125976880844423180) (lf 8389369933) (lf 8389369933)) (lf 3162371)) (node (node (lf 120409073901723) (lf 9372026932528314974224) (lf 120409073901723) (lf 120409073901723)) (node (lf 1564849) (lf 9372081016405773746266) (lf 1564849) (lf 1564849)) (node (lf 2007269) (lf 1126027458379579406) (lf 2007269) (lf 2007269)) (lf 3440943)) (node (node (lf 7046766631) (lf 9298140883638609985564) (lf 7046766631) (lf 7046766631)) (node (lf 12322848423588720590862) (lf 1125988427864424474) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 16443662547) (lf 1125990074983956516) (lf 16443662547) (lf 16443662547)) (lf 3309923)) (node (node (lf 133053390684339) (lf 8855274917277769089064) (lf 133053390684339) (lf 133053390684339)) (node (lf 14564384979) (lf 1098989367538040865) (lf 14564384979) (lf 14564384979)) (node (lf 9445854497302812360920) (lf 1098993765584617542) (lf 9445854497302812360920) (lf 9445854497302812360920)) (lf 927820693310300176))) (node (node (node (lf 3288473615) (lf 1117012562409111587) (lf 3288473615) (lf 3288473615)) (node (lf 138001260109979) (lf 8855419042361449857082) (lf 138001260109979) (lf 138001260109979)) (node (lf 8523604059) (lf 801725399422943246) (lf 8523604059) (lf 8523604059)) (lf 3178761)) (node (node (lf 1302559) (lf 8043618169236979400728) (lf 1302559) (lf 1302559)) (node (lf 680003) (lf 88520081850380) (lf 680003) (lf 680003)) (node (lf 128108608430249) (lf 945840589646381082) (lf 128108608430249) (lf 128108608430249)) (lf 3391803)) (node (node (lf 1523886) (lf 6862999530218191224862) (lf 1523886) (lf 1523886)) (node (lf 14027448465) (lf 1044925284308811812) (lf 14027448465) (lf 14027448465)) (node (lf 1675405039931916340) (lf 97861232902182) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 3539313)) (node (node (lf 134702322573477) (lf 9298239969427482083368) (lf 134702322573477) (lf 134702322573477)) (node (lf 14564384981) (lf 1157562558757945448) (lf 14564384981) (lf 14564384981)) (node (lf 13946306041455445884986) (lf 9224471026222716846154) (lf 13946306041455445884986) (lf 13946306041455445884986)) (lf 837755297094647836))))) (node (node (node (node (node (lf 286731) (lf 927828389891694622) (lf 286731) (lf 286731)) (node (lf 16443220149) (lf 9371765739143089799212) (lf 16443220149) (lf 16443220149)) (node (lf 16711885013) (lf 76968364195852) (lf 16711885013) (lf 16711885013)) (lf 139105067032763)) (node (node (lf 114359947894924) (lf 1117024657037197379) (lf 114359947894924) (lf 114359947894924)) (node (lf 4094124061) (lf 9298276008120105762874) (lf 4094124061) (lf 4094124061)) (node (lf 8523604047) (lf 1098962979258581006) (lf 8523604047) (lf 8523604047)) (lf 3195149)) (node (node (lf 86441664369572614550798350) (lf 6346391615862070296604) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 14228750536) (lf 1157559254048997388) (lf 14228750536) (lf 14228750536)) (node (lf 136904835670185) (lf 801725400765317146) (lf 136904835670185) (lf 136904835670185)) (lf 3440961)) (node (node (lf 11879686309) (lf 8043600158137004769310) (lf 11879686309) (lf 11879686309)) (node (lf 14027399313) (lf 1157562554194542628) (lf 14027399313) (lf 14027399313)) (node (lf 139104933028021) (lf 1107983372787269670) (lf 139104933028021) (lf 139104933028021)) (lf 3162487))) (node (node (node (lf 1188989886728896516) (lf 981879282806915107) (lf 1188989886728896516) (lf 1188989886728896516)) (node (lf 16577388723) (lf 9372026949020989390894) (lf 16577388723) (lf 16577388723)) (node (lf 67626072629275) (lf 9076491715581447454732) (lf 67626072629275) (lf 67626072629275)) (lf 114852675792889672658288700)) (node (node (lf 1499289) (lf 6198817656675055681552) (lf 1499289) (lf 1499289)) (node (lf 16980091037) (lf 9298239987019668127816) (lf 16980091037) (lf 16980091037)) (node (lf 1056857) (lf 127550328455182) (lf 1056857) (lf 1056857)) (lf 3195163)) (node (node (lf 417827) (lf 8043555121041219354652) (lf 417827) (lf 417827)) (node (lf 127557846040777) (lf 141300800765966) (lf 127557846040777) (lf 127557846040777)) (node (lf 8389238829) (lf 9224281848650087874586) (lf 8389238829) (lf 8389238829)) (lf 3342667)) (node (node (lf 7583703087) (lf 8043699237328807100446) (lf 7583703087) (lf 7583703087)) (node (lf 64327403610195) (lf 137449758998566) (lf 64327403610195) (lf 64327403610195)) (node (lf 69826975031351) (lf 1108013059601661990) (lf 69826975031351) (lf 69826975031351)) (lf 3219847))) (node (node (node (lf 81000834017446539126980612) (lf 927841584031383587) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12416639129) (lf 9371864823832450269238) (lf 12416639129) (lf 12416639129)) (node (lf 9224371956933029675162) (lf 1107962482066243596) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 17114783935)) (node (node (lf 50029859676187) (lf 9371765723749927010320) (lf 50029859676187) (lf 50029859676187)) (node (lf 12819292319) (lf 9372081009808703979598) (lf 12819292319) (lf 12819292319)) (node (lf 9445732885817342951584) (lf 137447141326862) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3309861)) (node (node (lf 10846928735012546469922) (lf 9297996768450533867548) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 114912724082829) (lf 88521021374490) (lf 114912724082829) (lf 114912724082829)) (node (lf 139654084542638) (lf 801730898323456036) (lf 139654084542638) (lf 139654084542638)) (lf 3318163)) (node (node (lf 1466419) (lf 9372080983420424912926) (lf 1466419) (lf 1466419)) (node (lf 1810645) (lf 115457378631750) (lf 1810645) (lf 1810645)) (node (lf 2039929) (lf 9003056040948131495986) (lf 2039929) (lf 2039929)) (lf 684626310546522128))) (node (node (node (lf 25840603750411) (lf 1144026463994478627) (lf 25840603750411) (lf 25840603750411)) (node (lf 11585104751533025091610) (lf 8043699252721969889338) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 16980353243) (lf 8560235083095773691916) (lf 16980353243) (lf 16980353243)) (lf 3260675)) (node (node (lf 119859250970779) (lf 8043483061248158040088) (lf 119859250970779) (lf 119859250970779)) (node (lf 1548449) (lf 88521021857818) (lf 1548449) (lf 1548449)) (node (lf 2023655) (lf 6567779565245240213530) (lf 2023655) (lf 2023655)) (lf 3227955)) (node (node (lf 128105521160357) (lf 7379454321087469649950) (lf 128105521160357) (lf 128105521160357)) (node (lf 5436465225) (lf 141298250334244) (lf 5436465225) (lf 5436465225)) (node (lf 16846315731) (lf 9224281854147646013476) (lf 16846315731) (lf 16846315731)) (lf 3342697)) (node (node (lf 64324987412517) (lf 9150485872852442087464) (lf 64324987412517) (lf 64324987412517)) (node (lf 1108007568621101266) (lf 1157562556744679498) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 69827377979499) (lf 1108019656671526982) (lf 69827377979499) (lf 69827377979499)) (lf 1080943082922598416)))) (node (node (node (node (lf 303109) (lf 774711499381112872) (lf 303109) (lf 303109)) (node (lf 31339772796967) (lf 9150548925446248644652) (lf 31339772796967) (lf 31339772796967)) (node (lf 16711884953) (lf 945832893064790028) (lf 16711884953) (lf 16711884953)) (lf 138005018534075)) (node (node (lf 12147990681) (lf 5756068777307456864272) (lf 12147990681) (lf 12147990681)) (node (lf 8389107765) (lf 7896134315027861192776) (lf 8389107765) (lf 8389107765)) (node (lf 14967070927) (lf 801730896981164046) (lf 14967070927) (lf 14967070927)) (lf 3326221)) (node (node (lf 999903581619609754) (lf 7379409283991684235292) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 47834058006599) (lf 88521021014030) (lf 47834058006599) (lf 47834058006599)) (node (lf 9150634525732254580904) (lf 9076599809669085937690) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3547567)) (node (node (lf 12684992653) (lf 7379535385880762466334) (lf 12684992653) (lf 12684992653)) (node (lf 12470404365078758056002) (lf 141299189956646) (lf 12470404365078758056002) (lf 12470404365078758056002)) (node (lf 139104664461493) (lf 127550328717350) (lf 139104664461493) (lf 139104664461493)) (lf 3277175))) (node (node (node (lf 5033271307) (lf 1135001672419213347) (lf 5033271307) (lf 5033271307)) (node (lf 3825655861) (lf 8043618184630142189620) (lf 3825655861) (lf 3825655861)) (node (lf 138003542139083) (lf 7453223273088327909388) (lf 138003542139083) (lf 138003542139083)) (lf 1153060609606779068)) (node (node (lf 1761439) (lf 7600770206279531741200) (lf 1761439) (lf 1761439)) (node (lf 8523341883) (lf 9372081006510169096264) (lf 8523341883) (lf 8523341883)) (node (lf 1827025) (lf 97861232902158) (lf 1827025) (lf 1827025)) (lf 3375389)) (node (node (lf 10773132750418941878306) (lf 6862999529118679597084) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 99740291233316286277107722) (lf 141302814277646) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1639378441197944876) (lf 9224317877447106904090) (lf 1639378441197944876) (lf 1639378441197944876)) (lf 3490127)) (node (node (lf 7583703081) (lf 9298086841542593069086) (lf 7583703081) (lf 7583703081)) (node (lf 1531287651155116117) (lf 909824992068845618) (lf 1531287651155116117) (lf 1531287651155116117)) (node (lf 1684415537855774774) (lf 1126035154961088550) (lf 1684415537855774774) (lf 1684415537855774774)) (lf 3391869))) (node (node (node (lf 112710479126669) (lf 1080973869248479299) (lf 112710479126669) (lf 112710479126669)) (node (lf 16711622837) (lf 9150566945342316298294) (lf 16711622837) (lf 16711622837)) (node (lf 1810525) (lf 7748434228663000907788) (lf 1810525) (lf 1810525)) (lf 1056893)) (node (node (lf 50029859659787) (lf 9371783738148436525072) (lf 50029859659787) (lf 50029859659787)) (node (lf 17114325151) (lf 9150666042126304673878) (lf 17114325151) (lf 17114325151)) (node (lf 1892581) (lf 1107996566926999566) (lf 1892581) (lf 1892581)) (lf 3227943)) (node (node (lf 1324087980348203042) (lf 9150503880653881835548) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 14027432077) (lf 945844442769276954) (lf 14027432077) (lf 14027432077)) (node (lf 7584161841) (lf 9076599815166644076580) (lf 7584161841) (lf 7584161841)) (lf 3490145)) (node (node (lf 1378133375436873762) (lf 7379517376979811090472) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 65427317907539) (lf 141303753916486) (lf 65427317907539) (lf 65427317907539)) (node (lf 66528306077785) (lf 9224480020227832070194) (lf 66528306077785) (lf 66528306077785)) (lf 756683906732064784))) (node (node (node (lf 9961593097067841052682) (lf 1117009263874179139) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 12685107355) (lf 8043708259921224646714) (lf 12685107355) (lf 12685107355)) (node (lf 14832803997) (lf 9076842996352382992396) (lf 14832803997) (lf 14832803997)) (lf 3326211)) (node (node (lf 10478164998020239958028) (lf 7600770210677578252312) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 2105529) (lf 137449759055994) (lf 2105529) (lf 2105529)) (node (lf 62129453998121) (lf 8560027925209495666714) (lf 62129453998121) (lf 62129453998121)) (lf 3391797)) (node (node (lf 127555698237604) (lf 8043555122140730982430) (lf 127555698237604) (lf 127555698237604)) (node (lf 5436448785) (lf 90168611094564) (lf 5436448785) (lf 5436448785)) (node (lf 2007157) (lf 9224317882944665042980) (lf 2007157) (lf 2007157)) (lf 3309933)) (node (node (lf 11363716799950966136868) (lf 8855364989270316662824) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 8120901719) (lf 1157559258746617938) (lf 8120901719) (lf 8120901719)) (node (lf 68727732002875) (lf 9002956974950468698186) (lf 68727732002875) (lf 68727732002875)) (lf 1143993478645309456)))) (node (node (node (node (lf 4899151877) (lf 981877083783626787) (lf 4899151877) (lf 4899151877)) (node (lf 65424633258023) (lf 8043618181331607306286) (lf 65424633258023) (lf 65424633258023)) (node (lf 67626206978075) (lf 6051225687487578062860) (lf 67626206978075) (lf 67626206978075)) (lf 1135045111048782010)) (node (node (lf 12080873624) (lf 7600743184681767469072) (lf 12080873624) (lf 12080873624)) (node (lf 12685107381) (lf 9298113886230101524552) (lf 12685107381) (lf 12685107381)) (node (lf 17114587351) (lf 1044925280483049486) (lf 17114587351) (lf 17114587351)) (lf 3293455)) (node (node (lf 270361) (lf 8043492070646436053020) (lf 270361) (lf 270361)) (node (lf 1468220762757849154) (lf 10804838414) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 876619) (lf 1044919782925189146) (lf 876619) (lf 876619)) (lf 3260743)) (node (node (lf 26941189316623) (lf 7896044219945569435678) (lf 26941189316623) (lf 26941189316623)) (node (lf 120410953392339) (lf 111061479538726) (lf 120410953392339) (lf 120410953392339)) (node (lf 9298276040563618382004) (lf 1044946171204288550) (lf 9298276040563618382004) (lf 9298276040563618382004)) (lf 3408249))) (node (node (node (lf 1155085) (lf 954858784151855150) (lf 1155085) (lf 1155085)) (node (lf 3825639465) (lf 9298140896832749518900) (lf 3825639465) (lf 3825639465)) (node (lf 138003676356811) (lf 9076536751577721241612) (lf 138003676356811) (lf 138003676356811)) (lf 14093889002893577470014)) (node (node (lf 1253401) (lf 9150296708473952649232) (lf 1253401) (lf 1253401)) (node (lf 4228243487) (lf 9371927886321861476428) (lf 4228243487) (lf 4228243487)) (node (lf 1810641) (lf 1098976173398310926) (lf 1810641) (lf 1810641)) (lf 3490077)) (node (node (lf 99517413531813) (lf 9371765730346996776988) (lf 99517413531813) (lf 99517413531813)) (node (lf 13826097355) (lf 141303753916430) (lf 13826097355) (lf 13826097355)) (node (lf 16174932143) (lf 801730896981180452) (lf 16174932143) (lf 16174932143)) (lf 3293523)) (node (node (lf 11879702673) (lf 9150566932148176764958) (lf 11879702673) (lf 11879702673)) (node (lf 14832804051) (lf 1157552659529269298) (lf 14832804051) (lf 14832804051)) (node (lf 136905775308983) (lf 1098976173398474802) (lf 136905775308983) (lf 136905775308983)) (lf 3539325))) (node (node (node (lf 112160656195725) (lf 927853678659469347) (lf 112160656195725) (lf 112160656195725)) (node (lf 1531963) (lf 9372026953419035902006) (lf 1531963) (lf 1531963)) (node (lf 6241869853) (lf 909804095509413900) (lf 6241869853) (lf 6241869853)) (lf 2105597)) (node (node (lf 10404369013426501148682) (lf 9371864802941729341456) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 96718788214909369626001440) (lf 9298239996915272777818) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 16443580645) (lf 1108000964973576206) (lf 16443580645) (lf 16443580645)) (lf 3391789)) (node (node (lf 57727112241189) (lf 8043744272225569259548) (lf 57727112241189) (lf 57727112241189)) (node (lf 44535523139655) (lf 1098966830100152346) (lf 44535523139655) (lf 44535523139655)) (node (lf 1153054011328954544) (lf 1044925280483328036) (lf 1153054011328954544) (lf 1153054011328954544)) (lf 3195235)) (node (node (lf 102266796671155) (lf 7379535391378320605224) (lf 102266796671155) (lf 102266796671155)) (node (lf 12617996333166656897094) (lf 1157540566511796298) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 136905775554793) (lf 1107996566926999622) (lf 136905775554793) (lf 136905775554793)) (lf 819734300642795536))) (node (node (node (lf 1140973581) (lf 1135024762163740739) (lf 1140973581) (lf 1140973581)) (node (lf 16845889723) (lf 9150548933142830039098) (lf 16845889723) (lf 16845889723)) (node (lf 1826911) (lf 9224479999337111142412) (lf 1826911) (lf 1826911)) (lf 3482023)) (node (node (lf 12684861581) (lf 9297870665461944008728) (lf 12684861581) (lf 12684861581)) (node (lf 9445588753034933305504) (lf 141296639721484) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1621357445551554600) (lf 801725399423041562) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3473719)) (node (node (lf 12483674284) (lf 8855220868584682405918) (lf 12483674284) (lf 12483674284)) (node (lf 14027448525) (lf 945846092506480676) (lf 14027448525) (lf 14027448525)) (node (lf 68727329169461) (lf 9076897052742051069988) (lf 68727329169461) (lf 68727329169461)) (lf 3457393)) (node (node (lf 103915996995749) (lf 9150548923247225389096) (lf 103915996995749) (lf 103915996995749)) (node (lf 8120901705) (lf 1157559260223012968) (lf 8120901705) (lf 8120901705)) (node (lf 69827243499579) (lf 9076843030437243453514) (lf 69827243499579) (lf 69827243499579)) (lf 981868287690563608)))) (node (node (node (node (lf 4899282961) (lf 1134999473396146216) (lf 4899282961) (lf 4899282961)) (node (lf 12416639155) (lf 8855401021365870575662) (lf 12416639155) (lf 12416639155)) (node (lf 67626341195803) (lf 7453178237092054122508) (lf 67626341195803) (lf 67626341195803)) (lf 68727732084797)) (node (node (lf 14228553884) (lf 6862891436130552741904) (lf 14228553884) (lf 14228553884)) (node (lf 12685058205) (lf 9298122893429356281928) (lf 12685058205) (lf 12685058205)) (node (lf 17114587295) (lf 97859890626574) (lf 17114587295) (lf 17114587295)) (lf 3408153)) (node (node (lf 1319065) (lf 9371657643955939688476) (lf 1319065) (lf 1319065)) (node (lf 7047028807) (lf 141299189956622) (lf 7047028807) (lf 7047028807)) (node (lf 8389484621) (lf 7748542322750639390746) (lf 8389484621) (lf 8389484621)) (lf 3195211)) (node (node (lf 1450159) (lf 9297996769550045495326) (lf 1450159) (lf 1450159)) (node (lf 133055269994707) (lf 141302814277670) (lf 133055269994707) (lf 133055269994707)) (node (lf 2023543) (lf 1044950569250865190) (lf 2023543) (lf 2023543)) (lf 3506553))) (node (node (node (lf 42333143965709) (lf 981883680853491747) (lf 42333143965709) (lf 42333143965709)) (node (lf 8120639529) (lf 9297996782744185028662) (lf 8120639529) (lf 8120639529)) (node (lf 138003407855771) (lf 909804095509151756) (lf 138003407855771) (lf 138003407855771)) (lf 17114816759)) (node (node (lf 14564139161) (lf 8043537100045640073232) (lf 14564139161) (lf 14564139161)) (node (lf 12819325103) (lf 9372081008709192351820) (lf 12819325103) (lf 12819325103)) (node (lf 2105561) (lf 115454224416782) (lf 2105561) (lf 2105561)) (lf 3178789)) (node (node (lf 125355869667493) (lf 7896044218846057807900) (lf 125355869667493) (lf 125355869667493)) (node (lf 5167996941) (lf 88521021112346) (lf 5167996941) (lf 5167996941)) (node (lf 17114456239) (lf 1044925280483065892) (lf 17114456239) (lf 17114456239)) (lf 3539285)) (node (node (lf 16174686381) (lf 9298239963929923944478) (lf 16174686381) (lf 16174686381)) (node (lf 16443449557) (lf 1157562555134066738) (lf 16443449557) (lf 16443449557)) (node (lf 9372063017957968232630) (lf 9002920932959310135346) (lf 9372063017957968232630) (lf 9372063017957968232630)) (lf 3441023))) (node (node (node (lf 25839664226315) (lf 1080976068271767619) (lf 25839664226315) (lf 25839664226315)) (node (lf 67624193450011) (lf 7896107285733515526202) (lf 67624193450011) (lf 67624193450011)) (node (lf 6241755165) (lf 7748542315054057996300) (lf 6241755165) (lf 6241755165)) (lf 3195139)) (node (node (lf 102265185861787) (lf 9372080975723843518480) (lf 102265185861787) (lf 102265185861787)) (node (lf 1564833) (lf 9298276037806919712880) (lf 1564833) (lf 1564833)) (node (lf 16443547813) (lf 1108019656671526926) (lf 16443547813) (lf 16443547813)) (lf 3457327)) (node (node (lf 7046766629) (lf 9371927859933582409756) (lf 7046766629) (lf 7046766629)) (node (lf 14027448523) (lf 1157562553523453978) (lf 14027448523) (lf 14027448523)) (node (lf 16443662515) (lf 7748542328248197529636) (lf 16443662515) (lf 16443662515)) (lf 3342691)) (node (node (lf 133053390700723) (lf 9150422822457658785832) (lf 133053390700723) (lf 133053390700723)) (node (lf 16577667287) (lf 1157559258209747018) (lf 16577667287) (lf 16577667287)) (node (lf 9445854497302812229816) (lf 1108000964973576262) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 963849490866135056))) (node (node (node (lf 5435957263) (lf 1135026961187029027) (lf 5435957263) (lf 5435957263)) (node (lf 16845856923) (lf 9150566947541339553850) (lf 16845856923) (lf 16845856923)) (node (lf 6376087583) (lf 84667093172238) (lf 6376087583) (lf 6376087583)) (lf 3211529)) (node (node (lf 34636696870927) (lf 9371864807339775852568) (lf 34636696870927) (lf 34636696870927)) (node (lf 14295867593) (lf 141296639983628) (lf 14295867593) (lf 14295867593)) (node (lf 128108474212521) (lf 1044919782924927002) (lf 128108474212521) (lf 128108474212521)) (lf 3506491)) (node (node (lf 1417261) (lf 7527082316872943042590) (lf 1417261) (lf 1417261)) (node (lf 14027432137) (lf 1157552658589745188) (lf 14027432137) (lf 14027432137)) (node (lf 1675407238955171892) (lf 909824986230177830) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 3178869)) (node (node (lf 16443154611) (lf 9372026945722454507560) (lf 16443154611) (lf 16443154611)) (node (lf 14564384969) (lf 1157560360539963508) (lf 14564384969) (lf 14564384969)) (node (lf 13946297033705294348346) (lf 9224480033421971603530) (lf 13946297033705294348346) (lf 13946297033705294348346)) (lf 918820090991370268))))))
set_option maxRecDepth 524288 in
private def p29144 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3ad628385e2970f0af40be46f1970a2e1c17b46b381de07bc359879b0de13ace2b084d49d6304dc757c29d04153ab623886309d5707ec0ee4ea983f6025a753c56909a93a9603987329d470a547484ea189ce135274fc6cf1d3b1e3434a4e9b83f6076a74cc63f09ce171237dc7bb0df53a5e13d817c9d2b1934243863c9d27193431e4e918c9e118416b80ef0e0a3a3e3d886b09d1b194c2a882d70eee1de43844e8b87760e82744c7331d0f1e343d44e85831a0152741c4df09a91dd62b284d48e571dd43dd872a8ed31e943b44add9c9a052a515c7570999289e27385c0943b196c32b86551456289c2908a1c9517109457d49dd89860bd41798051011117e632b8655151617bc2fa85f915b9275e32d865913be275c27589dc9c7f158c71f4a8b8cae19547418a830bda2a2a741c5f30bce2a0201dc6570caa39a401d4e799cde0c4a73bc7470e31198e331800a8ce31b541ca86710e71398635f86ca9c970eec1cf4e3d8cb6196473b466d801619ae336866a9c7319c436a4be38daa0c5c353c6710e3500ee092865b0cb2195c32a803b0ac2139c30886131c7e15042dd85bd0822095c1aa83cb041a1a9c0e78e490dca2f2433082f90e260c5a353cbb5175a0e4e17e89248077196c32b8655097212c401d84cf09a215042a186110c26065412b86a71c7239e41c9844494ab1e9c34946a780762eec35384d917f11a9e32b865509a2184c12b86110822196c2678543032a1504092839317e2392c33486d102ba052a1c9c4c3096210ec1b1403b85c20bbc11581250cb6195c32a803b14aa15042a384d309c6065430886130822095c71e82f91c76085c5ad8b3717f200c43328be308762fc40ae814b0d9a198435386e50e6203540e6839301d2397e0f08e45874a027a332c2f906b2199271dc1251c76053a71ec411024a38f45e7843b042e2f0470585171c49295601d82e105de08ac32d86570caa0d5452a86150c22095c269855b0ace150c0ca81751c8a2f3c71cc125042e38e471a4e459d02398410b8e351c8a397a730c2f917fe2fe473981250e261c64330866d0dca1b4c716814b1cc22e0a740c2f9024a196c32c85090a160c640a883131cff052c737c7190e8e1b4a52ac35500760b84177822b0cb619642088a5508760ccc71e82f91cde2fc473f86610e260c4c18c831f17f2138c2844e7f8e6239f61c98e7b874a0c32737c2f9024a196c32b8655042e397c33086e5039e095c30984d30a8606540a786d30cda1c6418983190611397e17c81250cb619643668713029a0c5c189815107a20c64506851317d538f6092865b0cb22f245e782171c7a38d472f86e517961984271850b0d9a05440a64e3d824a195c32a82570c26156c0be8bcd032a38f40a786690da1397e10b81251c6a1b9433086cd1cbd295626184b106c5283632d865909de13c452a403b8cae19545dd8b450076156c3088411141a39e45d8803509aa138c7378bb69cf30d54208843b176a2eb457dc2fd15f5283632b86550076156c30884110cb2164c5dd81250cb612fc25885410a8e138c0ca8bad176e0be4506843b176a0f9c1e883950e621984366871302960c5473bc4ef09e22b3a506c4b909620ee4222403b97762d14092865b0cb2195c32a8bb900762ed42b386110c26104421d8bb1006a13542718bad176e1724737854702ea2c7c1ac8e29141a14945604e6f975a2ec417d83551cde1c7c73ac6610e2639ce18f83129cdf0bec28b833080772ee45dd8e73007610447374e7387162eec32d86590cae195425f84b10a82151c26984e30c262eb41f38bb702ea0f442e48acf141e148c5694e6f85fa0d545d68afb87a2249618b83950e431c4c3d3873080770bf45a281250cb6195c32a86150c22134c2a0854306aa06540ba8b1f006200ec7378bb10ccb145c70840738f1a1c8201dcb4500620d541c582fd177612fc25c84b105ea0ba419c834b01f62bec5d683e707a20c5c38987150cc2199432f87310d2a002c1ca807300e2031c01d89248cbb19740054e71831a050a71ac1251c6939be5d88423168939b62918a069cd719a471946c98ce21b22734c5691ccf09ec3094e6586960c32731c2fd0725385e0058e17026939860a8813e9cbf05740a64e5d87a2392272dc1710281396617e85730ae2073472383929caf1d1c39b4e539ca6133272ac4cd0726394e3ad8e518ee61cd2727c2f9063e0c5271ec2fd0cb2195c3748735039638f41c94e4d899a1b343d387569c970bf432c86570dd21cd40e6839303c20e942cb8bff1c5a13845c14e4985fa0e540e78e478e6e1d1c3754e458f4e1b92721c1570299390609282171c4b133471281ce9c7f196432a83e30b7538f62ba857714b138ee36686610dca073a71cc14f1c6f38343724e35842e073a719c75b099938c637186bf8f4a1afa717ce2d1c4a1332716c1e703991a163d286849c570eec04f4e2985f6145c70e4e27839a38963ad8e238ee61ba2710c32f1c3f002c390878d0cc528a62d38a28958b169c2d28ac483fb196432b81fd0b29384670883308e4b1d1c3924b7396e6055c5ed4e1d865e384670887209c37384c38f4e1985f6133270bc6bf0f4a197270ac7571c271e9c3894e118cca383e3ac84cc9c1b1e9c3664e0b85f20bec5e04e09824a053a703c12703950e3e17e838e86e30dc40d784ef0aa1) (q (ReplayFast.packedGroup 6 0x44c11a82b307de121446e8461052a3a8c0408ef28df3195c32a865b15c6196457085710ae62b240498a388cf719ec37c46f38f761bca4f6c6570caa196c571865915c202443348ac90ae2195432c865b15c2029c05481ef0b7e2b442d28bfe93d73b3407646a38ea21a8a3bbc29501dd1bbe32d86550dde13ac3bb46ef8cb619543778aa893ab0bcc17785c2926f1ae43a448ff8d421e6c3a646b98f761ae23c4c7a70f11235e1308e248ccf199c005477789e227fa3adc4df02811bbe27689ea8cd3196432b8091011e165a0f6c65b0caa240c4ff80211551013602681cb87922632026c75b0cb6195455c8657157e148c50583f70eee013446b81190396071c33484e90cb22af432586ef15620fcc2b881ed0baa28c43cf808f0cf223fc434c6a301711dde1fb84c305ea0bcc04580568ddf19a427486590caa2af432b8abf0c96024404a88ff14620fec0f6c573051e07b42ea86ef0f621e5a3adc6590caa2af4120823511fe1ba605381ee83971ba40e5873585de0bcc0b446e98caa072c17782e9041628c432c8abd0cae2afc2b9865b0cd22ee43bb86b389b2142a34ec67b0d390fde17981cb0caa195c55f865b15720ba40c983f68cd3072c32c8655157a196c55c866913da13b45bf8155173d19a60e582f305de05ca0e5c6550cae2afc32d8ab907ee06340e54661822a1aca0e5c1cb0cb2195455e865b157213ac54684e9140d07ae26f82090285072e32a8657157e196c55c81eb14621984374865503d628c426d886710d2196455e8657157e196c55c850b09a6139439a857115620bbc17081fb045607bc49b85710a361874266875b0cd223ec5d283bb03962e7247dc6570caa085c47d8c02926f195c32a8b8f0c3a2efc47dc61304fe00ea39ac6e90cb6136c32c850b0caa1cd40f58a310eee07ec5dc47358caa07ac1048a308cc304dc1fbc523141507ae32c86550cae2afc0f086e909b6219c434865b1572130c17a82f305de0b8428d81eb1e1616542ac855d011a08ac46b81ef023206c426681e10cae19642cb86550cb62ae455f852314160a3c4348abd097e12c43ad86690e6a0fdc0e48a6d02ea287477a83e715650fde1d28bbb126e2ed20f5c6550cb62ae432b8abf0a36196455e823b051e15cc0f086e909b604a443388690c9623ec0f586ef0ce61e5c2ea83f7151a13340a084fd0cc123ee37486590caa2af432b8abf0ae6196c55c851b10ce21a43bb866109991dde0e382ef05c213945d08bff0456085c0f746618eae198438986cd0cb2195455e8657157e15cc575828f0dd2136c43388690cb62ae426182f505e6142c2848151063202345d088d7029605340d88ef5062a2f32374c6550cb62ae432b8abf0a36219c4348659157a1ddc5fb85730c3a15c45fe88fb0ace15a42b08beb176e2fe473581cb8dd21cd40e589378b4a0e4247dc6570caa184c12b827b099a389c5db48c78eaa13323bbc6570cb2082433bc3c90b2d167633b87768a2729b42f88ab68a23144c26785108b2f167426885968f330bcc177817083df195432d8a570cae297473686550cb6295c32b8a5d0a42291c32a81ef11f62754522801d13ba231a0f7ca4b0caa196c52b865914b6275452284eb07ee195c52e864b05e60ba478d8f19012602445168937051e08ec2ea87990f2e064c339812903dd3c6652586550cb2296c32b8f1914b93c6e32a865b14ae195c7368a5c9e3315cc78c4799806e195432d8a570cb2296c4ea8a4509d60fdc32b8a5d0f3214844638051148d3c660498a2c9497195432d8a570cb2296c4ea8a4509d6195c52e8a4b0ae20c2c75c84dd17ed3c5e269850893ab195432d8a570cae29744ea8521148d263626e830c8f33195c32a8a5d052a118432d8a5706ea06c408c865914b6192c17a85d50f2e1e6433986750d621a643a680ed010612a406081011dde26324eac6550cae29744ea865914b6192c17f8a4b0ae20fcc22c8a0709d217543cb86730e760eba503c4c3097e0c9a4eac6550cb6295c32b8a5d0a46281c32c8a5b05de08fc11d89d51df228b278ac42717ad3c4e3d887ae8d4b19ec3524f1185d20b8401d82809dfb159c77e4f0f8ad209f40ef4f0d85f600cc1964f0b89be07f62af81fc9e130e54783c00b0e6a1dcc3334f0589ce1502781c65b0cae19542a084d30c253c0601386cb0cfb1e9433e4eff9c9a053a77ec6570caa184421f803a8d4f1b5435383149df7195424d84c69df306ec09b81689def19441f7847909513bd61f78651046a0ac42d282d70ba63b3c3834ef39d9a03ba778c6550a853bbe17084b1021d3bb626c830c9dd70a8c0bd4ee9895218e4761874883df1bbc0f74ee79db21112772c4e102813b8626d81409db70de42478ee11db6131c19984050619155e32d83850aad3b8e32d85569dc3118c232830c9dbf0ccc1b14edd8e0a0b5a76dc37906c53b661ce839f0ace112276bc33306a53b1676282d68b8704dc0b945bf8b7e134c2e14ed58aca0772769c5610b753b4633d87529d9f19d43cc4ecd89521ac43d8874a8daf1ec436b41e9855207a2765c11d08e6014c07d4ec98f621cea3a7c6790e9e12a2763c4ad06c53b163818ec38f761ee2760c33308893afe6b784231acd07a6141822f03920b5c0f486ef0f621c1275ec40b0bc13aee06b87330d531e343544eb989b20c2a75bc56903bd) (ReplayFast.packedGroup 6 0x29342f585e71c49288e2718b2305f2049432d8655098612c45118363164e151c28c81951dfd288e0928b2f09a6288c21e83cb06720e840f6814d02a20bfc4e741ed8daa1c043c98b370b5a07b43304a3996762c7c17482e105022c440be82611463065471d49f58cb627d2516cbb717962fe403e8e5d17d528a637789fc92bf1bbc32d865912be17ac4eb8a8509e2298a4afc65b0cb2195c4af49f593ea38f454d46ef8cb2195402686ef13fe13bc5564a258f4e1cc41ca4a1989da13bc50d49cb944a272c2788a189447134c50ec43d0745285626981de8beb1c4c3d3865e8bdf17bc2fa81729427394c1ca49cf8cb619644e78a0d148213b452146718ce2053a4e8cb9f00fa38ec5db49cf8cb619644e889d309d6273a508c4e3140d282e2718798940b39340a64a038bd629324f7c9ef13e213ac4f049ff8cb219543778a028e77196432a873b13fe168c2d08a1293ff195432c873b03de169451149fd85de0b84115807d03dd27de27589f693db085c5da49d5959617ac56649c18ebe13324b0c4d307960f441d18bd692bf2b7c4fe84f1154d252632b81ef147617a451f49378bee17c40b9491f899e0c22481c7591c3123fe0928adc91bb018c032897490d307ec04f458d9c2a0c4a2c0c5810b1a13523d7c1bd01111cee50a8a2914411ca61c481c501151c1e153862e8e0b0ddc76f46f986fe119426345518ca61542374c657049e161c2ef46bb8aca0e8a35bc4ab095e0d4a358c3ff092a0de426346a7895224dc084445f822a0a1c06680ea81df046401f845f01dd1a6e2ae83bd074119de12083fb095223fc05c46738d4e0532330cb33165e172459b45118696015a0b9c04d0cae195432c8ae50cc22abc27584c3096214445978bcb02e62f6c1b18359158d1446330804e82e7195432b84c305e60bd404588df009a19645728661155e13ac597817300ee1384184834b1609013e32d8659009e1442330c65b0cae195426184bf0962198446f867306aa0d8c19384e31de219d60ca86610cb6196426184bf05e60bbc19384d90a1605a433a86770cf23a0403b8af68cf301dc57f4677831a0d2c02c467596463a0458d46738caa196c26184bf064e138c2a046698ea21a6a330c2f509860bcc04544fd83620dd404143f78ab2135c1f7c4e509a90dbe27e84d482e7195c32a84c3097e0bcc1778173064e281400f8aae83db137433a40a58ea21ada046c4dd09a901fe03f895f1292034448f407f80fe26840638a8280ff033406289ba80fb2e7c5fc8217176d0136052804d00fa01fc583407d8cae196433b865b0caa01f44b08095159219e432c8ae10cd2240c12083fb014a192c26184bf09ba0ebc185873b064e19cc27487970ba901fe32a865b09860bcc17a804d011a237403f80a58caa196c03e89610cae2b8c32c8ae10ae215cc1b7407f80ee2cca03ec07d0ce61ac405286550cb6013417482f303da064c50884c305ea00f403f423589c20c2a0f6c07d0ce61ac432b86550cb62b8c2308115009a196457084c305ea0bcc04688dd046a2b241f7857314721ddc01e8a11026e0fdc04981ec87ef013432a865b09860bcc17a808d11ba195c5718461022a01f433986b10eee00fc1fb823505fe2b221f7c65b0caa01f4339823515921ebc358865715c60a54230864b0c4e179432a865b0cae2b8c14a8461022a12e425880eb01820f241dd844717de109456c42358caa196c39d865715c6118432c8ae10ae20fcc1d740a58caa196c32b8ae3052a028e230811501dd01f632a865b022a1964570869f00fa240c1fd8241017101f602686550cb6130c17a82f300fa01fe04688dc80fb195432c865b15c201f456883ef0e961aec32b8ae308c2045432580a505a608d40f780a313821214254807f021102963cb86550cb61964570807d15a20fbc32586f90ba21694374407d8caa196c03e8a390f2e1c1432b8ae3052a0454026865915c2192c26182f505e6029405589c103de08d415982d70df2024c0468ac911ba0fcc0d681a90baa27fc50884e913a901f632a865b009a130c17a82f30112237432a865b0cb22b8433083ef15a2128434f8707120608ec38286bb0cae2b8c14a81150c96029405589c103de0acc16b807d0211198632a86590cb62b8411d865715c615cc32587970baa198427486550cb2196c57081e101d2013426182f505e60bbc04688dd007e0fdc39481710ddd1ca617f809e8cc313a432a86590cb62b8411d865715c615cc14a846105e60bbc330812902e6057c4ff4707847604541fd80b88d43063409f46798cae195432d8ae308c211644b08095159119d632c8657077215742c9445d8f361a821a1c70705ad02060c68178809f196c32c82f305de138c28484db02d1013632a86590cb62b84040890304820fec32b8ae30c960d0c230845908ba2584564804d012a013c51c88dd0ae619d42ea84e900361e644ff4675822e1e7c33c886886df2b2404a8a388687195432c865b15c20204481824107f6045c01b865715c6192c26184b105ea02e434f86a10ce619d435887290e9a1ddc4b080f11dde27041b784a908fe122456c8ac306c60ccc194834300990dbe32a865b09860bcc17a808b11ba12c41b5836f158601341a58362810300dc32b86550cb62b8c32c8ae10c96130c17a82f30142029c05489ed138207bc568808b12c2))) (q (q (ReplayFast.packedGroup 6 0x1e66032806b1161024e2738092863719644e440dd8cb619644f7409389c6024c17082ef0456134c32b86550c960c6c08289f101ba05f4309853d13ea281c3cc8a29139e257c2d38483056a2bb45e78bbb0c7a083c3dc87bb0e06276418789f304b217ac16b81af13d127ce32c8a4313ad27664af86590cae27cc2f589d909da29c24facbd3155e300a06ec31b13e2024c06e827f1e2127c64f88ba481bb138c18d810501ba024c17082ef0456281c3cc8a29139e169c5e78ba518060be44f2c125139b05744e5c14b06d31454726431b89c612fc25883e706362e7c5038a14863712fc25883e701260b84177822b01ba0c6c29e84e306d23c0c32b8125140e1e6451489e713962ff403e8a0291f723ec5df4369897e12c41f3809309a6195c32a82f305de2734308827f08223c445c98b9f173a0be41ca87310f4e1c4c18a831902e227d218dc4e30cb6195439d8547179e2e945fc835506d10376271809305c20bbc115865b0caa0ba40ca854702fa0d544f28281139a281c3cc8a29020a273c06e85a7174904165e58bf907a22faa06ec4830572030432589cf028a169c5768bcf17e218f460187b90f861eec3a887490d7a041418d841301ba0c7c4b344138cb227e218dc6590cae17a420989e914020c6c77b49e58126134c32b86550c2209fc2088f11172625845d249cd84ae12fc25883e70126281c3cc89e71396049c5db49cb85c20bbc11584bf09620f9c32b8a2913ce2ff403e8a2d0bd22932049c4e7012527264e58a19139a13ac4e44369824a0be432d8659143e288418b84ed1cfd024e04988d118062e940928bcf05f2196432b84e317f228443cc86ef13f606541b4820d1c121b54380875f13ca257c26685ef0bce275c2768a8693cb2fe44688c0317e2134c26786590cae12e4258827903a2111c5ad815d0b2a10944f28a3486d323446018bf109a6196425c84b106d2077c5c1827902ae111c5ad842513f327944fc49fb89c62fe44688c0317e207b432d86590caa0bd426184b9096205e40be854704f20d8c2238eef16b60ce421289dd13f2279427684ef143527964fd84eb13c928563cc89e693ef09e40ef49f197260f445ce49e78cb227d454a496195f62e72338c61d02e5024e04984d309c619c41b48eab099e0bcc177817503a205c409e48d189a6195c32a8e668ce3138c04984cf05e60bbc0be867103a2396a338c09306d3134c74d4093897e12c41f384d3099e196432b84b905e60bbc554819509c614f40b5836902f609ec13c84470676024c10681d114221654338896117262f2c5e98b71179a29440ab85c913f519c60f688d113ea2f2c5cf867117b5234625884b9088e298c5468a9881270bd477784b1097e0f9c26984cf016a28440ed8093061519c61ac8a6c86d30bcc1778aa909c605ac29e8195097e12c41f386590cae12e40ba8f03142a083450889f70822110c19b89dd06d219c44688b9317962f4c5b886ef02ae16844eb89e38bd62802468c2f305de05ac32c830f07a22fd45f58b9d16f6257c0ab84eb13e119c617982ef02d627d45e58b9f17d60be4092867086d30bcc177816b0cb20da44f183d117262f2c4688b7093c70bcc177816b0cb22fac5ce8b7b11a31bbc0ab89e686d3196c32c86570caa2a3c5508a9b153e2a744f18a5f11a20da4276823f035e0abc14481191d1927de19d89f7015a039a4fbc2f305de05ac32c89f714b625845c98bcb17a62dc43778a5102ae16844fd4a5b8cc227d45fe49f785e60bbc0b581ed13ee25845c98bcb17a62dc45288a5a92c32584557c3d117e927de3308a8f17a60d645f349f58cb227d471e89f69437269450d806111a52aa674b817d04f205e4258865b0caa130c2a38363096212e4223833905d23b2c4ee8aa8955b2f2c5fe8b5515162faa554c2f305d214440c94aa7824e073a552c7a70e262a8e17c8312952b27d454e84ed13c529465288f1516a129462128421169925264a489370cae07bc4a485eb14a1013632d8657009a2b5c2f58a7c951b2d7c5fa842317cd07b626986570caa07b4309827f00762c6a542c66108220e524f9c9f309de2a52541c5ff1d0e1d6253dc5ef099929e628a84cc946b196c32c865715ae27e451a8ad50ae62fda536c2f917c63822531c6570caa2a8454c85e9153d297617c8e791c11198632b86550cc224dc53d85e914f1296e0ab89e492c319644b083d117d62d4437784270b42295e4fc8aa509de27ea511cb9d15162d024eac519099907b62738b2303da2cac59b83d114ae2c6a330c6570caa275453a41ed9446296c58d81251646134c26786590cae0bd42718b2f03da09e47778a5d041a07440ae831f0b2a053433086d50e021d9c27c4a5d89a60e7c0ed89ff812602d20f6c4e3165e2cdc58d865903da282c508815d063e27fc4f3c5a113cd296e59b8b2316360f2c52bc2f9024a19642718a11165e057418f867314161bbc2d189e683db0494269817d03be065410681ed029d235e5d68bc905fa2f4c46b8b4894272f2417e8bd3169210945094a4b824e3892523c355067527e632d865915462b5427889f89397196c32c89ca948b09845aa4a4389da2992520c12711ad19ae266800b0cd61d7251fc2171473098471d4a2389ce2cec58f8b2305f22c6c0928657097e12c417782e104562cdc10b81ef1472288c1f38b2b07a2) (ReplayFast.packedGroup 6 0x1acc60186ef0be60c5a377c12513f51ace03e84c30caa196c2a084b106c61354027803b1e2205ec2ca85f3879613842f9469797fa1d645db45f3897212c417982e903260d2c19c8e4b088d165617c812500fa195432d8543032a15041aa8a6d062e085c38989f9177d03763a38696809f013c2b5807d09aa136406e41fd85e60bbc0b481fc88272e4c5d482f9173e196c32c865705e60bbc26e84e1174205ac5b385c90c3a048c28a8adf14021334277858c81bb013c1dd807d0caa196c2a0804f0ad6135406e84c3097e0f5e193830681bb15ac258870506060e82027c07d0cb219540278565044e16f2027c4c30caa01f432d854109620d8c25c831b088e0ce402780dc83fb01f432d86590d65013e03e865b0cb20bd425c82f305de0ba402782ff06020d2c28580fb10d205a206ec07d0caa196c2a083550a860c6c26184b106c612e4223833901ba2fc46018b5b084a2fe45d284c3097e0bcc1778171064e057420940dd897e12c41f383d701ba07f45c940dd841a12c425c844703da065403e82f305de04940a78aad0da61b543a387010e321cdc3af80dd13ea17cc26a81710b2917ce0f681d50bf213322cac6590cae0c0426686ef0bce17cc2d08ada87af130c25f82f305de05c41938aad06cf2304377431b8cae195473441fd94462ea20f6c2f905fa2f2206ec31717922f4c5a48093884a0e5203eca0b012607b417482e1063614f4271807d17262e7c0fe8b8f142203741ac8b9910a227645d482811682257c13089d709de27ca0fec1ed0636138c03e8b9f172614f404986590cae0bd44688a1117521bbc06e835917320cdc4ec8eef03fa273c2ca817b12be27741eb84ef09d60d9a1ebc95f0dde196432b83d68b2b23445d48a1109c62e7c2738ba51726134c26786590cae07442ca8ba10c3a172418f8aaa83fb07b4049831b0a7a01f45c984e3173e284406e835917320cec2738ba50dde169c39689e680fb0c6c273807d179e138c5fc819503f90f5e46989f309da17ac4f441fd85f2024c77e89e5180501f60498efd03da0b8418d84e709c614f40ca865905de07f411583d717962ff45db89fd00fa1d541ac8bdb13b21d6652289d08eab221453643d783da0b8418d84e705de07f411580931dfa138c29e86590cae0bd41748a11145203744e785a3042e2efc5d6835917620cdc4ec82811dde05ec4af89dd11a613bc1b3c9e313bd07f60498efd024a0c6c271853d032a134c1b38bcb17fa0be40fe81df041a0da40a741fd81263bf45fe82f903da04940ca84cf04ae29e428a87570eb21e9c3c687130d9a1ea40a7814b07ae0d645ed833b082217fc0aa861d16fe07f45fb43d785f2196432a8ac5062d0d9e04981250636138c29e819509a60d9c13c89d903be08340a78a070daa0374380875f07ae02cc4f343d78dde382c0498efd024a07b42d083d717a627545e043d78cb2195c1ac830f17ce29942f58aaa86cf0d9c18d853d0126284406e84e3032a0f5c19d872d872e1cb23a1c5c90b591cb6267830a87af024c77e81ed024a382c1eb820d029e1b54380875f0e5a0d644ea8bd28e5b29e45f343d78126134c25c8efd096211241d083a51c161bbc0f6865903b6273c0f085a307ae0d645e98b49084e295a1ebc0931dfa04942678be70a2a13343ab87550f4e1e94366877f029615f45b981fd17bd0d9e0f6831b0a7a024c77e8a110dde037424382f51dde04940ca838b09a6196425c84b113ce0e8c1cf85a70b4211241d289cf029e0ca419b86d50e021e144b5817b13ba234c187836707da0d6c1eb872d0ef21d0a4b5c1ed09a6133c32c865705ea130c17981d10b2a022c469830f17a62f3430e857891a7269403188d281bb196c06e896b09e213b4548496b8cb6196456084ef152523064b589e690370f2c10685be86370c6c40d84e71749206e271831b0cb61954273854717f22f3c17c835501263bf439dcc03024a0c7c4fd83128637138c39d881b098612fc5cf832706351cee40d859f05de0b84460822b0e760f2c27189c893b310f419d49c98cb61954503854706360d545e5807d14d9230627180931dfa049440d88c1041a053c50886d506361c045e58bfd0ebe0be453c48c18cb619542a382f502fa09e4777812513b2284418d481b89c6206a442c5a11491206e40d84c30962196c32a854706c6024c0be82e905c22144140843d0126134c74548518126134c32b86550876184240dc65b0caa151c1aa817d0126134c26786590cae12c44608b93173e206c10681d1142216545d085c910a20f2c1d18705123d214617c83170b5a1c5c3c7c7730f1d206e5cf809309620d5426989c911a22ea45c982f90cb6196418b87130f4e1d5c50886ef139e168c28a84cd110a206c277885091830bd40be82791dde024c468865b0caa151c12b84d3099e196432b812511822f2c5fe82f913b207442ca8bf7142a0f2c1d18411143329e428a861d15051eae3b987aa942b23445fe8bcb05f2280e0928355062e27ee38989f98f4e27be3ab8a7893b32f2c17c88d117fa024c1aa84d303b629e43ab87a70e260c5c1e589ff073d230617a817d04f23bbc049865b0caa151c26984b1118227261e583a30e0a284448f496b8b4e273a460c9c9142202cc37781ed0cb20bd426182f3139e05142d1896b00c2022c46049c99422279a458c4410075)) (q (ReplayFast.packedGroup 6 0x2c3401580770091053e17982ef05d20b8412b8175039a38b40f081430de1041603e804d0caa196c2a083550a8606540f680950f4e1d5c0928a78812b196432a87130d9a0c5c40d8e08809b195403e865b0a820d540268b93020a053c04a8b8f024e136426a856717520be403e865b0cb2142453c83190b19053e03e804d1726195432d82f9007615041aa8657173a27c418b87130f4e1cc43ab814f072a10440f7827f0c2907be5c7812714f22ea20a7c65500fa196c2a08355009a2e4c17c89f1062e1c4c3d38731173a12fc25883e700760c6c13c8a851751041603e86550cb601345c9803b09861504258836306aa195c5cf8095171e049c082843d025e053c5d485670c21053e17c89fa820b2e940938b9305f2195c32a84bf09620f9c5ce89f1062e1c4c3d386e50e620e541c88411020a073412b89370c2a2ea2082c3a50cb2195c0f08597174217242bb8ad2812b01f432a865b009a00ec261854109620d8c1aa831b04f22ea404a856b087a077c1d180b101cd02565c982f9097e12c41f38b9d13e20c5c330871308222892026c03b0986195403e865b0a8212c42a18363032a0d5417782e1024a01341158139012a041403e84d91d010256261865500fa196c2a084b10a860d8c01d813905c20bbc026822b024a065404a8105979e2f4c5d68217029e1b5436687010f4e1d7c3728105087a252412b8e3a820b04940f68a7b1c690256261865500fa196c2a084b106c600ec09c804d012a13440f783cb143a04120f7c2f900fa195432d8543032a15041aa8a6d062e1bbc47d410585f2130c32a807d0cb615042588363007604e41aa81050e762fe2097c2f91ce5041604a84c30caa01f432d85410962150c1b1803b02720b84177804d045606541aa82f30b2a041417a8a5d0632273c270816a812b130c32a807d0cb61504258854306c600ec09c812f087a13542ae82e105de0134115819506aa02545df8c0317fa300410b85c914ba28341b440958cb601f417c81250caa150c0ca809503de27345fc41ef85c20bbc11586590cae0d9c0f785a1149e17a452c43698cb20bcc177817113a50d9e10b85a70ce22ee209cc6570caa09fc4588614825f04bc09c42f587a227b209cc04d180627d42ca412f8cb601f432a854305f204940ca8095139a041204ac2f900fa195432d8a030a81013603e86550cb6150c0928541032a0d5432c831b009a136428584d51d0205442b58bd3009f07b44e5404d8986195403e865b0a8212c42a18363007609e40bd831b024a06541aa86590cae01342af856b03da013c5e78bcb17a62f342e48095041a053c36a87010ebe1e4c26685ab0bde179c543409597962f3c25f84b107ce0bcc17781d7140e170c1b3404f80fa195432d854106aa150c0ca84c309620d8c01d831b04f205ec026856b03da0494027820d14da38241b489f4809f12c403e86550cb615041aa8543032a130c1b1803b04f205ec02684d103ae281c258830b06121c1404a80e4809b05fc092807d09aa077c0ee820d03c204e40268bcb16e2055c0a78e61025d01360ef820d14da29741e58a1d063e041201dc65500fa196c2a084b10a8606541aa86590cae12e417482e1009e013417a8e3f07ee00ec5c78b41173a2e8409385f30ac20a045d48447073117ce03e80928077196432b84b90962049401d8f11088e0c4c5e98bad16922f345e4839984c2109453f8e5915010c4e03e8e8109a20e6a17ac04d00fa195432d8543098615042588363032a0d5432c82f516362e4c5a082f900621364284831906261c543c6869500e201f433a42f5809a013c03e86550cb6150c0ca854106aa0e6474084d105e90e6601d839885eb01f4026809389b21352026c04f0986195403e865b0a8212c41b186590cae0bd471f8093171e2e74093804d0ac216f42dd86110c2608341e5841104ae3922026c07d1c7e2e3c0938b9d16822e7c32c8657097212c417482e105022ea42238261084a0ce40268a7f150213ac72c8a6117420c0417f85590b25024e027807d05ea38fc32c8655097212c4092803b1e22111c0498bd30bf2284c40d88d6812700ec03e86550cb6150c02782f50a8206541aa865901260f2c2df820d14ba0c7c5fe8bb714722d52209c1e7025d024e32a807d0cb615041aa8543032a0bd471f803b024a07b418b87130e321e9c3a387310da6052c0ae8beb17fa024c5aa439b80fa196432a85bd0b7608341e58a6c85eb013c261865500fa196c2a084b10a860d8c1aa86590cae12fc17782e104560bd45c98ba5173e104c1cd85670ab60f9c5ce89f117422bec2e48411159e2b4c30a81750a46283a1cdcb41171e196432b865505d20b841408ba904c22a2c5ce855d174217245448a3d150e169c2f48a77073629fa209cb9300fa195c32a84d508261844208843b12c10bd6027807d0caa196c2a1819500760bd41cccbcf17a62eb451f8b4885eb01f432a865b0a820d542a18195009e00ec17c86970e7617cc03e86550cb6013c01d84c30a8212c41b182e105de08ac17a8eef09720ba42ca86b3073203ea359cf110076196432b86b303de168451e898914b224d42f580c516bd1ace78886590caa085c2d385a5168a258c54480c513890e6626884b909620d2c73283390732111a2f9c07d0caa196c027803b05f215041aa84c309620d8c788817b09aa) (ReplayFast.packedGroup 6 0x138c26a4935887e1e022efc2530bbd249614e81b305ed240e30c861308ce1ee247dcb0316020bda46bcb51169e0bda469c2171c0d23462e4857a918304fc0a8814a916307840a04779842e05340a88779028122161e8831490d33b1431d4851874a1044731481b870616523ddc3cb062d184630c8611053612e23dcc2a109711ec612484128f5f159c1cf46ab86b21aac55147a987960c523d3c15d02990ede1db83a08f4b13741dc830c8f370eec75c4433885a10cc26347978ed2231a3c6c6bf0e011e161dc839e8f03159c1d1477f86b239dc18b477983c2381a3bbc32d00e6240a3b9ce7706291dae2ad84d709a91d8e1d28e628e0305543804761874a39441c8475f801e19b23acc3190eb11d763c786768eb30e9475c47579c360cc23aac56901251d4e33f86fe8ea30cf473d474d89b23ae418483fd08d6131a3a5c40108251d2620883948e8f079c703474186320e94185473d82aa23fa39dc5ad09e20532396c31506321cb418546ad8d5a133239bc309061a0c641d28735862a1c841c847078e0e08d2397c6eb1c0d1cb61d283908e5313840a147198706022a389c20502851c3e3cb8f130c4d1c3631586e28e170d44186470980ee011a383c31906291c160f085988e07057c380c00f02611bf615284b88deb06542a585448de301dc00686630c62011a377c1e71c0e1bb671881348dbf004409846d98ab6023236ac74f0f851b36078805c8d7b152c2a046b389c20c3213ec56904fa0772356ce5707211aae1968319067a0c2234bce1306291a562ad8e828d27152c296468f89de14b2346c42307291a261ac83168cef16bc1ca86330822186208bc1170ced045608a8e908d0704543bb46598cb23ad22eac6510ba9174e32885d281db045407640eb822a03aa31cc64d0c7118ee326863a8c6b193431a46378c9a18da2e8c6510ba104c6091813086230be4188431585f20c52096c123025904d609181348267048c09940838232020a05cc1170171189e3278626865b0bec196432f85f60cba198c2fb06611a063a8872e8cff1d4435e400b8e02002a33cc7010dd919d6380868e8ce71c0434146718e8e1ab2337c7470d1919963a386808cc31de436f465f8f361d0232dc79b0e79195e3cd86f48cab1ec437e464b8ee61e02324c7730d5518f63c6876a8c631e34344462f8f4e1d8a316c7a70cfd18ae3d2877e8c531e943b044cd8eba1332254c753095117e63a684a88beb1d2c25445f38e9212a216bc70b05ad17be38482d6801719bc00545e78cbe002a1c8c2fd07210e5617e8394820f044c08345e3824e38b20e6c12703990536092814c829304940a4414b824a052a18bc2f9062d042608981088bc3123c38245df8cb23af22eec6570e0d165609087ae89fb046427e445f88ae117a2c6c24b1df1130e32b8eac897f092c75840878242021a042c1210109022e090808a8113048404440fb823a03ea1b8c65306e112e632b8630896319642f1441b8cb21782209c6590bbd0e6e32c85dc821f046c08743998caa19221b4c6570c5d0d9e32b862c8637195c31543138cae18a217ac1210e510bce1518eca85df0b5c2548ed10e190ba607880e485c31c0c16b421385ae1c3c386420f824a390a03ec2f907a201f20fec0330cc907be0ca817c82e70be40b941ed8aba13520e7c7bb0db1060e70986c082e70494339414784ae04e60bf817a812b09e40be407d88422492026c00b0bea04ba024c27f02f900ee03e865b0cb2195417982ef0a82150c1aa8195009a02540f681ef00920fdc0a38b1b0be62e3c5d084d10a1600ec0bd81390f4e1a4c0b4818d15ee00ac03b8070827305fc0a881270cbe1b0409c8b67031a05cc57b4139824e104a01dc07d0cb2195432d85430986150425883630076013404a804903de051c2f984d10a120c645ce8b8f024e2e4c1fb8ba102722ea40f6835504ae05d428a861d041e1e9c3898311079616fc10681cf0dda1c043c287ad0bfe0e342bf818303f9083e09386e51c5a07345b3818383c2050a0a3c04d012a012426c865500fa196c2a08543028e05ec1aa8195009a0254024831316461964284850b063205440c187a70cfe1cd40c68aff0cf20034013418382a2195403e865b0a820d542a18195009a0254024831307ee2f340a3817b02fe07bc5d68b23024a07b432f86c108262dc40c68aff02e700ac006800a828f01f432a865b0a86130c2a084b106c600ec026809506aa06540248313179207bc5d683f7179a04e45e98ae9024a167c32c864b04ae05d42f984d10a16054428a861d02e60b8437286ed0f4e1c0436687710f5a051c2ff820f0426104420d83390c7a0cf43dc852f0a521eec0d5834b0e062bfc0c182d685c3073471681e102862dc204ac07d1c7d013e2b1827901290126261865500fa196c2a084b106c600ec026813900922e7c0278ba88273195c32a84410ac21842027c65500fa196c2a0835503da07bc5c78b93024e39d41704049807601f426186550cb61504258854306c60654092813900922f2c5e9815d009d0b860f689ee83df013401d814f84f204162b28095844e077a024c4c30caa01f432d85410962150c1b1803b027204940f6804d032a0d541cd84d10ab2159404a87a70d0e1b94398810516762fd45df8c01029e05ec02484110e0a39f2024c17f0672039419e80e900a6)))) (q (q (q (ReplayFast.packedGroup 6 0x2186238886095bb06dc0444ad98bd617dc43f4ad5892218341cc49ed859a0b0c0be400395aa2ac4433818709c2062c4f68ac700052b36205840704692b1e1628b8693db2b5455889ec958b185454ec6190ab612e24f6c2f713da0504122800293db080456a486789c2126a430c9fb10520da242ec805066d21662a088578a92211e0dc8ee2908b123426383ff07fa08d2419c6b1092a08d41fe84c6900b138457047ef891a2b323f4c49913110c76032806310090ac60d0817b031a1a8418e82b102851f9e13f87d78a7e185234bc9ed0c4d1a4e2108e62893705ec0bc813f02860f4c14b849a85630a5c158468784fe039233ac17b02f2126e15f82b1836a0bda001cad915aa2ac4158819f03420bdc00183d39066050a001c127024a2b540bf86930562067c5588ad903420bdc18e8c3b193e065404280770fae1fbc343849b0a960f4c00380030996011c29686750ee11a1e003800306aa2b8c03880470d0a1a4224dc007024e000c09285410936138c27380471b0635f46c38687063e169c34b4693824e049456a82b1033e2ac456c81a105ee0c7461d8c9f000e000c29f853b0a6a126c349817f108a021403b87e7108e05441298167153a1fa42758d82908f050456a4845824e049456a831d026e093c2858d83024e049461d8c9f010a01dc56387e68d272b543498833849604fa349c14315a9126e093812507a50c760c686a10496050a158cad915aa2ac4093812502f205f40bf8187031a30ec56e883305860bdc116849b108e20d4158831d07a70cf419f83371afd0c76093812518762e245c680070006132c42b8693067621ac6bf86b7065a211438f871d09aa384c342876909c6139c023804b0a5a14bc6c18d7d1b0e06c422b854d052a2a8c18b83d305ae0c743a7449b824e049461d8ae3093614e426a8845858618cc12b8127024a132c3058d89073215646c2861d0a5e17f43d5876c90672b74093812515aa05e40c68c3b030e05fc0038003099620cc2a4854315c6152c296876f0cde2112419c127024a30ec26984e309ce360c6c38adf0a8e2b8c4198127024a361c6be817f06ee049c0928c3b10b20f2c1e88d81074629dc76b4859800e049c0018125062e1c443428845808e01dc64f4833824e0494419885d108a219c158854f0b46169c0cd886110b21b74547865715892b8e5588127024a0cf419f8d7f15c30c24538833895bb049c0928ad502f2061c0bf817d06aa2b746bf833706760cf4349854915be151a349c41104ae049c09284cb0c660b0c248860d1b120e6430084e70f4615143b4869295bf138c2ab8ee307020c2256ec127024a35f41ac8c9e95b32b540c58ad90e252b6e03b802695b32b5426d82e305ca062c0bd8297111305c409d486388d6131a417c18b02f51c6638c805490530a6c0bd482390522174411852310c51c6638c805c905320a42928521105d20a6414852711112b5e32b834295ab048c09381251a6d2b4e2e4876509f12b460be829902f12b3e07980de959b0ffc37c4acb9d4a0e52564c27102f52b1e3e684ed0fd12afe55f817c958b08b410d4ac3893a127c2a44ac1831e05ea55fc179157b06ec14c82f69573091417b4ab7830e05e2559c11b023a09e406f4ab195622abc093812517152ac6091812516c52abe08e811f1d511e3613d84468d9705540a5878d0d952ab608e811f01312aae2b5839e8ecb39dc3b24aa98996132400685e6954b0ff4550c495098d2a7e273863f0b752a7602380270c5a1a1a54dc56903b92a6628c842706612a5617d8e109527383470983150b4a0532548c56903b52a3e200841a951b138c3b54a8987c6158c1cf465984a6196211dc23b0ae617424fdc2a506d113fe0ae84f913f605321b7c4ff06dd13ee771836909f62a1e3b584b880f719fc3a7807b020d160e2c184d4950b0c942874a8388760ce253dc5611d4129e60bc82bf02f529de232846b0741249602e8057037a022a01dc03b12491d3601d874c886700ec21946f980761be2358c03b0d6129c601d8eda898f00ec26342f780760bda188c3d1062129b671185e294cb095c0be4a63947a26e252fc0c7128d2976015866c94b707842bf4a5982a2050252bc48b05763ba24d3cec30c7525364a689a7018a299a528c43f01c1293e483896f019a25b251bc1e7146d293613f817a949302940754a05824a2812522c195148705740a54a3f86322a8a51eca81018a257251cc55f09a928d652a8070945b108c7314a29806a0cc2512cecf0bf1288e7198a219c46381a50fc19502f12876078809e943709e40734a15887a0ce2509c34b066d284628b8776941f189417749d186b227447864a0d8ad6392a505c56709a9281e1e583948f2f1e5c2974a03842e29b2500c157029527764ee81cc93fb39840a549fb9c721d9a4fcc2fb1c3927d610681e103b522c60a888b08e931d2419d45a98b9216a24f9ce77154527c63d5860093df00c433649ed9e2617d235ac59d0d69279e09384cc93cb0cf41d286b293c710841ca49df81f6025a384c02b0e111bc601586f093bb391c73149d78d8238340a649d58c5e13e24e9c32d13a32a9438f49cf8ce61c6a4e6c2490835272e07d829f013927262318448938b26240be49a58ad23aaa4c4c2cb021d25ae2e484f492c70c6428649619cae0e524afc3d1062d252610b814c926f) (ReplayFast.packedGroup 6 0x12ec17385e506d2046c08e821d04be034406685f11239097e2f284b305be0e642cf8121023a239412f84170c42031c44f837506d6250c299893a882f0b541fd824109760b9c2f283690f3a193c20f84170242044408e84c505e228943a784e90f3e3b8c2e8861f05de1a94063889f0362250a352c121023622b40d8899a84bf12ec17385e506d21e7416a84b305be0e642cf86a504bd239608d811d133a031c4a2479d8236047452f46a58242047431080c7056e227c49583750a6a250a310c121023622b41ba836b133614cc4c942d58236047408f88e5018e23b212fc2d305aa107c20b811107f61d3c3cf8620843b179425982df14c60e642cf84bb05ce0da426282f1023e087477188e704be2a0447e8a7f04820fec3ce86a50171097e090811b0222096c12f88f1018a26dc4dc88b3125226d2473c1210222047408f894112ba256c45288e712b2096c12f89298c9e09041fd81b104261e763d086218c3a174210ec5e509660b7c53183990b3e12ec1738369023604742748a7504c2096c12f8621043a256c06289b6843b23c42cf812102220474328824107f6174c3ca879d0f421bcc2ce8213176a28945db80c509121214452895312ae08740d2853f0b7224a25dbc121023622cc58681a5136a14d44ba4bb58242046c5d880c511662c341b589b50a6626a25d8c121023a2294586836b12b214cc4a9462189760b9c2f28369023604745d6862112b92eb60628461137123c608d811d023e23c406288e6944b194412083fb144a174a53ac1210236044408e811f1332232c540894111fa29fc327846104820fec2e9879d0f3e16745868a7d0a6629bc244836b0e9d298e25d82e70bca0da4090811b023a1314178811f00fe298c5d688cb11fa29d40d881ad14fa276c7718505003a298253ac11d128212ec17385e506d22a0423082950236266424582bb023e23f409088cb0c9a044426282f114ea084c3e287a11d26167c5d88a7d1dc613a45da8a7f0a0229841b983f905dd2ed625d82e70bca0da4540811f11fa0fec30e85d497630444109877d023e23f409088cb09820bb41ba8b0d05de13a41fd841b14fd29d608d899909160aec08f88fd0242232c32684c105da044411e8233048208e44ed8a3b14fe28bc2818a7d06ea2ec420d8b8f0b3e16dc5398e9314ea0fac36a4bb189d2141c2a88a610ef60fe43a74503898a0bc42818ee294c7046c08e85f70bd6298a5d6c11b023a17a452fca5f133d2ea6090811d05ce0bc402b8192974b2d2c19f8af297432e3438d8aa2973f06cc0c94b9d84d205ea1f9c3f30ae217425ccc46901f52e4e5468398971f093c2c584b0878b00c400543bf877e0f142634b8d824a002a5c4cb11084a3aea5c3c33906ee0cea5c1c46506a52dfe27083bb06192ae613c81fb03ae0774268809502f605040d982c503162ae2399c6e70e66073472f8e6296f709e40bd4b73893e0e625b8c465046a0dfc4224b6783ba090c0ef433586960cd25aac135154b051c0e64805866620123c0c3770ace29dc2b38781154a0e8257ac3b11d7129467318e890bfd1d4e19b853d02f91c862728092820f0bf472a4067855a099c3a9810680bf017c25d84b314a20e2c2228443023a046c13f80de80bf2944090811b023a047c208805f0666019c55683a500ae1c840158af115662c7404b81e101be095c4ee4721874a0d54390811b023e0f2c1e880b5161208341138af515f2398c39887391c1a2c9633c8b5e8dbf060436f4721862e1c841c7406780be0ccc592806695e32bc4015803115e52bc6578802d161d2cbe31f8f0480bf2944090811d000e0024208851100be2bc40168b0f08822acc59c8b2f0a2a28ac4e08e331c1a19e4728839507962c5c5aa8b5f9c122a9c5adc19514c92d5608d811f1675017e090811d0a22294408d811f000e0024208802b0062017c5798441161614545158e331c1a39441ca83cb15ea2cec7044b5185da0b7c1154b4d87ce02d25a0c4e30125019e57e802b1641017e090811b00ce01a402f88ae9677083405a4b2f95f200ac58e4a5194a22cbc016802b16812cbe59d8a5115e200c45974b49863e2fa25a2ce6f15452d06594843d161d2cae08e811f16552cee5288b37824204742884b339cc204c2597c2ed05ce0bc416f88fb087a2bca595c1e1012d2c96090811d00ad294608d811d165e2f545928031169629445f280df1566095c5d78b970a2a046c08f80091c82292c5958be0965f046c08e803500662c3c5948a511672037c559851904ae2c7458b811b023e00247208a4b166a2cae10683e30169117630e8796868702e422e8342964f0a5431345d78bae143a591c55f03b52c560308b14963f0e9404d4add86fa2b7258dc1fb1dc11c4e0c58712962310941ca4b0d83620dd42a84b0787fe0f9a582c061056e0422581c245036a05c257fc56b15fe077c57bc2c1021e0f8457b4aff8ad60b1c058810f15ef124c1d14aed884a398a575c34b123d2ba60d982f6873710041cd48358cfa009a403c38701151f7607880de8fb306340bd47d3859e127c08747cd874a02723e5c46706d11f1e03b87c70fb200843e6431d8fa6201c18e87ca8fa720d43e9806b0fb920d6030831d10692b961b4859a856306341584ab786f62ada571c24905ed2b8626d8adf89ca3aca55bc537156e3b8a158c2b102f1)) (q (ReplayFast.packedGroup 6 0x2ac408d82bb056e0acc03f892b1266006c009866d12421b4c1328149174e18fc24340c9823604740648999020629f40ce82bb056e01fc29a8a16833b047406489410236266426282f1020629f4771828d147a0a54230811f11fa067453f83fb04820a1409088cb043a044420f807f091618ec3e187c50e9e084c1b581a514de14dc50b441f8242232c08d8999022214d42998a1714de0694244836b05dd0d0e38785d4851b0b9c25d8369047b2a3425c4103823e032447e819d14fe0fec1208285023a250409088cb0236266408882e70976040c51e84b9068608f41468291145e282400d858d13b50d0e08f88fd0242232c08d8999023a0aec15b82b300fe285c51d841700362c0c4ed423d83620d0a081c1b107f6090414a823d02060d0a11ec46106ea045a0cec2850192047c47e811d12820484465811b1332087426082ed02220b9c25d841f033a08f4119823913b628ec517850301de29f403f83750916116425c84130cb228f42cf8a6108c20fe452b4459823e23f408e894102362664088856f0b16161c5398a3d08b60fd434b42858192046c4cc821d023a0b9c26284bb05e2194c326864f15de29f403f8a3d1dc614c4543419d8192047c47e81211196067400d89da833b032422c841f033a087414244598236266408e82bb056601fc0778a3a883f047406489410236266417384bb051a0a54517859114790a1608f88fd023a250409088cb02362664260811105ae3b743518f13003a298432c828514e60fd405c42858ade161451e84610c4d067609088cb035a06c44ed850314f9032610e81210236044408e88f1033a031414388b30192128425384a507ea0fc41fc83fb136226cc4d189b7050a0b4c03f841f08b2084c0d681b112d20fcc4da44598982046c11e823912d2260c2c58658883f1304176811b0f8a1edc31c859f082615bc2c2841e85a7130425982ed05be16cc20d8b9308250a1608d811d05520abc4c380ef00fd032608d819d018a048445988f10192006c4b440c9823606740628121116623c410e8111023a0b9c25d828501920b4c11982410472261c4db89830a0626d41ba80ef00fe11642cf85b71366120c31c87c30e9e2eb42c8c5870971116608d80c5024222cc14384c105da1ba420d87b1175a26e4274856f0c4e1ecc2ce8b0c81df130425982ed05be16d420d8b930f6103260ce80c50236032410e811d01de0aac15482af12ea261c03f8535136a09944dc853f08b2121e25982ed05be0e6411585690c2d1166558863f0a36148419d89f917c9099617384bb06d212e420b861e81df067406282850242046c459821d0222047417384bb01de06940d88975136a0fcc29b8535134626a403f8ac506e6121c1b4863b175a1b52077c19d018a0a14090811b11660a1c478821d0982044410987b7003a268c077898304ca26dc32c856f0b0e2eb420fc627137109960ce80c5023603bc4c188f1024222cc0888285050e00744d183f3136a0b8437d82130e7e1edc17384bb04ca12e42b785911362116c1d74265833a0a1c062821d023604745d689b90c4e15cc291856f1306293c25f81c704c90fce26282f10a0a3b8a142c11b0ca619444da8503136d03be08d819d018a048445988f105ce131425d82f1003a268c07786530c9e26d427d89b881df067408d80c511e20484459801d134607841438111023a0b5c05280ef129a0a1417f89b0850b047408f8b1e833b047417384bb023e0fcc4ae84b9033a161c2c2809a833b12ec173811d07e625741b484b90236245c1568121114a23c426282f112b6116477189590ba606741428283124e24c420f863785da0bc42e1419d823a048445281b107f60904328856f0236245c088821305c21e840e785d509da248c0ce806100c624b429f8952833b04740ce861f1259188626084c5064d187e17682f10a761a540b545d3823a0fcc4ae84bb05ce2a741b445d18ab6186222cc4bb05ce0da425c855b0c32105e25982df07ee2e4a1f9c11b023a245c1568121114a23c430d8289082e256c12083fb07e6185422c84e90ba206940d8892d0a6a25622e8c61b0c2a0904327811d0242229408d89170222084c170877d039e2ec474689590a6614d44a9892d00c6067222cc2410c9e047409088a5022213141788ee312b206c416b86a307f6090405c43f38c9e047409088a50236245c10e84b30222131417882df07e60e6403f848b08b213a47718959036221a222cc11b023a245c245864f02422294088845912b206c41ba821305de1e8431185d488b3046c08e89170916193c09088a5022218ec3df87c30f8a3b3c10985d5034a188c496874f0a6e0dac4a943f38c9e047409088a5043a046c088859f07e613a42e987950f423b0c10981a5036224b44ac85350c6e01fa1f9c59f043a193c08e8121114a046c08884c505e23b8c5fd8959036213ac2908213129625343d083f305fe255220bc2890c9e046c08e8917055a048445288f1043a13041768111098a0bc420b807f0ba23b8c20d84b112b2167c2b781b10c6e1ef43e28f130426189c11c84591262162c4aa45d1823a0484452801d0036252c2838922883f006c49144178c36130425982ed05be105c1cc84130ab6185a20bc11b023e105a10ec4b302360b7c08f85e514c60e6410e84178b6a16cc05a425f8bf2197c1ec421d94c6) (ReplayFast.packedGroup 6 0x40c29a88eb01a625e2081c29508c2046c088811f11e626f4069c3fb0bea3a3c07540d18242046c45585351169033614a82ab08be1abc37d82668147004c08d811d01c6048426282f1121a245c44d80a312323b8c146891d0be22d7430a85350a660342051c11d0242046c44d801301c60b9c25d80a3123a0da413280cd0a7614e4068c9091222033e0328b0e819b12ec17384b9023a047c064c19d0425028e2a5811b023a245c48680e300261304176861b0be2148c5ae89070c2a18fc30b8b5909a613442b4855b08262d5c48d85730b92242c03fcb53097e142a009c4c105da048408d8111023a0b9c25d811f043a032405180d1019a238444d80cf1232194c0d883750206004c03f8265055e0da431d891d0f7a1f04761845505123c4c2ce85f30c4e15441fd856f09d212c448d40138206047406480a301a2048408d80cd1136033c48c83750ca6034c08882e709760a141478013161a1dec0a4874e8027032405180d1019a0a14081811d0242046c44d80cf12320dd432980d3043a1304176811105ce12ec17884e90026167c31f8369123a115414485230bea17e45278f131d9e189c2b784b1123613b411d89050b86242a009c28f09660b7c009839882931154228891d0292244a009c11d0242046c44d811f11c21fe455882e70976004c33686d90972247428d84cc851f0474090811b1136047c47087f91562130417684e309ce14ec29c841b1212244448d8065166a2c845968b1709d613b454980130bcd0a1608e811b023e23841f883fb122a0b4c48d42138b02026a081c11d0192028c06680d1023611ec488847d00fe0b9c25d853902060a24141891d121612e40cec58f0b05040e05180c901a2033408d811d08fa01fc23d89110a7e2424155811f11c211e448a82d312360904090889b019e24641ba81b1098204442628e8d09d213ac193890e819f032405180d1019a046c08e81211136047c47080cf003a243a067c11b023a048444d811f11c20fcc00d89048147032410e81210236044408e82e7098a12ec17882d5019e2434456819d0206239412080a309460dd41b583731336264c4c785330a6e13ec03f89710f3a0ae40d2829510d1028e06482d50236033c09088ad014600744c7801b07e62592051c0c905aa040c47283fb0222046c08e80cf121a115c0ce80a300fe11f43a7877b0f6a1f0c09088ad043a0b9c25d899b161a099431d863506d20b442e486270f39028e0ce80c905aa040c47283fb02360474067890d08ae044410984a90d3a1d3c3cf8241024222b426282f1050a264c0518ee30a6a13a414689710baa1e740d280650ae2007404189950566263a051c11b019e032416a8121115a130426280a2850b032416a811b019e048445684c1098a14cc051c0a3003a0c9c4c742138192046c067847b1326045629f817c814713a4067811b1336032416a810311ca0fec120811d121a115c09088ad043a138c1468b0d0f3a1dec14a80a5068615c42b985210a4626544be89910146293a081c19d0236033c064811d050a0454081847908fa265c169807e833b046c067811d05ce131425d82f10ca61934327899b00fe267c77184170971045608d80cf023a243406482d509820bb41fa83f107f226544cb898f05a601fc10986a50566067420d84b1171e16dc2c2897d130a1e741478239056a04520cec11b024222b4283819c8567046c09088ad023a243401f82ff1321084e26282f104250a1608d8121115a1314178837506e6266c4c782138a023b8a081c0c902360474067890d08ae048445682d502221314178874f0bea1ed47478ec90206266c7718501003a263a081c0c902360474067890d08ae048445682d5043a0b9c25d81030ade12e43ce85210a4626445278213132a007417f898e8147046c08e890d052a0a1401b80a2850b0b9c178819309b604dc17f850c8427046c09088ad023a243417382f10aee1a0c4be8037032604dc0cec01b12c9040e08d811d121a0b9c25d8b27133e12e42c283af1329033e090811d0192031c44f819d12860dd40d8811b020601fc32680cf08fe0b5410e84c105da044417384bb0c761f043e1859d0aa213a413283690f3a11543a783fb11ca084c258426585ce12ec56242138ade1ef478987c30222047422a86270e9e0a3c1fa892f0b1624f20cec11b023a040c03f864d019e048406480c7113e11fc16a821d098a0bc477184e9051a18ec3ce87bf0f861f1422a8ecf033a2394281801b12410676090811d113e044412083fb0baa1d3c312836b042624ec0d285371255040e0678121023a0324063889f08fe087426082ed02221314178810312863b8c29a85310a660a34495893b033a1e740d2806106d62ce4327863f151a2cd42098b3111ca172c2e68a0e8207032408d811f02060a1413288e4850b048408e80c7113e24ac03083750ca611fc16a811107f60acc14285f28567047417384bb08aa114420a8947127a12e41dc8b28850b1ae45824103819e040c064426581de0b4c05a410382420474063889f06ea194c23f82d5022214ec29f893b00c6067408188e505a624fc1f886a682070fec081419d823a0b9c25d845508a2251c49e81498b0212e2081c121023a227c1ba81b10ca6130408884c50e9e1dec2a884e909d60c9c49c40cf8242047406480c7113e1ff406782d5043a))) (q (q (ReplayFast.packedGroup 6 0xe42f885e9119d00e646685f711bd004e09c805b0072046c08e80e30026028c5a58517011a01fc090807b167a3a14579802f01922d7430b861b0a5e1dbc392832f065a033445088c908ae0ab403340cd80c62c3a064c11b023a038c00980a3011a01ec59e8b4b0a2e0bec55887970bca016c01c811b023a038c00980a3011a12cc16f861d01922d5c1cc84df1d41019e14380668193144c2f485eb14cd01ee094805b175205ea02dc05b023a047c1e4809880b7047426284bb01460d4c090805502fe046c071801300722d2c28b808d05ce047c25c8b570c2e2d7430e852f0eda192c55683a514b6025a01cc11b023a038c00980a3011a2d2c176812105ce131425d82f105be00e42b085590aca158c1b48b5d16ae2d0c46b861d08422ad41a98e85167a082c51b403982360474071801301462d2c28b82fb011a01fc26082ed05ce131425d82f105be2d6406485e5158a156c2b485670c062d5c2098b4311ae016c5798353005e01ec01c80cf156a115c4a8403996ae188c01c407b88fe1214565832e80b72ac4090811d1d0a2cf40f38b3f042e288a01ccb570c4a145c090811d00f600e402d8af280f7048408e88a111920ab4033c26714921bfa01cc02f05f62ac408e807b129e29a401c806700c6387c786407b96862d5c57381110b960334156807a819f2d5c0468ae70242044408e84c50976033c579835314d6254455d88d5055a0a1c2e5807b80f61bfc13340cf96862d5c1768121023a0b9c7428b3d041605f40f3853f161e28cc03188c48193046c08e80e300262d740648b5702360474071801301462d2c17d808d156204e405240c989660b7c1cc8013023604740718b5d05ce2d640518b4b05da0bc42ae855f11ae2d0c21080c902360474071801301462d2c28b82fb011a2ac406785eb02f605fc3cb40cf82360474071801301462d2c28b82fb019b390459f40c98026046c08e80e316862d6417682df167e08ac10b8a5281470ce419e817b02fe05f40ca833b06aa046c08e80e300262ac429f853d04ca2d1c59f8b5d05f2028c26a80a509ba2d5a052c51508b9028e28a82f91562028c22e8b5681470bb417382f105be15642ae855f16b2235c5a183d1140501fe066807f022a0cea03fc11b023a038c009808d027201fa046c121023a0cf45d2805b80b63a145d4407f82360474071801300fe2d2c28b82fb0c362ac43cb407f814601fc14380cd0c660234064811b023a038c0098ae715621304176811105ce0bc416f811f0c7e2d6430b84d309a215a42b3855b11ae104c5ab82fd014a2d4c2e4854f0a9a26dc47a89c308ae146c51587890b5616a4154823308f20fc417740a585be0b9c17682f111ae0bf45ab82870a96048408d84e90a16142405280cf136e22dc22b8b0d0d6a03aa052c4e916862ac40f084bf167e029410b851d14450296090811b12de029445440cf8242046c06789b911720296586877b014a117a067c11b0a4215cc2b8897f05fe260203fc0cd011a03242a5811b023a038c00984c105da18fc5ac80cf133e185c29184d309a215a42ad896d08262d5c4ce85730b9201fc4be40cf819e0234066863f023603240518013023a038c26082ed05ce12ec25c8603051a2d4c20d899d09d613b44c78965166e2bcc08d8121115a00f4159896d09ba18dc2cc40cf811a033431f80c902360474071801309820bb4067828d16a6106c4ce84eb0c42263a067c013023604740718b4b011a033431f80c9024222b41ba80a31332115c08f88ed15ce1304176811105ce131425d82f105be267c30b82950a42159c2ad899111ae104c1a98419133a00dc1fd89ea819b0994046c11b023a038c0098b5d019a18745ab84b305be07bc067899912e217a404689a0819f12cc08d82df0be217ac4ba89bb011b0e6429d85590119033608d811d01c6004c5ae851509760b9c1b480c901462b9c25982ed05e20b7c4dc899f08ae17dc14389c70732033406782ab055209744bd898b168614fc2dc86bb0676235c2108b4a819f046c09088b903622034558811105ae0294076803d007e1e5a066c11f023623dc1198241131603bc4e140c98026046c08e80e302420b9c25d80c906d22d7406680d11372267c45c85f7138e14d406980cf12f5034617884c5023612ec17380c906d2004c08e80e316ba033477184b305be18745ab8103133217a406889a0820712cc08d82df0be217ac4dd80d187ee0e62066c99b136a17c44df40c98236033413280c90a6a14fc4d540c984ca033408d80c912e614cc4bb40c984ca033405180130236047417384bb023e034406989ab137e14e406484b881a7046c26282f11dc614cc14689ae81a318fc08d811d01c62b9c26082ed0242044408f861b08c20a5430b855b0826034c299899311de22bc06889ac81a70a5423081210236044408f88f3133622d44de80d1855606941208a4905ad0336009811b023a038c17384bb019a2b14090811b098a0bc40688ee30a6a2c3c06988b900ca25ea069c2e7097608f2068c121023622d406880cf12ed034625d82e7023626fc25c811f023a14ec06440cd8c3618542f280130236047407184c105da18fc30b855b08262c3c08d811d01c6004c0518ae70242034406688ad1336019429a897081a3048408d88b3136a14d446e40cd852a118408d8111023e11ec06680d106d6) (ReplayFast.packedGroup 6 0x2ac439468185160a4441f808f10010dae10d884886bb12ac17282d301f5020e1b581a30246049403282b903361b8433086690d021f04041835d1d2a00f41e88827030e32520dbc2dd036e06f4087891184f205da3d8c08b05a6021a24fc4ad024a127c24c888310e61ec448849158aca3a82488ccab00ee311a3d8c0030b3e16842d3887d10921ec44e688ed89c623b2003c00304f609e412b8123000e049448880fd15fe1f4c69e8549115635145c484e71a86244e1e887969223048c0928c8d05ea0c72487c55d073e1374478490d858a06e417b490b80ae0df449244b1833a29ec0d8824909b212c2484c4d3120f0ce41d083a308d624161fe859091fb118c1fe848d098d23c6478830a91ef108428c85fa91eb2e1c77d833a91e71fbc1a486b1067523c618687ef0741218e185830907fa218a477c34b061123b626b8a3891d707844ee444d889a1aaa3adc2090eb51c66078871891cf14546ae478582461e12371c2fd0dc51d5e019875691cb0be4336451385f6144a147c2fd051d238617c8ba091bf2dc435948dd8a2a35d246ac51519e9233e126820a919b2adc2a148cb833e0bda464c1570f850ac65e882b118b9211e59785490702211a462c1e1016e027231bc6370bfd22e62718ea6916f02dc05a489b8e2e1c6c71187799c721de22dac3d10b691eee7098e0d1546226c0a5474987a2085c3a486948b6b16d41c887310e72383433c88d303c207243dd45b587a216d471a48b587a20e42459c03508460a3a2e1c5150b850fbe2b283ee891338e424448ad884a3762226c44d009122ae092812319c922a6019802b1899175e0a885d6914b108c51448a18382022a44fc17f0f2b1e540bd489b82a2258a1fdc3fb1c69215e6af85191add1ff601a803119910cb616f84bb05ce0a0419647f9884636723e1c9d7026117362e681308dd318d474b817f032a1ba2244c15709111c162e387048f7b00cc0178c0681eb03d449245df841207ac0a0817f0a5e186c2cd85970ab2141c2ef4415824a10523ddca5902991ede158818d0be51ed62cd8593049e2a3a352c1250d491ece0bf8176840f081c2cb47ad88820ce2226c53f088211323d0c02d18191e7e369814c8f3b0a943094797824a048c69c479582f2095c518478583021bc22a7c0350a9d1e0612484b08eaf0d643ab86888efb09dc0be477b965e189c2aa85568ebf095c536432b86560e523a7c66f0d8d1d2671c8b248e7f00c4610473789ba13846b5470f86aa1eea386c4d909ba31b2384c63f0c311bfe1a486108df700ac63c46e982ae2ccc50046e3824e10941308a188dab1b4c3758b5e8d8706fc77146bb8376064a35cc10f01691ad671b8e068d5f295403746ad8dd6073220ac41513811aae220833a8d4f05544eb81328d4b00c433546a38a2a290234fc2f913dd129e1e88217094e053234ec1570d8e1b4c244c13109122802253c4a70da51a5e17c83c48d2b1c6c39c84a48d07085c0b9465987be0672328c6c90cf22d5231dcd4d02ba34da31cca3f060d17362e6852c851b098428a828c8c6f19e43d6463584f605ea159c423006a0aca313c4cf0c7e215c59744a994260d2c1aa84a90671189628a8cac8c47063c5ce4621892a0cea30fc0f1013117f6268827303be0b140be45f984d20a740bd45f784160a7c04c45f5849e12c22f9c11d024201522f8c0e901a9017614f829d00ba0b9414f829d011601522f7c6650d8d17a619b85dd891e111a2eac29d052e05ea2e9c1350a5e173631e86c28b8718742ff45b983e60bda2a8c4d1099e15422dace47072116ce162803a8b3b1c6c18a40f781ee063c02a405d80ba0e0c02a4343868e0d0a2c8c33b170e2a822c7c11f023a025a2c5c1b7011516160bf80588b0704cc51086c48b03119c18945738c6617f22b8c70d0afd154631f85bc8a9f108c197453d8246270436481550e02122447f4535832a0122298c42f0671146e231846b0671144e01a800a8a1b079c469450b87ba0ecc1cf450388220ce227dc35f068e0cda274c09d016e00a2254c4110725129e73b8e57094b0c5c1aa8748894709ec07744a18d8e1b4c245c1550e02052c244c17f143d121e22a8c9e88c310ec54187810675117e2e3819c88bb1afc37185e288b706c41d78ae30339116621180351c41115e0aa813288ab09e40ee444d84fe1862225c25d1381107e10683cb0361106628a851719a1105e2108519020d105671c8a4b07f72d6c70443f98a2a33621f9c17b14f20a021f8c20d03610ebe0c78ac886e706542a44343869a131a196c44700250b5e39c8aec85ab104419e833885a70624168c19f02f10b0e23386fc85673c1c73142ad80661aaa154c12714450a5617e86ac851f049c784428d824638ba067c2a9019d0a1609383c484cf048c3af41178ca2045a132c55d0f09097617c8b8c84830034384423d80562aa211dc4d9150908be26e83c9061505be2b583a282db05bc175816c843b0c9457a4213806a2a620d8c5611d3106762b08a9e82930b3c5b9413985862b5208ac47113f504462b581de8207138418440ef8ad60772076c4750bb903ae54984f881c710441e583a281a71134255844a81a3159411381da819f0a0c11785ee819b133c1a2830901930de419b40a39d921a7a046c39900ff1564750407b9c6e0532033c62b0afd016e1e887368073)) (q (ReplayFast.packedGroup 6 0x1e8c315861d0af5061611385c4827b2a241f1822713fe0342093c449096e0d8a08cc3551562048c092835f0f2e2a2c69e842b098e000c2b5850a81a706140694113824e02c4001827304d22ac40bc88cb0226000c08c821f0105049e058801b091e124425781750a8e06fc07f41198162006c2478491000609cc134811902ea000c5588547037e16e208cc00303e602c4001827304d22ac416882f68227006c248848f095e02c408982eb023205d407f41198232044c00180b103e2049c0ed81191562134424d41138162000c08c812704e609a455882f7030e19d40fd8112824f000c1398269156207447728245157a19d208cc125024634f400d848d0926123c2578003016209cc1348ab1024604943cb811903a202d412687b1191a0bdc0cf831c8233000c0928123016209ec6a282791156006c2468493095e03446a183d1151620240918125191a1ec403187de8163006c0018ab1024604940be81270356067c0d0813d05ee06641138d430162066c0778d3d02f60a9448981ac8163006c0be80b1024e049409181ab000606840cf8ab1027a0bdc0cc82271a862b3c08c8d3d0bf203ba08cc8ab0006175408c835515161e5a0d6c491091a21d443c85eb109506ae0be8127024604940018ab11a8a3adc54d82c5048606a601d8634834b0a945ce41a38c3a33c2093c0030346075c162817b030e049a0d1c1fb0005066e2fc8002833317e40eb411981de2a6c08c8185888e119419b40b182fa0b2c00d849300062ac409181251312067c0bd8127027a0bdc01d82a501de075c22a8a9b1daa34f4058855f1a8a350c6a0861d10ea0f4469c413d800604de10f81f303ad049e0018ab1105e0bdc0f8821f03ad04660778a9b01a503fe2a4854709c63b8a047c1750275022e1418230810715ac0ed406184e605f200dc00300c2023c00d81f70115006e030800303f6023c04480831562000c13982f700c2023c00d817503e2050c07f8002822704f407fc4d103b5023e041801b058a2ac40018061011e033e10f82f6811f09a4417408b84d2075a044c1d7000501e623a80fa80c3048c0928c8d00f2006c04180031562022c40580891092018417b808f04f21fa44c487d310e61274441886b056a169c0d18e950cf61f12047c8490006048c09281df03ae15942b4824f1a86052443e85a3110501860018269011205ec0018269109a0b8c4248123024a2d945b0807900c2006c558803b03d220fa044c0790106000c558808f05ee09a4775808902f5023e10f80028113063c072801b0106000c4c48227095e127c04487e2811701e404180031562048c09280fd143622ac07f808b043e0bdc134884d018a200414f82a71536077443f8d450abe18746a0408b800603f450d88ab024604945b28b6100f2018400d808315622124045826904f605d417b8827045a033c37982e105160a4c148883f10fe20040fa847506cd022e4248123024a2d945b080031562049c42681d71d6e03146a2880104b60a7c17b822d15ae086a03cc01b0006048c092827305960b14166884d1436202c4558883018a200475b80ed15b23512030c01b0342022c3f181ad102e006c0d4882702ea023c03080831562048c09282f7031e323403c8c2880c3000c1258060811f006c04587e30352209c0ba81ad102e000c09b806101161f8c0d488270316006c0418ab103420bda045c08305ea21ec0d581af104e205c045818d0109022e00d81750106000c0b4858d00c309140eb401b9072006c0d381a510f60bd43f1401b9072061404180031562049404587e30336202c03081990dba195c047826904e60bdc0678849048a091c40b801b0fed033e1168127024a086a047c839024a061404587e30336202c03081990db619540e78119010604245588127109a044c40080cf01da21fc327828905c208b404782f6819f0a8c0bb408f824e20e40c2819b1016049404587e300c2066436d8655109a044c4008661039e046408481b710922134076887f0c9e0a2406782e1107e08cc04787f6836f213441c808b0fc6066c40580610006286c08481250592220c63d8cad018a08dc56c419b9072022c3f1819b02f9068e0018127024a08b410f836a8337061404180031562049c092827904d209cc17b810f045a087c24e884910d6086c03286f70cc206620c2c00305720aac15b8883109a202c13c87d282133a5c001408b80063a5c04181790212022a089c0c5050e098a084c4b707060e2442d887b0a4227ec43f40838006068c172819f01061f8c0e281bd0382244440b8109101606dc3e9849d0a8d04260018911104e20e4091812502260adc0cd86db02121b5c01b81850c6a0a4c148887f046f03b4400410990f6194c41381230db6073c36b810910020a441708185046e08fc0218523107e21f442d887f0b0e130a084c0fb08e611d44114083833e20e417281a30006049408488170376070c413891110f6020c4058061056e0664370866909fa00dc01e80411002216c23980fa846308dc1704109833e20e40d18003024604941188c8d030e209c488808310162c640844231833e20e400180611016025404141098212006c34087f68107067c41c82dd00062bfc3e9810f110611dc24e849906ba21ac43980831001042608c812500c20adc0cc801b0dc2073c3fb867f05c2042411884851092) (ReplayFast.packedGroup 6 0x2d438f820d1c2638345c5814d00ee144c55143738bd601ac5d784b3098a12ec060844906c601ac5d5841105da046c16f811f0a2e12fc05a8b8b045611bc31f84e706e517ae035845916862ebc25984c517562c741b1835900ee048408d811d114622bc06388d88bcf383414f45c1966a0f4459045b382aa04b224ec2fd093916365578b768b0f394414145138042225a287c20d04ae0442237c05f08220d64198846f0e3d1336709823e897f0f2c03587571755127624e839489370be424d4409846e1cba035c06b065b047408f83bb013101c61dd8a8880d7071c08d811d099a143c28985871736163c2c6832d165201c4035805f01c101c62c3850f038e1334289858d065a2ca408f811d01320c6417f80710e2a3a1c2048bed023604743d680df01c22fcc06ec2570822170a038caa306aa0d6419b8bd480d70bb4173820b17da0be4090811d05e20b7c08185b302a212fc02a88fb00ee287c0a580710da601ac06e806c80e301c474f814a80d7046c08e835506b201ac5ea814b0d560cec36780df17e6104474385b984ae170a2d9c33d027e05fc53d80a517e5018e5948b9b098212cc17681210236047426282f117d22d24193817102ba22f44b3807700c62c044f0851106c5161e28781c70b1a161a2d1c00f02aa167609d81328b1b0bb4173858f09c2082a2c3c513023604742c680df01c2095c20885868b1b071c196ca7b0659161e55683a516562772287c1c7098212cc08d811f0a1e155e26e807e8a27071c27f450f96a22d3227fc4c109660bb408d82df023e0f9c11580b4899b047408f809907922f140e382ed0236047417382df023e02642c783a503c2082c27084cd079602d4106822b1c0e1bac72b8e63082229ec070832c899b12cc090811b023a12ec1c887390cf2073412b801301be104402f8445051e14440068afc8997003411b449f9cc612760058738865b12cc196449b8016167224cc33f046512162e484fe88ef1d0c23ac78f050511be08d811f1c26383418b8e0907962cea22cc11b023a0382225caa300161c6a20bc35915451026259811b023a12ec07080df04fe110a09dc2370d8d000e001813a878b000c52e412580060492026c00300990f0e001844a86d7000c20b436780060f121aec0031c2d0c76001869e85eb000c34b42e180062392168c00308b10ace00182b28593000c28940a580060292163c0030cd5041e00181068573000c54a42b78006284214ac00305290ad600189f88557000c3bb429f8006179a149c0030cb90a4600186628517000c333428780062702141c0031c6509b600188c684c7000c70742538006133211fc003145508de001866c8017000c00541fd800607f2119c0031c5108c6259811b05ce131417882df02fa03fc306813901a604f4140422180061bc210dc0bd078602620fbc3c1078e131a0fac0bf013907c612981e9837605c20ecc4d90a1d074618f84f90eca0c520e7c41b151e101c1cf41c5880610241cf41b7880217d20d7c379064d06b628085568357289c1cc41a984da2a6a0d2c19b1a2622b46e8419b833637842138d148337108c2108d1c833306340bb413b94ba1e7a092c2fd0cd9048e12186350b663a5a084c7891c1a384c1e882170e76221207dc22103e6076a077c097013a11bc07d40e587a21a0a067c08301de05040a1821f044a2af2030c00f02aa27f409940078342232a001c0cf00c2001c208800304f615a430c8ab101ca04240ec82c902f62ba40be410980c204240728061000e1044001827b0ad2186455882cd0351044e13d89a481cb0184001827b0ad22d9a067c00300c215a4003841104f6069430b408f811e33d4676842119d5023e75f8427084a357a044c269033101860448061000e10440018ab1024604944558d45084e109469d808f1a790226003841100062ac450d80cf01ca0224163811300762dea089c0950005039600181f3019f000c13c80070822039450d8ab103ae0b1c04a817b03660a8c067406180062ac455c811300c2000c0f88ee502760944171818d13bd04ee001806103e2001c208813b0672146c239809e8113000c0038411143609e455881d7012a05ec165803a80c3000c5588113030e062c17b827300c20b140fd808880c30184001413b8006001c2088125023215ac1db41198232368c67e84271b29046608c8425084233ea08cc7f91a09044e5588866816315ac1d0408f8ad6241a00dc51b1209001e003801b000602c413c827b0226023c08c813b13921aca09dc003000e02c4558801b04f209ec089808f02322172093c1790276076c26d8b02823311941998448811f001c0898003016209ec139826904f2006c55880d302320bdc0f88083048a023c00180b104e609a4558811905ee006c13c827b0226034c00381f10106091c0bc818d1732025a08cc007030e0b42003c003003602c413c827b02260464069856b04e6043c0918125191a09a455884cb024e04e4003819f05ee087c0ed824b049a02d43cb83cb07ba1d5c69d83370fde0d0c61480850f8d001e0038546824f04f40014119800602c413c81130246049413d8d451156006c1aa81270232350c3cb819b07960f8c1c98d3c8337048c0928003003602c412b811304f222ac13d8d45024e04646a180d103c2089c48a84e70aca132c2e285c10c66171c2c486011a82))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2bc073468788821a1a38acd5503ce377200dc4d1087a006c1d1470986b20ada37dc34f0d991be64e580988037134421e801b07411bde03280268de703c448546f186960ce22f0c48f0bc20c1c186837909a20d8c1cf842b03a51b860b7801b016104f61aa8a12809f013c57f813c8dbb0bec19f80a48db707745b3803a8daf15a4787812308a91b3e153809e8d630ffc0d7431b8cfe0c6a34fc3b5061a13441db4697860a13441d046838922110a14cc29904ee047a340c3251d7119fe1528828881f0e3423c825e857f11ac1bf812084ab103c12a8412852f0a5c15f811e8cf7108415a467587620482336c6ab009211043f343359cca131419a466b866e04b419c466986960bb2266c2f9099a2212333c3b1081a0714268830a89ff0ee427f4663805a1bea330c9f10505197620583790241195e0aa815d042e35ca31dc63b02aa057c6c1465585f60b1a237c155001e11ba329c3bb0b21193e4fb845504f202540f9863582f60b1401d460184f205f401d8b7a8bf3158438445f586ee17ce19183088bd715741dc859085cf1364184834f05cd179e171824b01dd17061fe83e68b67108415c45918b220e7a2cdce6f062d033e27d842f0241004e00980ce8b23004c47840078026001a2c7c01310c507de00981f68b1b004c486401b8026006a289c01311e91446009859089ff004c48744c780262422091c0130245131600988fc8983004c4794461802611821a1c0130685116e009845a877f004c1df44bf80262ae225dc013100912ce00987ee893f004c46f445980262afa219c0130ce90cbe0098abc865b004c42242f7802620ca178c01310cd0bb6009885c8077004c01d42e780261d32118c0130865075600986f883a7004c358412d802629c2090c013098d047e00982f6823b145c197411b8e9e0902065c4e1027d031e3b183068187108419740938ad60ef40ff859a80d71454129406380220d7202fc31904690086092869c8033079c2c140178ad209ec0ef401584f60442009c01500d62acc0098b3f002e0cb4010401780d62acc00a8013167e048408e81d316c60cb45cd82fd155a163c1d281e1056604cc5cb86c70a222bc4092401580c601ac176812105e2047c00b80150032030c449401380d62acc02f8093002605545578b3c8127018c0358ab30ad62d1c18f8b4116a5004e02f806300d62acc26084b30236047c5a3831f16a61364009809307de2d32049c06b15662d3c1068227029a2d6436983d11cae031a009c4d900d61304259811b023e104400983ef09c6024c0ea8b4c818f01ac5598395169d0086031806b156612cc090811b023a12ec08f801f0042223c44880c7018a22643c6889480bf018c0358ab30966048408d811d0976047c02f801f0042223c44880c7018a226444a827b065a111a02fc06b05da0bc402f80c3955e05a202fc05f00c601ac55984b30242046c08e84bb0186227445380c5018e22ec45f827b088e15ac0e98b6d063e2d045be40c380c601ac08d811d023e007447188e901862abc5b68b1508dd017e03182ed023a0bc408f812902aa05a4096805f0462007447180cb11f108c602f8121023a227406588be825b018c0aa82f105da04a40b48121046200743e7812c8463047c3f9812d846e01ac26084b30236047c36386d3029a052c106819502f205fc09681e101a2020c5a6406380d62acc1768121023a0bc408f8063155e05a411880990b1e015c2f981e102fe2d1c5c88b6d05fe2c840188155001e204c1ae423185e201ac1768aaf02d2018c559812105ce2bc457e8b9104622db403b81550f9e009c33e829286e73c040a642e780c62c8216fc03102490a060188425093908c657e801116d9074e557806a80c7046c08f8063041a0a0426084b3065a2d32031c06304620cb45cd406385be0f2c11881d3065a018a0e9c11f023602d40358b4103a6163a16fc23100d605cc0aa832d0b1908c6140806b1566130425981210236047408f838b07ce2d341068231167e2c3c24f8b5907a222140b9871b02aa38e459e8e091d0a1e6457888e08463047c08d806b098212cc140838b169a083417c8ab305be0f442e08ba300620b9c14f88e11c1a0d541ac8e0917c20654118833a85cf048408e800d001e2c247428b8085bf047c08d806b098212cc140838b169a083418a87170e3639443c78e3908b215a413d8e970cee06547048ba28503046c035813d05021c6c55982ed0242047417382f105be0dcc46b8b2905ea003400788fb1d0a2dda1b9c11b00d604f408f8227016a0f2c2b281df04f60a0438b8e5106e61c4435f8e130e3603440f082f91566116424f84bf15e20a7a25fc49f00d62acc090811d1d0a17cc59e817f0b65127e0358ab302420474006800f15e63a1459e4459824204745888b3905ea00340078b0b1d0a2e121b9c06b15662cfc5cd8b11174d0a06035811b044e047c3d480b480d70b7c173806b08b2004c140837306720cb408e811f01320c0c53d84fe80d701ac1968bb317560be41b98121023a047c208805f0a222be404c800d074a127a237c2f90bce052a1b9c06b06e62be4090811d1756015c19e8baf163a0d642f985171e1a1c7435f8e8516d205fc3808b8a86e701ac58e85eb082201ac5d7802f0966048408d811d098a047c1b98b4301be09fc5de8bab06c614641ac84bf0662) (ReplayFast.packedGroup 6 0x18b426c8ddb01ae057c20182f905fa0bec6e8800500820c1c65f831915b5035e17c82fd09b2376c26882fb1ba2110468a841101de1b040d48c590d8a192c36386710cde18b41db8ddd07ce002400283a5098a0d9465f818102be01dc120804500460d0407480b7012e0784481857d04ae045c08080d683530bec17c82fd1ba2284c1a583390a62074c18383fd019d03be17d82f905fa37440778a130696125419c853103a60c1c17384c51bb60df42c2870281df04a417c82fd076e001462c8181026a078438a856904fa06a40ed80ab01dd0f9e1db82fb05fa0be426483cb0c66125c31f86051ba217046ee8ddf07ce2c1c11a84011aaa0c2c26c8ddb0b9216a4429878b0f0e18f435f8307067a0d2c62c81810d1e1b7a302c5670c7e18cc1db82fb05f200141e584611baa375c40484d909c2374c1cd8d530b9216a43c386bf07763a2c4378605111a15dc09981571b151c5617e82f90e2a36ca310c67f09710b36166817c876f0edc2ad8826876f156c17e82f90ff610b462c86d9076e139c1f3848d0c411fee17d87cf85fa0be46e8442d89ba1e8a1dbc2f905fa137400284c907fe10041fe83050b26208c11a833d0c3607842e98d5480830d24423403f8ace10b41db403d808200f401f882480831ffc02087fa8193032418244d780ee1f3a201c4030df10a5614a87410999077e13d81df03ba240c10684d691b7138432946558a2e195246cc5630ca5131e21e84c68277003c09d48d78a2a1cf2465c4db0f6d231e248884c8deb290c37a88bc90fb10c443e48bf8ee60cea45ec15d09ed22ee17a869491670f4434448af84921efc22348ad8a36101409043bd8062301a0e7c3bd039d22ae17d84270f3d229e0db85bc914b146414348a38b12060e0c18e4e83a3057c0e8479788ea150a26bc63302910a9e17d8033046d01e615380ed0f5a01e20e7c4d10742135c0ee829b039d1e260ff87968e030f442cc8e57162101f61ac807c8db70f4434a45b78f120cda09dc13b0e01092626885fd0db5073e2b5839f0106165c12485b7039d227626884cf01a2089c073481b869e0c1a14bc4030ee5092e125829680a3014440d42a5854a2e7a44cc24d00750916122824b01051a0e1c1808688bb117443d424789a2091c12681da8c4f09cc07d811e88eb05e456881bf0d8613ec0c9440f89ba136431384bd096105262e484750b55039e31f81b114f6103c2de40df8292037c07384690d05225e10b86d487f7085c1fd489586c20482449cc7b006a328a031c02d00c5224630c82c30c25223e10b807a9107145c45244898d92122203dc07b0e8d21fe17d8517050d018e0c080628b0f10842c342eb85d60b8c0c983f290fb10ac090487b83ce162243cc31f02ba18bc07546a7801e1a9a43ac49506c51bb624782bf0dda11941998ed88b13057c0078132881f16240db43eb87d6103a439c4670971112e17c844a809b0be402643f590e6020a051c3f501451e2627387888e1300cc38446af801a1aba3d8c18b0f6119ee28c867a902f0bec459445b85a6116a265c2f9099517d62fa8816830b15940c2479787921e5a067c437019d07d610081f48c0f10f426045f589b217d214dc29b0c0d0afe20282be8bbf137c2ef43c385f20f0a168c2fb05a10ace17d82b290e72aac57f89fe870f0e1c043486b83021c02434c495092e15222c3c5870729103e228840e90cf0bf409289e690c7185c24886128ee7119424681208ddb11942478ec0865b079c0c085e300221bb217bc7730b31048e176834506920cb417b833a802b005409184a28db709e404a86db02f509ae079826b01bd15c60f385710bc52176186830906f207da42dc31f13e61662426c4af10991ee613c81d680ab03c402a46cf82f6185423886fc875b10840fe423983020cfc12040b9845e0c1c23887b90d9e130a051c239075a028c05c401d952e240400e88da909b0d8442c464d8c9a21a2425c1e704da18ac2bd408b8c9a0abc4d3808a8c0f181c3e5484983aa10dc35b4847868a04823d1ca1311de39941bc87a28387070c0b4484585fa09b241fc3bb0739166617c825283e308240f5875b03e2166241cc4d90ca520ce0fc81a8905f03c404b4829876a048215ec4e103f60af40ed482789ba194a411c4cf09a6166240bc4d90b1d202e2b586529013159c329480589ba0ee4185480186161fe6268839e8fef0d140fb47f38de60cda2d9c5190b651fbe23581208fd30cfc15b47e786fa162a2ebc4e509ae175a3f1c1ff1645082e0fd8ed480bb017410547df891a11223e3c567126d1f1625e8ec68f8339dc39282ac8d5f00ac03b86af053d1efe2b487988c0307cc30047b1830e27b408f47a985fa0a7a2c7c4950b1d0af615e81430282091419747a3877e0bfc21b83388f3f145414187ab0b851e6613d82d983ba0b640ef405f874a017a260c3bb1d16134419c830b05fe13041ce47978abe027405381da8c6b17244ea823e85b3090c31a817c8457090c11582d904150896112827303ad1bde3898141028606ec08f41c18dee052a042c1c101091e3610b87a68f1318fc4234777800e01220b8c25102e10f4e1e9800702f117be18f870300ee17bc01347658cbe1efa3b1c30906160ddc0fb4757813a090c2fb474f896a1d3605e86f88e77273c01445f78bee02722e9c1810ba51cbe10b84848e3f)) (q (ReplayFast.packedGroup 6 0x20fc1dd8465091e3b9a06cc4d3008e106c171824f15c9011e2698823008e164a06ac46508d60e7205fc2f905f600fc6ec80851baa0c4c30e80be81a7133c40540bf8fda215400f881e813705bc55584350ce902362b582d880df0e0c2c5404b822a0da41508728808f0a841b4400982d6011c00489d906920d141a5883f077621f433386f880130d2c17e82f918b20d6c037834b05f20bf462c834502d6002421c804103ee1a046ed804b01b60364079817b02fa2e7c1678234809702f404c4009867a011c1a282f905fa0d2c046806f0012378421b80410096388c1a484c903ee1a046ed80bf0a5a026c2a58b2f1bbd02fe0fb87710d921be417e82f90d02376c20682350e06355204dc2fd05f200146c682171c6a1e5470388c904ae0bcc0f08d5502fa026c0c580bf000d012e17e82f909921b443b6852d0a9607dc3408ddb165e377c3c68d8c80130bf417c8d150822316419e8009000a132415d852f0c3a377406986c50d16012c07483c9045e177c6aa813503c2027a069c2610012192471180d5039a03a40f080d28577098400482fd05f200143b787710eda19bc33c87ab009607342e180e903c23774069c3c9013d023617e82f91a2a01bc2088047067a13246d9808d0bca034c4308493057614bc418880d0eda0bcc3d58803018a17fa15dc2fd05f218743c48ddc811b0be417e8db30f7e3782037c33b008f0d840b5837706660d2c020833505fa0be40378ddb011a31641f4833d057e355456682fd05f231641aa8cbf010e01dc02387e50fc21fc43f5847f05761684749876507a90afe17e82f903021c0c363866f048232fa037c2bf0081011e00482fd05f2001403b806f0d221a14023835b82fe06041788d54811b05ac199834b00820cd404682f905fa31641bb82bf1bb60b3c3b184e11aaa05b465f808702be135a167c2fd05f2001418c840d016a083465f8d8d00ee05741b942bf89b20c943b1408d85f20bf40b5833300820cd42998539011a376c26c83250a12101c185408d8a7e14e4299816b06660d2402083350fa60b3c02483990b3e0afc1ad84dd01190d6e17e82f91bc22f1c5e18ddd062618744408877111613542a6830307d621c215fc59f05fa0be46f08bc7178616c42ac8ddd062618744408877111a222c2a684eb07d6215415f8870866b0ec41ce42dd8756196c3a2424585f60be440f886d10aa0d6c3958370846327b4046416b868a0d240b481d309660cea0b4c16905f60bf417c816b06960eec6e8416b82d211ac181858f098a0cec1a941699d7205a417d82fd05f2374418584d109ba0e841da83db0ee505a60b4834b069205ac19d843d052e1be20b5ceb9069605a411a833d117e021417e82f9080208c46aa4169846a0bf417c816902d6355424a804108020d2c19e8085048a08c617e82f9000a132462c8ddb030208c42a586c30b9a2084278882c848b100404284e3047505ae17d87cf02d312540b4833514ed05a624a812107b605a42fa830b09ba0ed20b4c49506660de2042c085086605a424a816b048a0b741a4833303a60de61d0833589a21d8a16ec43302d212540b58245010a0c1c1ff81d310fa1a7a122c3fd105105ae0b4837906ee0c1c0b48377010a10cc1cb833882d300fc0428433092e0ffc1fe833b02d2284c26c843d046a091417582dd036a05aa16ec45902f22b4416e819282d3125c1fe8085086612f41ff833b087a0cd411a803f048a0bac0b482dd036a116224bc085092e0d1445f4497866e0212236c521105510ce17e82f90866363417c82fd010a048c62c81511aaa1b7c3608e0d029606540bc8ad10d7510ce042832f09b213840b6432f869619ac47742458ad60b64122826904e60cbc219446789b2202a201c4e111b10f9e30e839a85cf13742ae87b508ce1a6a05cc2fb05f200fc6ec861b0c3a375426e855d0f6902161a082fb05f202e462b8cbd007e37643fd808500ee0b9c3f6861d076f13fc6ea42e78ff600fc27f82e706261344238830c873701dc3f6434187761fea173c2fb05f237646ea861d0fda16041d040b98ff60f8c17387fb007e0bec17c8dd91bae374c05c83ff064e12dc1a787a5073637541898340817302e43fd43b585f20bec6e98dd7007e37641cd8dd50c3a17244468581062611b4238869681730be417d8dd31bae00fc6ec83bb045e02e41cd8dd5068318742e4888c85cf1fec26c82e70f360874191832d87c20482173c3b50e1509f63db8352846308c4443885309de2072118c231102613ac40c423189e213b44274101823e001c2aa854481af093c3a5403f820200fc06b410181ae159c1f383b7020218420d4c5f1013d040617c82fb01ae10ec1cb849f1aa60edc6ea85670b2213646e9810102fe05ec00a825708ba36c2080c0d708760be417d8567072e0edc24f859109b2374c6a98dd507ce00140808dd707361724437882d0dfa184c44682570aee04d4362827b1c46178c6d8410181ae10ec17d82f90202315c2b383970b2213641ed82311036074c3bd410181ae0e5c21f803701521be206bc2f905fa0bec6e880d70246355206bc0d705f60be417e8dd1069214c206bc2f905fa06a462c83b71bba0f9c06b86110ad236cc19682570c2a19fc56240d781ae12340808a7b0b81040618680ef89660c2a06bc2f905fa0bec6e88441091a03bc36081a918b2) (ReplayFast.packedGroup 6 0x347c0db8ceb09c2202a0dbc3cb19f60a8469080d31a26055c18f817281a733ec68f820d0486342404181fb19f6347c1218d0901a6347c1618d250542083467d82431a12020c3f181b71a4604442b585bd1d16001412b84110c1a1e7c69342c387960a84690820d1a3e33ec1218d091a2633ac3f18d23057f17240e842bb8ac61c82150c4d91a260f2c68f87c71a4e145417b83190f350a6e26c880b1a3d090e10b83e31a4907e628a8d2683732364692416b8e5e05a618c80f282570ee469140b98a2e001411f8e13063e2a8c1ac8c7881630d5437a40ab800a145c14140a387960992043c4e70c7e06742038114810b159c1a983b90762144c308407986ee1fba01fc6c30a8500f600288fe8077166c0a64009863e2d14521400580f20eec03c803f057602c4002800905421f2a004c00500f20aec01e80090222090c162803b057e07e42c6403d807a01e415d8aab0ad605ac04380b91075002601e807905762aac058848d0ad600fc13c817508920afc25b81b916823b8a002c00500f20aec55580b10ad600f40b581dd053602e44214005807a0bec17c807905762aac058848d0ad600fc6ec808705fa078404181dd053611540028449106e20ec055844f0c3a028c3fa400580f20aec058856b03c2077414d8083000a00f417d82f900121acc6a9812b04d205d40b4821f0b19001601e82fb05f201e415d8aab016202142b580090d66354c0b5800503c2077414d881f01732d0405c4005807a021c17d82f9000a04cc3608e0d0296362a15dc03d05f60be40b58dd71b6200243598d53057637540f38d8b010e085c35a8e08807f01e401f87ae857713fc03c416b80f20f8c03c8009008504562dd87810b8901e63fd803d80120cdc19c848f007a137442e403d807a0b0c0d9811500120aec17681930546175419b85370672123c0ba885d09a2077404f87150a3605aa01ec2bb05f20bf408a8c5900120bfc01e80790586002415f8537066d00f6004803c85ff0b0c08a800915ba0cda161c1790012021c08a82c30faa0aec17c82fd022a316403b8cbe858716541be8336822b13ec004833905760be417e80090cd2284c6aa8115025a137426c8ddb02be0bfc29b816d102a20642908525103e0b0c40742ff810e05b440841159426123c004811485bb1f9c19b42cf86be225215fc00902d20afc291852710bd0afe00488650a4a222a15dc009067210ac122c16f066d074e13081cc82df010c1dd81d3060d05ae004883d10821484310884282d30024418846d104904560fb830680870eec3fc830c807b00f43ed87c900861f42043c009010e04544c68009010e04540ca816901d20c1c18684cf09a20e841cf843107fe074c09083850a8905a60048115032a0bf417c8ddd066e05f41af825700120ce419b848f0d660bf417c8d55060e0c3426c8ddb064e117425a88af1b6504561e4819500120bf417c816902d604546ee8db305da0ce40be8d5504ae183c22e8b411bb505ae17e82f902d60eec6ee416b877605a41d2819505fa0be46d98de10c3a002417e82f905da05f46aa82570ae105a6004819507760f1c3df8337067202542ee411580122a0a077c66b061103a6215869e81af0cdc19c835f10f9021e17d82f905fa374400480870206354c06b8dd302be0d0434b830509a213741cf8dd5007e02146ec85810c3a207a06bc2fb05f20bf43cd8dd0810f002404383411dd9021e17d82f9010e00241938dd3096e0e1406b803f010a0d043598d5302be206440a85210a4a207c4fd880e81af0bec17c8dd306320d0417d82f900120bf46e882651baa00143598aab1aa636c40af887b03ce1b042c1862f041a13e42e380d6810f0bec17e82f91ba2002400283b10d66354c043831907fe0c9420582651556374c6ea8db102be21ec0f386c10b0618bc10684f901af17246eb8563144d021e17d82fd05f237441d88009060a134426e84d9073e0f6c1da400980120bec17e82f9010e374205fc4e10f6d026e27086a0810f002417d82f901361a6c6ea80bf007e02140748dd90c3a021c6d8856b016229dc17f831302d222044368365070211ec122888a810f002417c82fb017e021404d869b1baa021c00482fb05f207840f38ee51aa5021e00482f905f602fc01f8dd9010e026c34d8dd50c3a03a406082fd07763a2c2b1831b1bae2204421886d10e2114406b847b111a10a42e582dc817f20fc04dc00905f60be465e808708ca10fc6ec81151b6203bc6ea80bf01360d3c1c1858107ce315a05fc00901de11942598169070602fa077c4dd04ca0ee4077411580120bec17c83b700120be417d8087087e376419e800509920454259839702d208d430e834f1aa6315c0f385d2822b045417c800905f60eec1cf856302d6375a08ac16f022a158c725416f80120bec17c800509660e5c0b48235069e354c62b81810dde08bc6ea411580120bec17c8dd705f6002417c808704ca375421a80f3063207541928dd3090a362a043c00905f60be46898087022a0c0417f8aab1b6220fc132880911b210446ea8dd91bae09840b78aa70dce3a1c2e1416f85f60be40b5c2171b15045604380f387762002043c009007e021c0b484b7095e0e0c224869b017d021e00482f905f600fc6ec8cbd06fe0ffc259869b1baa1874196835108e2315c043839a81d300241bb887481b7))) (q (q (ReplayFast.packedGroup 6 0x14148428b800a0a2a143c005050d0a0e002828284db00141364263800a098a129c00504a508fe002823e846f001411b400b800a002a110c0050441089e0028a4a830b034411388a703090b1e00780db800a0b1a051c5610f3100660698019014633f406d8d05000a340c28c82831ca20c0467c42a188fa193206dc0050032034c68186d91a02036c67f8ce50a2e0a1c36481df03f321ec67b40a38032036c67280d303f233e415080a31a010a8600280d319fe341445286c910f6082c67b41f99a0633fc672851719f200140af831f0c6a1b6468040db8032034c06d8cfd1a06136467c81ed8a2e03b206dc0050032339400784d901a60c14682851919f2166406d82c68147034c6828519100a0c6405182f681b71f04449401981a60a8400c8d3519e614640028253001e0a9c644408387923bb200cc2a101a6020c06d81ed03f200640698517000a0a1c33c82fd08420a0c728823f1c1a05544a482a91a0d0bf6688850d1a6500ee0028d111a3a34c410b83d10212055c01d8731065608fa0fcc0d305fa146426e83c9061a0cf40fc867b042e00cc63e42fd81a60b0468842c584ae075a0f6c0db01060a840f680d285530f4417b8759071d095626c80ec83db00140aa800f03da146445281f90d9204cc0f08005041a14641418e510842075c12b86610b4e278a0f6c517000a347411f8e131166322a06dc0830542036c0f6825501a6006600280190552146410b823f1a1a21e468342a985fa006212ac00501060a8406d81ed01a6082c6978d291a5614640ab8635063e3452105c56b07763a2c55583dd07c2112425b8a7707ad07b6150808301b6034c0f684ff1a5e34a4685851902ae082a0f6c4dd1471036e00280d301b607b412a8d2f1a56342c28c82a884ab034c0028155001e1e6c1dd83190032229433986c9005223140994019801e055468880191a6507b6069832d1a5e342c28c825481b7136406980db0a32119c0d1cd15000a094c392823f1c260ab464140db89b2202c69740838542020c0698cf518f201f46744083800a0a8467a80d30a3233b419a8cef0106339c10b81a319e2172423b823f02920f2c3178633008603cc06d83190d7a13ca0d1cced09ba07b2041c00519de33d40698519068233c42e482830c96068c468857903c20e940418aab041a0b121a0c3b904ca1a6c17387de866b33b406982a119ea14641dd879b1dda0c6419e8ce913a231e2196c55d10710c9600285a285430a8414a80d28627001414386c902aa003c0fc89f502650a860698cf3054200146778517047e383436c8cf103be1e3467341df800a15a40ef42a199e6034c002875519ce085c28b82a0860b136450542ff800a146417f430187a2278a17fc3d10b0d0bf628c81f885f7001445282c39c720b0a17cc0050a790b161e5847685871b242454019842e0062160c51704a90aa60f3821705510a8611f8e0d1c1206545328e408537055c0b54295800a145c29e425582aa082e10b816a83f305540b541ef863e1332076c3d10529034e0f781f901da138453d80d283df001407684e104a61edc60f800d078a32020eac005014a187419e8e7b0afd07462b282bd041503b667581d11a1233ec0aa81d51a4203b4691845d10f6095c3608e0d03de052a076c0d309ba156411783c9061a0dfc19385d90436164c53d80ec83ab003c67d815501a60fdc69181e70266018436281951c4629940e641d199d6001406980d103c215940078cfb02aa04cc36086bf1c2618bc0e88d2104da344c18f8aa309ee14541aa854b165e349a0e8c72101a5070e569888481a7034c6928cfb038607540e88d0880bf138444d805e83ab034c0ea8d23041e348467d815d1a26090e1e8831f15a6393a107c4e11636059c0fd82250ded07563c481d51a11076e1e4809c83ab33ec06981d183aa05444a486d31cee07420eaccfb01a63b940f088d30dca384c0e8cd1300bf13842da805f1109070e675800f19f6055469281c31a12252436986d10cca388c46981e103ce348c1e4822f063213a20e1cceb01a634943c48d23038634842e48d1307a207420e1cceb19f605540698d251a260f440ea820d043e05340b986d106321e3c2d685c709c6070a0eac0051a4a33ac3c48d231a2607540f080d3001e33ec0aa81db03ae2a442698d27041e027412a80b50582043c1218ac284ab0014069838b0b8221a4121c19511ad083e05b82550176070c18c873b1109070e26c81d9038614220eac00501a60f4426c800f19f6055409986c10d8e1b1435f8e131cae192c136888506323ae41d288b9071e15fc2f68d2682d70014502412b913e1f0a069c0d30256100c68f40d399f6347c0958d2501a6083c1328d2302d6348410e84e110722dfc41f80f31012134c37681d51a4e124412185050a81090e002833d1a46032c0bf80a48257347c095856301a60e7c1dd8d1e841f347c0698a0d1a1104ae6928ceb19f6344c0698d1f041e090c6848aab0536348418f84850255090e0698d1f04ca348c0f386a6841f034c68f820d042e0fd468441b983a21c1445141b7800a0aa2069c3cb1a3e33ec1508d2101a606dc684820f19d613841218d230372344c68f87430f2239dc1dd870684870f2c67d82a11a42034c0db8d09041e33ac27085eb1a3d083e6898157041e05cc36883191c4608bc3a38d22836f) (ReplayFast.packedGroup 6 0xa3c03180c1001a30cc0ae84e70aae0ec40628731079602cc0548391010a1f32062c5610962021c3a740b9809a0a3c09780630e9210aa026c28f025e018c026834b14260ce41aa841115f60e4c1e580b90626326a05cc031050a031a026c12f051e018c23e825d024a10a4026841f19350136031847d009a0494236404d80c610a409286d304ba1ce461b86d50d2a02e46b982930cfa195c026831f038102e626c82910d523a7431881250dd601dc05c804584ae05f40bd819502fe01b40628044817307340f081a91cc6104419d835506c202e43b1447f94f606c42a88401019e0ce41a68510851f04bc147834b0672030422a8a13019e10dc20286d9038e0d2c1e080bd0eae17dc18382db0d621ae2147c063051e0f960068c2c851f018c23e8c2d19220d6c21486d5041a356c0d883cb07ca0f7c14780410a0511f60168031180911de2cc8e571cee0f44252442b801a30da097c477025e10ac03187bf1a960d2c509840506720d5436c841115f60e4c6a783cb0ac2021c067819d08f7102c183447788aa10ae031847700c61efc6478c2b085604bc006803100c6097414f86db1a9e139c31d83b088ef1efc6a5445f913a29ea215c12f00c61efc6a58c8f185600c426c8adf1a9e1b6c006825c825f018c041c7bf1a8d018e230842b0106018c007845508be334c34e8e7714260d5409743d987b2197c34c442b8106018c1a58a1306720d5420884a11cee395c215445f863a12820d4c3a5071a06a2063c44b0e72031a215caa3018f0c6406343a181fa02d20f7c21706b9039e0c082fc810b139c073408380c61efc2158083010a07bc00783a108c2303a1d0c17308c2319a0f7c1ef1822003c0ab84a7182a12243b3869507960c7c22f84f883df003c018840707b610cc3868a7b18dd0216215808318a207bc60440838856136456f8083181230540428c0f02aa129a041c42b09b22b7c01880830742003c214808518d10e860428c4e810700c421584d915be0e840078082887739dc72b84648107136456f842907b6020c63943a198a61b6c00782f4810b10ec2b38a83010a0e82041c3c9010608bc34083191092291c22543db846e1bac0f383db0bc511b612e841f8daa107c34a446b846e1b1a232c8b50e822212042c34508d610ec042445d83c20c9222cc4e7076103ae12e829f0ece03aa224c1e10891115e0188435824a1282031c00f00c50c4e22d8ac70361018e03184350f7e1b6422b831302e632bc0f3845d16b60182189ccc11b6a00c41894457998605cc6f1406380c611561a58a1306721364096830880c7018c228c5610e41018e21a87bf0ed6114422a845703ce018c2148c5a88af114409d8c4a88ab379c2148db6886b003c21a84e308a2139c2038cc11bca10cc3df8db488a300b40188c0a886b1efc21a4449841a2a4221ac00f099e138c21a817302ae32bc2738cc5111e1e8c66144359b6a003c2738de508663302095c21702aa04aa219c0310851101626784e315d639940668405064d10ae016813a885308dc44b440980220d6c25043e99b660c4e0f3832483df003c0b9c031080d00ee069801907d60fd41d5803b0a320c4c6768cef03de102201dc31309a634bc2738cf51a6a00ec1e88d3102ae0c7c45189f502e50c4e6748d1d0a32345c0ab83e9047e383426989490626341a20dc1e10b1110562738d028813139c67943e989ce346a1d5c3f50032034c1d583e919fa145c67c823f1c26139c68183d11c9d101e11b869c87d30fd4069801907d20eac14a8ced19ce139c6798ce519d20f4408482170dca38d412b84070e2e393a1d5c3eb19fe0fac1d5440789a639443ae43e987d200621fac3f500310ff643c823e87eb134c267865287d7138c00c43e989a61e62071c0e305710f56019835907a90f9e11f8e13063e105a1edc14705f90f5e01982c687ab13741e4822f061a0c6419e89d2878b0f4424e41ff83fe0e521dbc9610b310ed63bf85988307060c38141ff9ca20a0a0fcc0330ca9073e0bf8220834708dc37540b98632112a051c1ff039d006606980b919ca0064051803318f5028e6828519058d006605c8ce50032034c0d185170db2340414386c9014607e21cbc20d036d068e05c8cff072e006205cc0d303460a5405c43b19c1a384c31f814d029608340ca81b10e1e15220d1c1a30757034c14a8cee817302e4674439990f61b2414342bb9c2608fa156c2570ae504ee0c0813a8347068c26c801901a60aec1cb839907ee0ab41d5851906d60e941d881e7076a0cf418643b58a32211435f867b0002115a1d8c25309b234643e08c8686630cc403982908757136468e851704a61f0464542ad89b234446838519047e094c7098725055a31f21cdc2370d590e660d180d300320e5c1c5808f19d207f463c42bb89b21dd400c41a389b200640698397057634bc28c81a2872f1364759438585a6188c2fe811e800b0014452413b800a04ea1c1c0050b390526002814886fb001439e4063800a018a1bcc00508ed0dde002884a851b00141464371800a1e7a1b4c0050d5d0d9e002863486cb0014330435d800a1022035c00500d5000e002800286b700141e24341800a105219ac0050d490cb60028784865700141b34305800a1a8a17ec00506b90a160028284814b00140524267800a099a14fc005053d0a4e00282928523)) (q (ReplayFast.packedGroup 6 0x1944143444b87960e72224cca3002e324a0ccc19504ae066221fc217087705ac45881b6886b003461d4433801a312220fc00d18711076306817c83d305040f48142881f080477043f1805e30121efc1c3191d0f66075889282a716940a9857a878b059438c4139805604e2043c561010d06162b28184808f133c02342e787720b9a125c2690c4d02162b0808481d309442f340c9868a0322025c4710095028e1a480e88127028c04941b5836a092a07dc56501f5005e094801683e3137c0f8422780660f6a0f2c56b0c9d078e01a84230661056e0068c308293085c0db822706f205240b581e503c60abc241815b0c990ede00b87bf1a960edc1148d6c876f005c1db8d548117022c2d543b78a2e08fc0ae84588763145c15a439188460ad60838751056907fe28b81fe85a30b443a882b287070f441db432584fe0eaa18ec43b0da90c4e26c88b88597202466942bb86462492152c6c71cae0a3e17487dd051e10441658e6311320e9430f428f943a214417441738a7618620b4c5610c7e1e7405941538c5609b2097c2bb116503ae21f893504fe1c7a00bc001002e0eac0248a4d032a00860bf86ca802f0004010801702a605cc0758035025e003c0aa8567046e002c14f86d30e360eec1cf83cb1c9e116465a894919b504be09780eb801e05541c58ccb063e03ac01684890d3a1c6c3b3866509fe393c55184f909ee009c66684810b9e17241ec84fc81d7332c18f800f02aa03ac0388cce825f00d40974153802e000465e8035001e195200bc00f00620084000800b0e36005c0a982a502d20a7c70681551292002c38d85670776194c1cf84cf07960ec47278df682a7005c018802102e6054c018865482a70a7c706800100e2054a0b9c2a50041005e018800b0e3600840008173054a005c0b4c689082e0f2c0b4417380420a941478172854b159c41c428f80620c940f084a2802f00c414f8e0d02aa053410680171b7a0c7443c8dc0845321fc0e1ce390cf20fea0a9cdd702a6374a0b9c1731b6900860078020833b29ec2ab84b10f8a103a098c0070efa047a059c63f0ac217e4439861280c71c942cc404d8f82094a010c28f0002008403187fd0099018e3fe80631bda055c0598df108b20a7a059c0631bda1ff40ab829f038638344a48dba80c71ff43df8dbb05160a7c7118e0d07f637c427283db1bde06742eb83b080430a3c00080630041013628b83c28043008401a8654804302cc66581570452333c2b086e91962008402683af091204ac3b3828709ce18fc1d885bd0d82171c098851d09e908a60ab87bf1962223c0728ccd063208ba059c0b308a2333a095c20d044608a43ca8189023d02ce3df812b1961018e14782f50e4e02cc152838300620a7c000806309ce0c4a18ecdbd02ae1162031c31d0bca0e44031869d1bed018e018829f02122f6403143918d3a36f2152c001051e0bd439382a507070d6444142a5816600c414f85e5151a0a94272831382aa0ec20cec3190896126c1aa83cb165e14040ce42a585ea1ce438d8031054a0c4c1ed8dfa86270c74375850d17ba018a152c4d908ca3702031c31d0f221bac369803107a20f1420e806281670c7436980310ad209ec00b81dd041a0784704819501650a3e14782a5197d070e11b81c2854b00041478dd1054e12820e1c6d303850a3e0008457197a00d421a41c382ae070a12ec46b0dbd070e0a684490705054e0ab8948825f15a413d845d03b9033e19f851705a102ce3d982fc80c7085c4a48e3511a616bc0a9808a809b00d401887a080031184000804d00c6014c676812f038635a46aa834b080a0ce436c80cf1ad60c7c39780b307be35b20e1c45500c7013400080631ad2031c6768c31005a32546aa8139801a01dc18f815d00f720d41494063809a000464a8001009a031c676812f1862136456f8d6d001a10ca026c4610002018c0268053027211542028d290db2055c695888f00f60974696413980a604e2026c0c70099046e0c0811b10d501360318001009a11846108c83002200ac1ed8429080e34ac69683f71a5104e63df8d0a809b018c00087bf08c2342a000c001009a014e3d6868700a62932026c13900020134674834b08aa101419c8cef0db233c4067831f02ba070c67983df06250976106847e82730134000813914260d541a58339086e13ec2508e7703ee18e209cc34b067210dc20286d9142614c422a8d171a32055c27d80cf03ee0c1c1ff865d033a346c447813883632b1c111811e8277171c2df40018002013409d80c7182d04ee063804d00021efc6738663001a0134000813b0e920b84005841f19e504ee063804d19d20006063813b04ba01341478749184e15843908c2302ae0a9400084890d2a0f2c2ab84e7036230941d8820d0dca1d1a152c00f080d04ee06382a5002209740268749027600ac64485610e4232142448695079606041f888c8854b031c008825d009a1efc63e802b0016101c68684d915be1b6c687425d809a09740638c1d18fe0044015842907b6101c68d8d1907ee345a12ec0c704b90a3e3df8c1a84bb013409cc7bf1a0d031e0248a4d054a19b2062c31f117902e610b8340809b0e2c147804d0696284c19c835508222bec1c983cb00c602ce1a58339080a284c22a831306aa35cc004819508ea05f409c8542809b02e42b08721009a) (ReplayFast.packedGroup 6 0x5ec0ca80510072007c01e439f826e001a182c35900660c146b683858b6635ea1bcc249011d0c160e0830509b20132182c1c107ce35a403e8d74817313fc05c830500e234e40008d530ace35646ad80151a8e085c1dd839f10720f2c6ab851706f10c161818071017235746a98d591a72356c0028e3908be351c10b83051c1233a40ca83bb02f22b440bf84eb0dba30b205cc3030171087628a8c38842303bc10e83450422010205cc3850a1e34ec05c856309ce1c846b0852703820f8c0ce4527850e08fc71c8e130c5e02c205ccd3b1aca02e427f85671682358469d8d630a4b0c7c39740b99aca070405c4385870a143e28b850e870b3524233804e81f703ec1c240e38a32038a181c6070605148e2b584648a43124c221451d8a2e038a0e0c5170381144e28a885a8a1f0134286c4d101c5140e00581a68a030cfc38444a38946094a0d3c71b034d13f628a8dce89ef145c09744f58d020102071c3590066038c1da44f3874a13aa278c03306b20cc62108519066113be0c080a4818f031c3d6834d0d5611041d7804904fe12e43eb40e78056039a276c02b07b5084e1ac821289d7187c4678a1c893b00bc07342d780620bf20d4c03105221aa421282d703521272274c6370bc503e61a58a130de603e226bc0c9013a1326206832680f700ac03d4401801e00ac0c0846a80f701dc03d43b9867a0882173c02b0e7d036626a855d07720e7c1dc84cf05ce100406c446b88d61c0a262c00f024911f600586da88eb0f4433b4391806a0e42236c03505690cae21082b485ef0c7c17b42d786560b5a214c4291ab5119641c820a88bf15ac40588390492082a225c3030415111e1a785f287e300cc1f844018802011a21cc4dd07721a6c13280a3019210c41ee812085eb0bd436d438f8a7e0e3a1fec47d0cc6305a1f0c33d09b203ba1d4c4cb00d50e9e2af864e871f17443674367801a30ba125c02b0495051e1b88147014904ee09d857a86cb00ac265432183861e4a177c02d0015014e02980c681f30d2c50983391216123c07c844684d732340158c2884b70cdc19d84390081017650e861f049a0172125c00d00ee28d414f4247805e12c210cc79b043a0c8c0518121042321f41f0883e82030d2c3f9404f809e04046a98d390002239a0e0c5151acd04060808d4903821efc6b341c18a2a013a0d7c15d0485040602781011a6e1efc28a8d448203013c0008101027b14546a841018202145409e41a78e72119209ec13d0696284c27d833901de0d8445781f7096a06bc183413d800235d461c81391939044604a8b7b03422e7c300826b015a1ee2080c459011a1b84139826902222e6440583bb0132133c55585e1048e040414b83368223284c1dd85e0809f013c6a98d471a7200046ae81111aaa04f44228253050618ac72b87ab034e139c2b285571ab218741ca85ff0bf60f2c12b86331daa16ec0f085c70af5069e0008d5d084a053c674413d9a72351c0888d5b1aaa351c6ab813d0f12356209ec0011aba0a1c71c82531cae21143148b6f16d613146748aed084a2c441d383a9079e0a1c71c815d0f4e290c1b3896b043208442d38321034e0d9412d82ee822315ac69c80011aba355c09e85571ab20a1c71c87a7041a0444745825708220dc209ec7891ab615ac69c80011aba35641dd8e8b155610441e583710a1e0de2027c04f1a9204f46b2855705061eac6b184e708be092c6b3413d9a760ff46b0404f809e04f46a68d37050e38e41298e77108a18a40e08d4f055b139c058c31f016107066a683fd1a6d04f609e804f055a07046a142ad85061eac2ab8d4109ce0ab20e0c2531cae39dc0e042ad88be092c6a2413d809e04f41c782ad19350e3e1fe8c96855b139c2ab82830f56000464e84e9049718740c2413d827a094c73b8e57038235cc48a814f01f633bc1c28031099630ca09ec253050e39dc3328e571c72070409e856509ce24540a780fb05b2092c1c2819f08ea150c2a2864506aa0d7c0fb8aa306320c1c1a4874d008107061c583d1099a257c18c8355066e0cec1a48411071e0e9418584cf118e22ba09ec31f01262a8c09e8c36830b0414156818481270c7c0ae800d03822a8a027c04f1a96094c73b809306070eec26080a30bc210c450983370df2199c0204093887a27641aa83bb08960c5a027c04f1ad234fc0008d7505061eac04686e104ae10442ff861b01261322027c04f1a7a11b4129404f8002013c64a8c9d011a1b8412b84110f120dc464c404f809e0c7c0ae830306ce094c136828709d635b2181cd6b0e6e157c26a8405027230c2027c08d0dc2095c208804f04a639dc18f83fd0606245400083711af5013e02783fd09ad13ae73b86291c72139c058c0b1154513a664c855719350c0e18a8aa307960d545558303066d135e3c48d7689930dc46b844c5948a0252259c02d0963003406d446d863e39dc236831482df0d2c0b78a12894f131c00d84d4894b393c73b806a86a30c7c24d40f586a203d2251c03502490bf613386eb154a0bf211cc2930d0a08e224fc33f0cf5125e019802f181d0d7600188b106b90ede1db80171ad1125633c8778891b0574619448b82ba00f2242c22118310d0628a8340890700341ad448184c2068a238c51518c911b61e58a0c88bb0e646cc4459887a1b8222bc23700d5068e0d18e3488a3)))) (q (q (q (ReplayFast.packedGroup 6 0x145430e806b108a0a1c73b86291c72022c208833b06721bc45c3835506c21a0c551831703ee010418c838d017a0072045c01f191a01ac73b814706e20cf412b80ef0ea613640588c968077007c6484039803e327428c8421065232641c58c91007200d41f88c790c3a01ac01d8e570602326a01cc01f193a324464c84210a32007c64682b906ae0a0c3d582871c7221143b48b130c3a12641b888f7180a095c157817d02f62b040ca800702fe052c245822d026e14ac0ac8c8f04b23a3200fc0b9003e355400f80391a7101a619f82208073007c01c808b0002354c01980011aa6156c26e86d900d20ec2045cd5d0f12351c2ab80c71ab5020e1d7827f016500e600f80390002354c04187bf1a8e022c674808f0452356a047c0011aa6108c0ce83cb03fd022e13f8a4d009205a46ad81c30e720a3c1f24083803e00e4041801f007200046a982a70f221b4c0198d5916d617940478ce90566205c1e5819d1ab6068c10b81ef079e25247048575032e022a047c27f149a05a421440878ef60c1a027c0fb122900ee042814f09d60e941e38a5104ae0ba429087dc8073007c0478d470076357428c84211ab200cc19480b9010e02ac1b887ab050e095c0278e39158206540038e0903e600e2047c03b003e00cc0e38d5d1ab2021c3718ce906d60214279408788421264616403b803e00ec6a9404f812a05f404785b8807700ec00f804f08aa30b40158455185a003422b8d5c80c70cf40e7403b803e354c00f8d5d0a2a007c6ac8253003e1b8c6748101090630b200fc0b9003e00ec69e80630ab600046af8b41076d018e69e808701be021c6a58d6f0a32157c3278ced00c6084a06fcd4b11da013a063c2170681021e26e80871abe215c3e086d30dd601fc1fd8d6c810f137403f8d6d042e1b5473b822f06322a8c1aa8a131862056c1ad403b8076007c04380c706b2156c36c85571a8601a457d40c7803e021c01d8d3b0aae10b46a18c2904d6003423e40878076351404383ad1a89021e01d801f0aae350c69d851508ed00ee00f803b0a2e0f52034c3290822108c1d5827f02e6012201dc01f00d2000401d80010aae359410b80010ab62d046b081090dca1cc471a8257064211d2042c26f158101a600f855700d2013c5a0855f1a92353c09e847680d3007c2ab84dd00d235940e181a680d3007c26e832f0e9230dc015822f063210ac24d82e100461b52012c41108460c942fc401f803e02e40128d3d0002357c1db84d9007b145c0264025804a007c01e8d3b00d213dc6a1406980d234ea01ec0c719ca00f46a183d105ea00342548c28807b1584273863f1682213401e8411085e16dc1aa835f06660e4c09083cb0cb2021c23d403d8dfe0ce2012c01f0002009401d8517010a00cc1ac8253025e0ae43e08d4f0846134401e4085803e0004012803b00d306741e586891cee145c129403d8c9e0eaa01dc04f06263522012c01f004a00ec28b800104a60ed4026812f1cee0f2c26c8417033a0c7c6b9403b8002358c01d8d65038606bc0d384d91ac100ee00083af05a604c42b0819d16820f2c6b0831f025602ec39a80850f99009600f8001004a00ac0198c2e804b0094433801f0a2e000461781391ac2136456f85031ac9009600f800106ce145c0008367076a04bc1e5819d0855007e01d80b901f2007c6a28c2904d60ea200fc01f0076049406f831b007a009426c806907f900960b68305046e002c36a8695043a008e1e5820d052619f41488e9d00ee008c1878025004d05b626c82530786132c20f80ef0dc601f40328c1680d303bc03e8065895a0d8412d403d80ca00ac61c8c33091a145401e806910b501960b6824b187230cc24685150c3a0c7c01e885b13d201941c388c2849704e400688dd10cd070607787f70615051627386451099037e06f8c3506ca094a012c025028a02dc1d0806c80470834015800d052619f403b824b06d2051407e88b70045049601d80b91ade0494509845506aa144c6b44125817230c40158d6f1a7a14540ad83c28077007c12f80b9024a139c22f82ab1a76359c0e08253050e08fc3718e771c7218bc01d80b11ac213641b682d301e21c640bf80a5067a0aec184436d985e0d9c1ad42ab855613640e0804c8557097c1ac80330b6635d40e0885a84bf02e400f81250b3e2de45ba8d5f10ae0d6401982ab076a094c15c845308f239dc20b836d07da097a092c1c70ada2d0409281c104a608fc73b83791a7635940848d6086f30d6401988b3070904960e3856d1682357c42b83e71ad1007e00f80b9024a0de4194804f09b20fbc22a8d51185600ac1d4437983820de40278d490aca1c821bcc03306b2094c2d982b91aa20de43e0445f9af20eb46b141259a9635bc2b2806b1682193c392804f042633b203ec345069201460fb86810241007e05c801f1a6e351469e8d4300fa34ec02784550a2a1c040888ce4803f02e400f8329009e11540288d6d1af630dc015806b08560492028c0b9003e0ca40278b410ada115426c80ef067a01441e8811108ee235445d83058a2a107a06fc5151af101462718d6b1ade14540528147047e05fc2088179067606541aa85370f7500e610681d6803f02e400f8d4b1a92354403e8d4e803f02e41828d5f009e359c6b284d9038201ac38084cd1cae00ec18c82a904f20254184831b01be) (ReplayFast.packedGroup 6 0x160008b41000a0f2411783f70abe0c6406380df1be637c46dd821702aa003c1b9814d0da619940148cc9016e023c03b809907d603c462f40df818e00145a0855f07ee00040928ddf058236ca063c005000204dc1fb8b410abe0f24117831901be04f46e180c71bfd037e6eb8db102aa003c4a486d30da219947118029118a234a002c00101be0014099c13d1be5001600280df024b000417d84d9007a3362002c0df0002377465f803307d2003c0aa8de10a3200141be86c9032a04cc04a81e1034a049206fc001026e037c0a4c13b027b145417c413b9b8637f4030c1e702aa003c0308133032a1b143af817c826f0a5400040df85f2136448a829501be04ec23884190056145409b4021812a09e40ca802102f504de26c81368277136448a841902120fac0188515026f37fc00785028213025413c8085073d037e28a8dd881bb00bc13340c782aa0392040c1fb01b901ae27080c68047008c00080df010201ac176834b0212020403580df05e205fc176833d026e02946618cd5196e017c0ac8cde826f020403580df19b232ec663874902b2338a084c4e1097e07ec063c0c71dc9037e040810900d5037615e81dc8103037400f406b8102332466c84e100d632fc3db84970996303a040c0b10102037a07dc37f064e12d413e40df883204dc06f8ccb196232f411f805f1c26383431782ad199d037e270813b065600bc09e842109c202ac1b882870876192c3d580df092a03ec0ca848b19b504ee2108cb5196e02cc1b8848b0332302209bc41909c2337411f8e131c1a18bc66380ed055a338a06fc257039205240bb408181be02c406c81370102138409d80b3027b1edc609413b88421454270806b015611b472b864b0f5631f4154843b01f6322209bccc3195e1b8c63f40d9803a138406c40fb841a01ac72b861d0a2a0dc41ca85fb03920f2c319813a81bf138406f841919a20e4464540df803a0366389812a81631384049c71303f6050c0c384bf1dca39c40748225023d02066668cb10dc6034a011c001004602c40ad801f01020ca417682f1067a0d2c0bf80930a2a03ec0b580d9026e149406f413798ee04e46f540fb9b7213f46e48dcd035e3712049c4e101f6029411f828704a6384c3168e0d026e065c24a8de7012631ca09bcdb71b8e21e46e540fb89c203ec11f828702d6384c3168e0d092a31dc0498dea8103056c09b851509c208fc14382531c2618b47068081027a1edc0b9816d092a024c631413d9b62370443c8dbc826f04f409b415b89c212fc0fd8ee51ce2031e07481e8803f07ac3ad801f037605c2058c0230002056c06380b0832f31b41b28de28163139c0ac8515047e18bc7068e1304a613843db816d016205ce2418c5682db374c1b28c6082b7031c0ad416b844231c20adc4e10f6e05646ec8df9027231920acc4e709c21c4c17682f1028a0d140e08041115a1b0c206809d0402001c3d88542818f031c09ec0330a2e138402680db001a0ac2011c00101ba008c107856d168104de6ff8df31bb2017c6e1412582d60dc410682c4804700040118515026e04f409284e10e2600743db81090256317c069800d0669049600084e10e26139400e87b7000e042409580d3084a09840928187023e191c2a4854306f60d8c35b8103061a14141d288eb0281052e015800d10cd04f628a813c829305fc0ea413d89c207443db8109189a22a46d8800d078504de06380228257001c1e9817d030e09d408f412589c20f4a07ac5c31d0e1cca063c5150103138402680330a2a1384063823f1c1a036c0068c59031a02040ca88c0818f00cc28a84e10655008e0e880c701ea04940958023021237ca011c4e10f6e04242708c65005608f4006835d1c260a2c72880230e5904ae0848dc2824b031c07a84e10f6e094c1b28c65021300742708713000e0bb4178807d068a061c3d8836101fd03ee2708dc305da0bc43db8263067a05fc62a8631048103d66ec82ed05e20cf41a5817f01bf088462e40c78a2e00cc270804d050e378400582b50336003462e818d018d03761e4822f0eb6072c104804b8a0e012c2cb40d99bd2381402f8e02818f0f1409f40b9801e11aa059c02f093d023e0188480810f003c0ad407b801a01ea01cc4b701e9007e10481da803b059c2074001803e007464a84ff003e323401c80010892145c00e8c9501d631e401a8c990ace17945898b410ca60eec7458c970822023c64782330572052419e8355010e326a047c01f003a325401c85671682325c64680010892145c64c827b03be20cc0598c9a8073007c00e8c950072022e2ae84dd1682155c06c4039803e00e4649801f003a0c0c64a403b8dc203740464039803e327400f8c990c3a01ac73b80390a32007c00e8c95191e323464882630c7a08fc3178e0d0076325c0458653099e02c2045c01f1922323426980b08077007c00e8c950776323464888390f36138c776856306320cf464d8aa30a52085c1aa854b1c1206542a24039803e007464a80ab0f5615ac3278c79084e170c12b808c803b007c6468c91003a0004224851701560a1c728803919360f443468c790dae0f7a01cc01f191a00740008449015639440128a070339007600f8c9d003a00ec00f8c8d045e155c18c8c9b07a2221438b871b1ca22c4463c83a707bd007600f803b0072324c64c8c9d0636)) (q (ReplayFast.packedGroup 6 0x4b409c805b099e145c07dc04d1955016e18f832900b6221438b8e51116a0e9407d830a827307b46d3412d899e1edc002c0051879037e06f8003025a04ce0078d3c825b037c00184cf0f6e003462040df800604b469e81331b1a133c3db84d31882329406f802b04a6195428a8d95089a368a099c00319fa133c0968d3d0f6e31040998d95026f0bc4176817f07723292099c003099e04b469e87b7188200b432a412d800604b46ca81f9194904b600184051882138c6cf8d8d194a06040af85ee8257145438041278a2a368a092c3d10a2e0bda02ac1790a8e06fc02a412182fa1f5c19d411b82fa0e3c19d41178bd20ce2089cca309da30fa085c45d1b2d03fe007828481f3079c079c4ff1b3103a60f380e5801e114206fcc41194a00ac17040d99b560bd46c840d59b2636bc17a8cac819f033c63d802b1831033e01683bc816f078405b4047877e011a064c345077e13d2061c5190185005e3db84db002d031e26d8210818b0cf417640b7874a019a04cc7ad0d56110413f838f0091023e26887b6810f145407640678c3a1454033826c80f302d405e80d701aa048202ac33701fe0e042a3401d803a0152035ce71031a13440934027840203a40a0401d80de05e200bc2e505c608140c88888800b00bc28b84b08007001400b80030013202427080008007000c00280170001000e0048005000619a40354009800a009c001c01d00f200140018113001236cc00281131b6a13843db8c4b001a145c168848b0a6a341a03cc0050006044c0048db0803b138438980050f6e000c0898009003a36cc6d88c4b001a033c0958d068053153c4f28a2c800700140018669005201ae010806a80070024014808709c21edc0478079042e145c65e8c571ba60574006800280f3145c6eb4029800a138400e87130052047c013827709c619040d0854300f2154c1b184ab091e2b12047c4e1087e375c6628c5b006612c2043c099000900260028017000213843db80088087042c3ee4009800a005c000805f0086044c2708009004229ec0438cb3196207b465c4087800a005c00084e10086017c53d80210012044c01e87131b8236fc6dd8777003a06bc6de405f8ab6023c06f40098086001400b800109c2036453d8021001203240438517018900260028017000213840218a7b0092065406c80b706b2017c004850118cd017e1ac800900be31bc28b814a818b039406240b7818e02dc6f885251bdd02de02f80b681b3010c002801701b20002072c05f182a091c66740df879207c2021c005002e000427087b70086001400b800100d70bc40c384e10e2604c4100806a818b031466b40c9802e000427082cb00be336a063cded00be37da062c52519a902de6fb813918c502662708a7a810f332402f8cce80f7054403d4043800a005c000801d09c21c4c0138099010e0c8c02186b3078e07dc00b800109c200a408f864304ee12e45628863025a134c03c4043800a026419184e10085021e002801700021384389801d013200a408f827715c2009c11a810307820f1c20986b706a6130c22280868133156c047c22f06de1d6a043c61707023c5a03cc0070a91010e389801d0052047c13b8b8309860b3430a402789c21c4c00e82ed06920bc401381870f6210dc14c8ac4800b01e405f800480472dfc270814305e638aa002c005077601e411a8b7f06fe021c021802306a5021e1dd80a30c0e1be410c80868113028c0b7404381e6010c1bf8043170620fa043c3bb099203cc185830709a20a5c7454079800a01e4405824909b2112a03cc001052a001427f83030291008e23980a9013100160028129004500a60c38165027d0086176834509c21c4c032812b008207dc0fa4005800a00840e58861069213741e480c9045e01e400280290043001407c808900420004043808f05f20fe4015851518d5023e20384571c01022600080050042115426c80ef067a023c044802706c20194271833b092215240ca82e708dd023e65f811b18b1022666c8cd509de303a010c0050042072c4308349045e13741e480c9005201e619384ad081608c402385970baa080c030c007007e05e2014c0270396218426e83c91cca1e24117836100ca138c19d82eb092215242a0819f000e06b41034021800a008407c8001027a00a42048cbb00c23382014cc5500c231d2013c4d900fa03ba010c001027a00040028089011e055400780210586128438d87390ece199403c80c7063e393c0628aa3004e13e401483cd06ea0d5405b81171426113c37c40c799ba34c401884c480f30e941e08e6308220cec19c836100f1023e09e8cc7001e008425082df1a39022626c84e308aa03bc088834900fa0d8419d84110922152404783a50df202ec0538089000d023e73182c30e7100160008005026e023c26e878900fe031c6f68df31b7637c410b85150535031e0478137000a00040638157027a08bc18c84dd00fe1e246e18dff01ca3762063c7891b7a137403f8df7042e0c746e9408f826e023c0998000811f000404780c7001e122428a8286818f000400281371bea031c0308dbc818f023c09b80051ba600040638df707a2003c01080d30502332a063c04f029e31840698011005a14541e1408f800204dc6fe813b026e376400080051bf2055c04781af1bfd023e027814f18ca034c008802d04b9) (ReplayFast.packedGroup 6 0x32946518063193e00ec27284d900ca00040f3800f093a0b446038c7b088e00e453d8051195a0434210861d0fba095c274406580ca3acc65640658012329465180b3017e301a031c0070076002465284d903a20004082800f05a209e463d403b9956008e6508007001232941e882f7194e001c26c800901da329200dc00704a5004e0018ca88013008c2b5801b0002002465684e109fe164400980b71951008e64f802306aa001c0318ca10036000442d80c7194d008e03189d9000e002465682870cf231ec0e981e10036008c000401b800e018c0048cad04c63a1c00d8c7b00ca32a4146803b193d019621c80628037018c253800700c6006c21e84c700e232ac0048cad04da18ac3b4856b0aba285464f8ca900ca0cf40f3861d014a14a4033837711a206042a583a50b8e329c603839d0a120ffc1a14063800e01dc27f8ca9017e0004031856b01d2327a031c06318f613fc03b80bf000232a403d81e103ce121a03dc009195a01c465584ff1952328c055864b0c3a019c46883a5194e13642c84077800e301c0068ca30f7a036a031c063193e119c0318c9f01820024105406399460024656806309fe32a2031c26111550026031800f0011018e00380db000611841ec405b800e036a023cc3b0056327a022c24d04a2050201fc4bd095e01041764007808e000c0228099000e1efc6be8ca119f2118401f8031004e30f436c800d1b220f6c031400780b6009c02380450db200fc003806380020bc427082ed030e062c1a4813100aa059c0a0824f03b208ec42482cf06750156178818b09c2135408d86d905da130c1a2885900aa12ec04087d6800f000c0678045008e001c00783db00fa03ec2b087210172369201fc047008a19a406c834b1426048401f400780c6011c00180450f7e001c00784350cd20002003c003008e01143df8461004e1b646c0847d0016361c34a85611d6618fc043872107961384769879704e204542ed800680c7011c3df80470006011464f8031013233da02dc04508c2011e001805b008a04ec031813900ca18940428077012a0004007804700f600ac17e81e109ba0f240e5822f0192135a023c0f1008d01ee001807a812b000c02d8045004204ea042c003008a016c09d808500420002042c003008a018c09c862500b604ec00783db0056040403dc5151891018e001805b027602540d0860100c61ee4042812a80ef000c28a8dac80c7000c02d813b097e044202dc5150006011465680310606049c02d8001001e03542ab8dad07b604e402780d101ce312202dc003008a32b433482ed05e2018c62440478fe6086c1a1404580b6145c0018045017e30fa022c0030a2e049402d8047001a00ac02280d3149a03ac0bf8027046e08843c1833d0a3e01ec35986d903c20e942bf8d98808b011c006802b0006145c09287bf1afe0a7c52a82930d0a01dc05d81e1008a0e6a05dc04700b601ec110817f0e5101ee19e81031dca0c6403d40478006011a02dc517027e000c6ca802700b604940a48d7f027a0eac08983af0eee04d407882030176025a09aca4d02fe09fc024800f1b32079c15281348227003c089814a827b04fc00181491afe009c092813d02971b646cc41498f7e0492073c1e101cd04fe0018125027e145c3df8d7e827f145c09280eb07ea000c079813d8006016c00781e705ae011a092c0030a2e049200cc3f5004e006209dc5151a0904e628a8d8880c3062c3d88060825b0f7410f80b48257087c00341258a2a367202ac8cd00a9048619c853f0839046e30586090c06048207dc1811889037e0c08c3a81b305e41a58a130fce016203ecd011b420364654403f88c2009c01f86d909a213643cb8175112100fe077834501be0cec08d836102ea01f401f40df868a10dc199807d10b1034e28b80d2819b07841cd408782d205ea02dc5171a75011e28b8ca2804f000c0138047080a016c61e84e31b1e1004650405b808e101401384e709c6016c023802701be101426980cd010e003c23e4087819e11dc28a8086819b0f4420284e3194e301c0c08182810f00ac2268c4880b7369c6558401188d011e27184e701be009c02d80471b4e365c27b8ca6808f139c06f802700b6134c2678087008e366a043c4e701be009c02d84cf0a2e049407d405b9b16328428b83d6804f009c000404787a20afc7278d990e2e1d840dc402780b6011c01380df025a139c6cd8d9d099e021a023c12b00ca033402381f70469011e271802701be139c334812d0632011c208833b06aa04ec1e883110272384c11f86690a2a10cc656802b0f5104ee6d385131b5d011e013812b00ca0334176834900822b34023833d09ce04ec6d581471b5d04ee01380df025a138c33483d102720e0c176833d0a2a0bc40e78cac8273310c2528c48825719a4013812d01be139c271812b082a33fc68283d1094904ae0958daf1b5210cc62483d1005a0d42095c12b0a2a12cc62340cb9a020294682408182ea032c0da8728804f1794096805b01be139c27184d3099e009c6cd8d97172a0f4472787110e2e18ac7118e510f1e22d41ca83a506160c341bf84c9010235fc00f809d1b32078412188d10e8616a40e6816302c20a2410a82a0804f134c267866905e211340c3818b004e04c2096c05b1b1619a461e82f105da05fc1dc8ca080b7037c27384e3099e))) (q (q (ReplayFast.packedGroup 6 0x7e010801f00560bc40bf84e10f6e01c461e4021818a00aa00fc02b038e0e2c00f802300560bc40bf800b00420264013c0a500590086005838b038e00ac01c801f05e205fc27087b705da1214179822100be311c56f802d04c2109407a401f803e0bc4270803f0246009c030805509aa0b6c022856d0446051405a8021021d00ae0008039006200ac02d4037806e284c26c803106aa01346c14031801e00c402180410aae017c6234043869603bc26e804180fa002a018c043071600e467c8031004e010402e800a808333e436c802d001e020201ac01d188100b6016804f1b2600d401c402f814613041dd860708621be43338041048900b6016802f0112368a017c38b00a20d2c0e5802e80a319a46a24017803a005a01dc4ff007500be0058d93005e368c0af824300a2018c6d786bf1b12106c06840358a1e00cc1ac832903fa046400e87e9189100be6d480351892364c03a802f009d00d60328d0500ea013c01a84d90f6e014c6a2407580ca01d46d1807b01123414624843305dd01d603284d9071600b4039ce650696146c08b402d80ca34146248433005901966c9801d010a3122017c02f067e0adc1ac8038802f005c0c6806507e501b603280499a72012402940578016015c69c806d00663282036cd7d00bb003c1ed4057811e236a024c035003a33e2021c01d187900a601e80388013159c27f851d0011007602e80f1020200741e380290fba038413f8443095e020c00e83c90212017401487dd04fe03c4070841104ae0e9400181010002013c01c800b0066010c19e811d0e3a1c8c039862b0f5601240f387330afe18746d140498b863622021c0f100520384080801d078e01743ee827f088612bc4924029803a000c08080f101fa0434027803903ee00cc1a7805700ea010c0248195005201b2021c109003a0f2402e80a1105e04340fb86fb031a3abc12780ad015e0d3c07880570312201c48f830909a20e24080804300ee06ac0ba854281073a14450809a803b187c050861f143a09343ee826f04ea047c04181890039010e13a804280bb0eec08480bf00ba187c054826480533a74014408381e2015c0de86cc80ef0ba43ee84930886118c050861e804b18f40124069814e075a02dc01100b5001e00384a280c7001c1cc4053800e0b1a026c00710b5012e00381068053001c1314025800e14ba005c0071b22002c01c8053009a013a005c0070072014c027800b1b4214346c8401589a2038a005c053009e00e40198015004a0a4400580730e7200a4680804b1b5a030c4f286928053001c39c80530052013a025c03900a6013c13f8a4d0fb205fc0348c44804b005400680bf188900560038053009e00e400a8dab025e364200ac025010e31140318dad1a8200546c28039010603fc6804025810e31140318dad00960b6c029804f0e361ce403b8025140e116a043cd410022014c0278039006608e203bc03900a6013c6d588b31b21018e6a08d9100a6013c01c800f09e100566c880151a021b5c6d68053009e018c6d082ff029e36aa031c01503ca340200acd910162350400780151b42018c01c401580a60054060852280c7001c029804f06b2078c2788d010dae36b2029c0631a820bb41a58053067a01c462240638252018c6c8406b811a09a413986e108b215ac27d82d310fa047c57f81c5025901960fd806a80c735040038063188a284c22a835510b63692031c03908020cb41f08da480bf001c23b405382fe03ec1788d40809f01dc003804f1afe014c02f8d3b00ca03a46cc405380a6018c6cc4053800e013c6bf8d9700a613840434053800e365c0278d7f00a6021e1cc8d3a80a7001c1298d8b0f6e30fc02984ca80bf362c4658085187d008e26d805f0045021601c83650035018e03180651b2902061308031019a06a203ec1e7000e114203dc007050d013e027807780c63652027c04f1b360e2c03b404f800e074414386c9122a13646cb8d3b009e057c36f8c3e80ef001c6ca8d8b07a20bdc12a8d9680e3088401c4067807200ac02d40659b16001c1178557063213346cd401389be004a031c06500c60924405806480c701942b5806308c9019600380631afe01946cd856300ce34ec5a0808b0215019e03284031b3501966bf80671a7613840324067800e35fc07c80e480cb03cc6c580631b3a0eec00385991cee1874185830d06320cf4052817f0286078418a8153036d018e031880909c2003c69d40639012001c2708d3b0f7e35fc07c8450805b00b402d4053987e00ac01c404b875e0b4c098403b804e1b6201cc0530011004e02f8023003d002600480390025008e3ad820907920c34025822e8013001c65080530026008c655803b195a08fc70980630012019c0f080d1193e079c000814302fe03140524009807632b40048ca5074a0c2c1868319067a0c541c6814680c7001c0048ca5007632b414188450d7e014c00980231956133c27084d90002329c30e8589000e1eac00981e7030a327a029c0230aae32aa01dc03b00a619a46034053806e003404c80cf00b500ee00380010076301c0088053019e036a01dc0070f7e327c000842d0076004c0f3839708fd0146003826c807300e4003856f1942328c0048ca5194e0bdc13183cb07a23a1c6558027033a32b4059861d180e061464f8399017e000201cc0070012) (ReplayFast.packedGroup 4 0x14008804f017e0122004c011009e002427f800d187a01b402b400d801a019a004c011009e00e4004802d002a00f2008c011005e0074008801f0312063c01083371216005c2b183e31512024401181b10169008e19c843115ee271200bc01100420ce42188461002e007403580d709f6142c1d983dd017a157404e85f704560b6c08780788043004400f834d068e0cf40bf846100421574013800a8043142c43e85110745007e00e846102f2007c07b805907e60d1c370856b0a1621f200fc06f05b9004600f80111882284c1a583550672123c42e8d8d09b201346cf4011803e008469e801100cd008609b801f803e1efc016802100020e2c3c4800b0046009412b827904e609a40158c1903020dc416a80ca80571efc1c58a1306960b4c27d83610672045c08f81f708d207cc04f40258f7e0b640bd817d09a206cc0128193003a01ca012c29d054601a404b40238f7e00b421287890016008c12b83710059008e3df802d084a0304010838b05b205ec0be84d1036601cc0c9804b053a0a8c722401f803e35f4011802b0016007c0108001006203bc53d833d069600b461d80df008e18740088025052100c60108001003e00dc61d804700b500ae26e801f00fe35f4011c05f1b0d0086270809305e205fc176833d09c21edc00f80711875)) (q (ReplayFast.packedGroup 2 0x2c69e800f000e0036004800b1a7a0044027801b00f60b2467e80dd0069002e01c84e1000a004401e804e800f001c0028011009e00042708028800f003c0948011009e002c0038018801700e400686d704fe293400580050022013c27b8169044e361a006c0050022013c016842103fa00e2002c011009e) (ReplayFast.packedGroup 1 0xc0058009000e0014008804f00720d640198001001e0cc401d802c8013001c009800d001204ca003c0070012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29144 : (runProg 6 (evenMask 217) (s29144,get4 s29144 0) p29144).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1.H3 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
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
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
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
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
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
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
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
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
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
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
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
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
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
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 44] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 44] [16] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 44] [16] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4293 := (m.poolC true [19, 44] [16] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 44] [16] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 44] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4477 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4481 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 44] [16] 0 0 (by decide))
  have Z4529 := (m.poolC true [28, 42] [16] 0 0 (by decide))
  have Z4533 := (m.poolC true [28, 44] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4629 := (m.poolC true [38, 44] [16] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4673 := (m.poolC true [42, 44] [16] 0 0 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4697 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4701 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [44, 61] [32] 0 0 (by decide))
  have Z4705 := (m.poolC true [44, 62] [16] 0 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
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
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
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
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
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
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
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
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 40] [63] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 24] [63] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6605 := (m.poolC false [36, 51] [15] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6617 := (m.poolC false [36, 57] [15] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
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
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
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
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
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
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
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
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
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
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h3 h4 h9 h50 h51 h54 h57 h69 h74 h75 h85 h98 h117 h118 h119
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u98 (R u74 (R u65 Z70 65) 74) 98)
  have u68 := (R u4 Z141 4)
  have u73 := (R u75 (R u74 (R u65 Z434 65) 74) 75)
  have u10 := (R u74 Z459 74)
  have u11 := (R u75 Z512 75)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u119 Z2787 119)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have u67 := (R (R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81) u97 97)
  have u71 := (R u75 (R u67 (R u65 Z125 65) 67) 75)
  have u83 := (R u75 (R u67 (R u65 Z128 65) 67) 75)
  have u99 := (R u75 (R u67 (R u65 Z129 65) 67) 75)
  have good : Claims4 f s29144 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4169,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u74 Z1347 74),Z5415,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u112 Z2274 112),Z6708,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R Z3131 u57 57),Z7822,(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨(R u4 Z372 4),Z4703,(R u4 Z372 4),(R u4 Z372 4)⟩,⟨Z1515,Z5745,Z1515,Z1515⟩,⟨(R u48 Z2406 48),(R Z7074 u71 71),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3357⟩,⟨⟨Z739,Z5040,Z739,Z739⟩,⟨(R u98 Z1750 98),Z6074,(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨Z2671,(R Z7420 u83 83),Z2671,Z2671⟩,Z3613⟩,⟨⟨(R u54 Z1114 54),Z5240,(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨(R u112 Z2070 112),Z6394,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2978,(R Z7581 u83 83),Z2978,Z2978⟩,Z3847⟩⟩,⟨⟨⟨(R u4 Z161 4),Z4331,(R u4 Z161 4),(R u4 Z161 4)⟩,⟨Z1390,Z5574,Z1390,Z1390⟩,⟨Z2312,Z6939,Z2312,Z2312⟩,(R u54 Z3166 54)⟩,⟨⟨(R u75 (R u67 Z543 67) 75),Z4759,(R u75 (R u67 Z543 67) 75),(R u75 (R u67 Z543 67) 75)⟩,⟨(R u96 Z1558 96),Z5778,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2457 48),(R (R (R Z7098 u71 71) u83 83) u99 99),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3434⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5077,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u4 Z1837 4),(R (R Z6134 u71 71) u99 99),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u54 Z2748 54),Z7462,(R u54 Z2748 54),(R u54 Z2748 54)⟩,Z3665⟩,⟨⟨(R u119 (R u85 Z1189 85) 119),Z5267,(R u119 (R u85 Z1189 85) 119),(R u119 (R u85 Z1189 85) 119)⟩,⟨(R (R Z2134 u73 73) u97 97),(R Z6440 u83 83),(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨Z3005,(R Z7615 u83 83),Z3005,Z3005⟩,Z3864⟩⟩,⟨⟨⟨Z263,Z4455,Z263,Z263⟩,⟨(R u32 Z1432 32),Z5668,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2341,(R Z6964 u83 83),Z2341,Z2341⟩,(R u119 Z3252 119)⟩,⟨⟨Z618,Z4796,Z618,Z618⟩,⟨(R u96 Z1601 96),Z5832,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2483 112),(R (R Z7139 u71 71) u99 99),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3489⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z5143,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨(R u54 Z1944 54),(R Z6300 u83 83),(R u54 Z1944 54),(R u54 Z1944 54)⟩,⟨(R u119 (R Z2834 u117 117) 119),(R Z7498 u83 83),(R u119 (R Z2834 u117 117) 119),(R u119 (R Z2834 u117 117) 119)⟩,Z3719⟩,⟨⟨(R u96 Z1244 96),Z5309,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u98 (R u74 Z2177 74) 98),(R Z6572 u99 99),(R u98 (R u74 Z2177 74) 98),(R u98 (R u74 Z2177 74) 98)⟩,⟨Z3049,Z7710,Z3049,Z3049⟩,Z3884⟩⟩,⟨⟨⟨Z308,Z4609,Z308,Z308⟩,⟨Z1485,Z5712,Z1485,Z1485⟩,⟨(R u48 Z2364 48),Z7010,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3320⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z4904,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u96 Z1647 96),Z5870,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u113 (R u98 Z2558 98) 113),(R Z7171 u71 71),(R u113 (R u98 Z2558 98) 113),(R u113 (R u98 Z2558 98) 113)⟩,Z3542⟩,⟨⟨(R u4 Z1008 4),Z5189,(R u4 Z1008 4),(R u4 Z1008 4)⟩,⟨(R u119 Z2017 119),(R Z6349 u83 83),(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨(R u113 Z2930 113),Z7540,(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z3793⟩,⟨⟨Z1307,Z5374,Z1307,Z1307⟩,⟨(R u75 Z2228 75),Z6622,(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨Z3103,(R Z7781 u99 99),Z3103,Z3103⟩,Z4027⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4229,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u74 Z1353 74),Z5459,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u112 Z2281 112),(R Z6890 u71 71),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3143⟩,⟨⟨(R Z403 u71 71),Z4713,(R Z403 u71 71),(R Z403 u71 71)⟩,⟨(R u32 Z1523 32),Z5751,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2410 48),(R Z7080 u71 71),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3375⟩,⟨⟨(R Z749 u11 11),Z5059,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R u98 (R (R Z1761 u66 66) u97 97) 98),Z6094,(R u98 (R (R Z1761 u66 66) u97 97) 98),(R u98 (R (R Z1761 u66 66) u97 97) 98)⟩,⟨Z2675,Z7436,Z2675,Z2675⟩,Z3617⟩,⟨⟨(R u85 Z1124 85),Z5255,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u112 Z2076 112),(R Z6405 u83 83),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2987,(R Z7587 u83 83),Z2987,Z2987⟩,Z3852⟩⟩,⟨⟨⟨(R u4 (R Z165 u3 3) 4),Z4353,(R u4 (R Z165 u3 3) 4),(R u4 (R Z165 u3 3) 4)⟩,⟨(R u75 Z1405 75),Z5585,(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨Z2317,(R Z6946 u83 83),Z2317,Z2317⟩,(R Z3205 u118 118)⟩,⟨⟨(R u75 (R u67 Z547 67) 75),Z4769,(R u75 (R u67 Z547 67) 75),(R u75 (R u67 Z547 67) 75)⟩,⟨(R u32 Z1573 32),Z5785,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2471 48),(R (R Z7104 u71 71) u83 83),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3445⟩,⟨⟨Z883,Z5103,Z883,Z883⟩,⟨Z1871,(R Z6142 u71 71),Z1871,Z1871⟩,⟨(R u54 (R Z2755 u50 50) 54),Z7468,(R u54 (R Z2755 u50 50) 54),(R u54 (R Z2755 u50 50) 54)⟩,Z3672⟩,⟨⟨(R u32 Z1215 32),Z5287,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2142,(R Z6448 u83 83),Z2142,Z2142⟩,⟨(R (R Z3020 u51 51) u57 57),(R Z7622 u83 83),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩,Z3869⟩⟩,⟨⟨⟨Z271,Z4493,Z271,Z271⟩,⟨(R u96 Z1446 96),Z5684,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2345,(R Z6970 u83 83),Z2345,Z2345⟩,Z3260⟩,⟨⟨Z626,Z4850,Z626,Z626⟩,⟨(R u96 Z1605 96),Z5849,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u49 Z2500 49),(R Z7145 u71 71),(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3496⟩,⟨⟨(R Z958 u51 51),Z5147,(R Z958 u51 51),(R Z958 u51 51)⟩,⟨(R u98 Z1955 98),(R Z6316 u99 99),(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨(R u119 (R Z2839 u117 117) 119),Z7514,(R u119 (R Z2839 u117 117) 119),(R u119 (R Z2839 u117 117) 119)⟩,Z3758⟩,⟨⟨Z1255,Z5330,Z1255,Z1255⟩,⟨(R u98 (R u74 Z2182 74) 98),(R Z6576 u99 99),(R u98 (R u74 Z2182 74) 98),(R u98 (R u74 Z2182 74) 98)⟩,⟨Z3054,Z7722,Z3054,Z3054⟩,Z3979⟩⟩,⟨⟨⟨Z316,Z4619,Z316,Z316⟩,⟨(R u85 Z1497 85),Z5722,(R u85 Z1497 85),(R u85 Z1497 85)⟩,⟨(R u112 Z2378 112),Z7020,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3324⟩,⟨⟨Z671,Z4921,Z671,Z671⟩,⟨(R u96 Z1651 96),(R Z5918 u99 99),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2628,(R Z7402 u99 99),Z2628,Z2628⟩,Z3559⟩,⟨⟨(R (R Z1036 u68 68) u83 83),Z5203,(R (R Z1036 u68 68) u83 83),(R (R Z1036 u68 68) u83 83)⟩,⟨(R u48 Z2038 48),Z6358,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u113 Z2937 113),Z7546,(R u113 Z2937 113),(R u113 Z2937 113)⟩,Z3810⟩,⟨⟨(R Z1328 u10 10),Z5380,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨Z2242,Z6630,Z2242,Z2242⟩,⟨Z3108,(R Z7795 u99 99),Z3108,Z3108⟩,Z4037⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4259,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1369,Z5505,Z1369,Z1369⟩,⟨Z2295,(R Z6895 u71 71),Z2295,Z2295⟩,(R Z3152 u117 117)⟩,⟨⟨(R u74 Z498 74),Z4734,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u32 Z1533 32),Z5764,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2430 112),(R (R Z7086 u71 71) u99 99),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3382⟩,⟨⟨Z777,Z5065,Z777,Z777⟩,⟨(R Z1787 u3 3),(R Z6112 u71 71),(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨Z2679,Z7443,Z2679,Z2679⟩,Z3642⟩,⟨⟨Z1138,Z5259,Z1138,Z1138⟩,⟨(R (R Z2107 u9 9) u57 57),(R (R Z6414 u83 83) u99 99),(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨Z2991,(R (R Z7602 u83 83) u99 99),Z2991,Z2991⟩,Z3856⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4363,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u32 Z1418 32),Z5624,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2332,Z6952,Z2332,Z2332⟩,(R Z3210 u118 118)⟩,⟨⟨(R u75 Z557 75),Z4778,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u32 Z1577 32),Z5801,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2475 112),(R Z7120 u71 71),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3452⟩,⟨⟨(R Z906 u50 50),Z5122,(R Z906 u50 50),(R Z906 u50 50)⟩,⟨Z1897,(R Z6158 u71 71),Z1897,Z1897⟩,⟨(R u119 Z2818 119),Z7478,(R u119 Z2818 119),(R u119 Z2818 119)⟩,Z3699⟩,⟨⟨(R u32 Z1221 32),Z5293,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u98 Z2164 98),Z6504,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨Z3026,(R Z7697 u99 99),Z3026,Z3026⟩,Z3875⟩⟩,⟨⟨⟨Z289,Z4577,Z289,Z289⟩,⟨(R u96 Z1456 96),Z5700,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2349 48),Z6986,(R u48 Z2349 48),(R u48 Z2349 48)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z634,Z4862,Z634,Z634⟩,⟨(R u32 Z1627 32),Z5859,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u113 Z2508 113),(R Z7151 u71 71),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3503⟩,⟨⟨Z989,Z5163,Z989,Z989⟩,⟨(R u98 Z1968 98),Z6324,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R Z2865 u55 55),Z7521,(R Z2865 u55 55),(R Z2865 u55 55)⟩,Z3763⟩,⟨⟨Z1281,Z5359,Z1281,Z1281⟩,⟨Z2203,(R Z6598 u99 99),Z2203,Z2203⟩,⟨Z3075,(R Z7769 u99 99),Z3075,Z3075⟩,Z3991⟩⟩,⟨⟨⟨(R Z323 u3 3),Z4667,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R u85 Z1501 85),Z5729,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u112 Z2388 112),Z7026,(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3328⟩,⟨⟨(R u74 Z702 74),Z4932,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u96 Z1655 96),(R Z6030 u71 71),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2648,Z7408,Z2648,Z2648⟩,Z3566⟩,⟨⟨(R (R Z1040 u68 68) u83 83),Z5224,(R (R Z1040 u68 68) u83 83),(R (R Z1040 u68 68) u83 83)⟩,⟨(R u48 Z2047 48),(R Z6368 u99 99),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2958,Z7554,Z2958,Z2958⟩,Z3817⟩,⟨⟨Z1335,Z5394,Z1335,Z1335⟩,⟨(R u48 Z2249 48),Z6648,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3115,Z7801,Z3115,Z3115⟩,Z4047⟩⟩⟩,⟨⟨⟨⟨(R u4 Z157 4),Z4299,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1378,Z5547,Z1378,Z1378⟩,⟨Z2306,(R Z6933 u83 83),Z2306,Z2306⟩,(R Z3157 u117 117)⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z4746,(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨(R u96 Z1547 96),Z5774,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2434 112),(R Z7092 u71 71),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3394⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5069,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1818,(R (R Z6119 u71 71) u83 83),Z1818,Z1818⟩,⟨(R u49 Z2698 49),(R Z7458 u99 99),(R u49 Z2698 49),(R u49 Z2698 49)⟩,Z3649⟩,⟨⟨(R Z1169 u21 21),Z5263,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨Z2115,(R Z6420 u83 83),Z2115,Z2115⟩,⟨Z2996,(R Z7609 u83 83),Z2996,Z2996⟩,Z3860⟩⟩,⟨⟨⟨Z258,Z4401,Z258,Z258⟩,⟨(R u32 Z1425 32),Z5649,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2336,Z6958,Z2336,Z2336⟩,Z3234⟩,⟨⟨(R (R Z588 u10 10) u11 11),Z4782,(R (R Z588 u10 10) u11 11),(R (R Z588 u10 10) u11 11)⟩,⟨(R u32 Z1581 32),Z5813,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2479 112),(R Z7126 u71 71),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3460⟩,⟨⟨Z927,Z5138,Z927,Z927⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),(R Z6166 u71 71),(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,⟨(R u119 Z2830 119),(R (R Z7492 u83 83) u99 99),(R u119 Z2830 119),(R u119 Z2830 119)⟩,Z3706⟩,⟨⟨(R u96 Z1236 96),Z5305,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u98 Z2170 98),Z6524,(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨Z3044,(R Z7704 u99 99),Z3044,Z3044⟩,Z3880⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4597,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨Z1473,Z5705,Z1473,Z1473⟩,⟨(R u48 Z2360 48),(R Z7002 u99 99),(R u48 Z2360 48),(R u48 Z2360 48)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z648,Z4878,Z648,Z648⟩,⟨(R u96 Z1643 96),Z5865,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u113 (R u98 Z2551 98) 113),(R Z7157 u71 71),(R u113 (R u98 Z2551 98) 113),(R u113 (R u98 Z2551 98) 113)⟩,Z3536⟩,⟨⟨(R u4 Z995 4),Z5183,(R u4 Z995 4),(R u4 Z995 4)⟩,⟨Z1990,Z6342,Z1990,Z1990⟩,⟨(R u113 Z2921 113),(R Z7536 u99 99),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3769⟩,⟨⟨(R Z1302 u81 81),Z5365,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨(R Z2212 u11 11),Z6605,(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨Z3081,(R Z7775 u99 99),Z3081,Z3081⟩,Z4009⟩⟩,⟨⟨⟨Z356,Z4689,Z356,Z356⟩,⟨(R u85 Z1509 85),Z5741,(R u85 Z1509 85),(R u85 Z1509 85)⟩,⟨(R u48 Z2402 48),(R Z7068 u71 71),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3337⟩,⟨⟨(R u74 Z715 74),Z4947,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6058,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R Z7414 u83 83) u99 99),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3579⟩,⟨⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z5232,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨(R u112 Z2061 112),Z6375,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R (R Z2967 u50 50) u57 57),Z7565,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩,Z3830⟩,⟨⟨(R u74 Z1339 74),Z5408,(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨(R u48 Z2260 48),Z6668,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3125,Z7807,Z3125,Z3125⟩,Z4123⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4183,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u74 Z1349 74),Z5416,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R u112 Z2275 112),Z6712,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3132,Z7831,Z3132,Z3132⟩⟩,⟨⟨Z377,Z4705,Z377,Z377⟩,⟨(R u32 Z1520 32),Z5746,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2407 48),(R Z7075 u71 71),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3359⟩,⟨⟨Z740,Z5053,Z740,Z740⟩,⟨(R u98 Z1755 98),Z6076,(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨Z2672,(R Z7421 u83 83),Z2672,Z2672⟩,Z3614⟩,⟨⟨(R u54 Z1115 54),Z5242,(R u54 Z1115 54),(R u54 Z1115 54)⟩,⟨(R u112 Z2071 112),Z6396,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2979,(R Z7582 u83 83),Z2979,Z2979⟩,Z3848⟩⟩,⟨⟨⟨(R u4 (R Z162 u3 3) 4),Z4333,(R u4 (R Z162 u3 3) 4),(R u4 (R Z162 u3 3) 4)⟩,⟨(R u75 Z1396 75),Z5576,(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨Z2313,Z6940,Z2313,Z2313⟩,(R u54 Z3175 54)⟩,⟨⟨(R u75 Z544 75),Z4760,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R u96 Z1559 96),Z5779,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2458 48),(R (R Z7099 u71 71) u83 83),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3437⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5083,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u98 Z1856 98),(R (R Z6136 u71 71) u99 99),(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨(R u54 Z2749 54),Z7465,(R u54 Z2749 54),(R u54 Z2749 54)⟩,Z3666⟩,⟨⟨Z1201,Z5272,Z1201,Z1201⟩,⟨(R (R Z2135 u73 73) u97 97),(R Z6442 u83 83),(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨Z3006,(R Z7617 u83 83),Z3006,Z3006⟩,Z3865⟩⟩,⟨⟨⟨Z267,Z4463,Z267,Z267⟩,⟨(R u96 Z1440 96),Z5669,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2342,(R Z6965 u83 83),Z2342,Z2342⟩,Z3253⟩,⟨⟨Z620,Z4797,Z620,Z620⟩,⟨(R u96 Z1602 96),Z5834,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2484 112),(R (R Z7142 u71 71) u99 99),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3491⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z5144,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨(R Z1946 u34 34),Z6306,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨(R u119 (R Z2835 u117 117) 119),(R Z7499 u83 83),(R u119 (R Z2835 u117 117) 119),(R u119 (R Z2835 u117 117) 119)⟩,Z3721⟩,⟨⟨(R u96 Z1245 96),Z5310,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u74 Z2178 74),(R Z6573 u99 99),(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z3050,Z7711,Z3050,Z3050⟩,Z3885⟩⟩,⟨⟨⟨Z309,Z4613,Z309,Z309⟩,⟨(R Z1487 u21 21),Z5713,(R Z1487 u21 21),(R Z1487 u21 21)⟩,⟨(R u112 Z2375 112),Z7014,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3321⟩,⟨⟨(R Z668 u69 69),Z4905,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u96 Z1648 96),Z5871,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u119 (R u113 Z2602 113) 119),(R Z7172 u71 71),(R u119 (R u113 Z2602 113) 119),(R u119 (R u113 Z2602 113) 119)⟩,Z3553⟩,⟨⟨(R u4 Z1009 4),Z5191,(R u4 Z1009 4),(R u4 Z1009 4)⟩,⟨(R (R Z2025 u71 71) u99 99),(R Z6350 u83 83),(R (R Z2025 u71 71) u99 99),(R (R Z2025 u71 71) u99 99)⟩,⟨(R u113 Z2933 113),Z7543,(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3794⟩,⟨⟨Z1311,Z5376,Z1311,Z1311⟩,⟨(R u75 Z2231 75),Z6624,(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨Z3104,(R Z7784 u99 99),Z3104,Z3104⟩,Z4029⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u9 9),Z4233,(R (R (R u1 Z18 1) u3 3) u9 9),(R (R (R u1 Z18 1) u3 3) u9 9)⟩,⟨Z1355,Z5480,Z1355,Z1355⟩,⟨(R u112 Z2285 112),(R (R Z6892 u71 71) u99 99),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3144⟩,⟨⟨(R (R Z404 u68 68) u71 71),Z4715,(R (R Z404 u68 68) u71 71),(R (R Z404 u68 68) u71 71)⟩,⟨(R u32 Z1530 32),Z5752,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2411 48),(R Z7081 u71 71),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3376⟩,⟨⟨(R u75 Z762 75),Z5060,(R u75 Z762 75),(R u75 Z762 75)⟩,⟨(R u98 (R (R Z1762 u66 66) u97 97) 98),Z6098,(R u98 (R (R Z1762 u66 66) u97 97) 98),(R u98 (R (R Z1762 u66 66) u97 97) 98)⟩,⟨Z2676,Z7437,Z2676,Z2676⟩,Z3618⟩,⟨⟨(R u85 Z1126 85),Z5256,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z2083,(R Z6406 u83 83),Z2083,Z2083⟩,⟨Z2988,(R (R Z7597 u83 83) u99 99),Z2988,Z2988⟩,Z3853⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4355,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1408 u83 83),Z5586,(R Z1408 u83 83),(R Z1408 u83 83)⟩,⟨Z2326,Z6948,Z2326,Z2326⟩,(R Z3206 u118 118)⟩,⟨⟨(R u75 Z548 75),Z4770,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u32 Z1574 32),Z5786,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2472 112),(R (R Z7105 u71 71) u83 83),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3446⟩,⟨⟨Z894,Z5104,Z894,Z894⟩,⟨Z1885,(R Z6144 u71 71),Z1885,Z1885⟩,⟨(R u54 (R Z2756 u50 50) 54),Z7471,(R u54 (R Z2756 u50 50) 54),(R u54 (R Z2756 u50 50) 54)⟩,Z3680⟩,⟨⟨(R u32 Z1216 32),Z5288,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R (R Z2158 u10 10) u34 34),(R Z6498 u99 99),(R (R Z2158 u10 10) u34 34),(R (R Z2158 u10 10) u34 34)⟩,⟨(R (R Z3021 u51 51) u57 57),(R Z7630 u83 83),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩,Z3870⟩⟩,⟨⟨⟨Z272,Z4529,Z272,Z272⟩,⟨(R u96 Z1450 96),Z5692,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2346,(R Z6983 u99 99),Z2346,Z2346⟩,Z3264⟩,⟨⟨Z627,Z4854,Z627,Z627⟩,⟨(R u96 Z1606 96),Z5855,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u49 Z2501 49),(R Z7146 u71 71),(R u49 Z2501 49),(R u49 Z2501 49)⟩,Z3498⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z5152,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨(R u98 Z1957 98),Z6318,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨Z2840,Z7515,Z2840,Z2840⟩,Z3759⟩,⟨⟨(R (R Z1278 u9 9) u57 57),Z5336,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨Z2189,(R Z6580 u99 99),Z2189,Z2189⟩,⟨Z3055,Z7730,Z3055,Z3055⟩,Z3981⟩⟩,⟨⟨⟨Z320,Z4629,Z320,Z320⟩,⟨Z1498,Z5723,Z1498,Z1498⟩,⟨(R u112 Z2385 112),Z7021,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3325⟩,⟨⟨(R Z694 u10 10),Z4923,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u96 Z1652 96),Z5942,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2645,Z7403,Z2645,Z2645⟩,Z3560⟩,⟨⟨(R Z1037 u83 83),Z5205,(R Z1037 u83 83),(R Z1037 u83 83)⟩,⟨(R u48 Z2039 48),(R Z6365 u99 99),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u113 Z2939 113),Z7549,(R u113 Z2939 113),(R u113 Z2939 113)⟩,Z3813⟩,⟨⟨Z1329,Z5381,Z1329,Z1329⟩,⟨(R u48 Z2243 48),Z6632,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3109,(R Z7796 u99 99),Z3109,Z3109⟩,Z4039⟩⟩⟩,⟨⟨⟨⟨(R u4 Z152 4),Z4275,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1371,Z5526,Z1371,Z1371⟩,⟨Z2301,(R Z6898 u71 71),Z2301,Z2301⟩,(R Z3153 u117 117)⟩,⟨⟨(R u74 Z501 74),Z4735,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u32 Z1534 32),Z5765,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2431 112),(R Z7087 u71 71),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3384⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5066,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z1788 u3 3) u51 51),(R Z6113 u71 71),(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨Z2680,(R Z7453 u99 99),Z2680,Z2680⟩,Z3644⟩,⟨⟨(R Z1147 u118 118),Z5260,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R (R Z2108 u9 9) u57 57),(R (R Z6416 u83 83) u99 99),(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨Z2993,(R (R Z7604 u83 83) u99 99),Z2993,Z2993⟩,Z3857⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4385,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u32 Z1419 32),Z5630,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2333,Z6953,Z2333,Z2333⟩,Z3211⟩,⟨⟨(R u75 (R u67 Z558 67) 75),Z4779,(R u75 (R u67 Z558 67) 75),(R u75 (R u67 Z558 67) 75)⟩,⟨(R u32 Z1578 32),Z5806,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2476 112),(R Z7121 u71 71),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3454⟩,⟨⟨(R Z907 u50 50),Z5127,(R Z907 u50 50),(R Z907 u50 50)⟩,⟨Z1899,(R Z6160 u71 71),Z1899,Z1899⟩,⟨(R u119 Z2821 119),Z7487,(R u119 Z2821 119),(R u119 Z2821 119)⟩,Z3701⟩,⟨⟨(R u96 Z1229 96),Z5298,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u74 Z2166 74),Z6506,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z3031,(R Z7698 u99 99),Z3031,Z3031⟩,Z3877⟩⟩,⟨⟨⟨Z293,Z4579,Z293,Z293⟩,⟨(R u96 Z1457 96),Z5701,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2350 48),Z6990,(R u48 Z2350 48),(R u48 Z2350 48)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z638,Z4865,Z638,Z638⟩,⟨(R u32 Z1628 32),Z5860,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u113 Z2512 113),(R Z7152 u71 71),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3505⟩,⟨⟨Z990,Z5167,Z990,Z990⟩,⟨(R Z1974 u118 118),Z6326,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u119 Z2872 119),(R Z7531 u99 99),(R u119 Z2872 119),(R u119 Z2872 119)⟩,Z3764⟩,⟨⟨Z1284,Z5360,Z1284,Z1284⟩,⟨Z2206,(R Z6600 u99 99),Z2206,Z2206⟩,⟨Z3077,(R Z7770 u99 99),Z3077,Z3077⟩,Z3993⟩⟩,⟨⟨⟨(R Z326 u3 3),Z4673,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R u85 Z1503 85),Z5733,(R u85 Z1503 85),(R u85 Z1503 85)⟩,⟨(R u112 Z2389 112),Z7034,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3331⟩,⟨⟨(R u74 Z703 74),Z4933,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u96 Z1656 96),Z6042,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R (R Z2649 u50 50) u51 51),Z7409,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3572⟩,⟨⟨(R Z1041 u68 68),Z5227,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨(R u48 Z2048 48),Z6372,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2959,Z7555,Z2959,Z2959⟩,Z3823⟩,⟨⟨(R u74 Z1336 74),Z5395,(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨(R u48 Z2254 48),Z6650,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3119,Z7802,Z3119,Z3119⟩,Z4059⟩⟩⟩,⟨⟨⟨⟨(R u4 Z158 4),Z4301,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R Z1381 u11 11),Z5548,(R Z1381 u11 11),(R Z1381 u11 11)⟩,⟨Z2307,Z6935,Z2307,Z2307⟩,Z3158⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z4751,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨(R u96 Z1549 96),Z5775,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2435 112),(R Z7093 u71 71),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3397⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5070,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1824,(R (R Z6120 u71 71) u83 83),Z1824,Z1824⟩,⟨(R u54 Z2736 54),(R Z7459 u99 99),(R u54 Z2736 54),(R u54 Z2736 54)⟩,Z3651⟩,⟨⟨(R (R Z1170 u21 21) u55 55),Z5264,(R (R Z1170 u21 21) u55 55),(R (R Z1170 u21 21) u55 55)⟩,⟨Z2121,(R Z6422 u83 83),Z2121,Z2121⟩,⟨Z2997,(R Z7610 u83 83),Z2997,Z2997⟩,Z3861⟩⟩,⟨⟨⟨Z259,Z4415,Z259,Z259⟩,⟨(R u32 Z1426 32),Z5658,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2338,(R Z6960 u83 83),Z2338,Z2338⟩,(R Z3235 u55 55)⟩,⟨⟨(R u75 (R u74 Z594 74) 75),Z4788,(R u75 (R u74 Z594 74) 75),(R u75 (R u74 Z594 74) 75)⟩,⟨(R u32 Z1582 32),Z5814,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2480 112),(R Z7127 u71 71),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3462⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5140,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),(R Z6168 u71 71),(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,⟨(R u119 Z2831 119),(R Z7493 u83 83),(R u119 Z2831 119),(R u119 Z2831 119)⟩,Z3708⟩,⟨⟨(R u96 Z1238 96),Z5306,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u98 (R u74 Z2171 74) 98),Z6528,(R u98 (R u74 Z2171 74) 98),(R u98 (R u74 Z2171 74) 98)⟩,⟨Z3046,Z7705,Z3046,Z3046⟩,Z3881⟩⟩,⟨⟨⟨(R Z297 u69 69),Z4601,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1476,Z5706,Z1476,Z1476⟩,⟨(R u48 Z2361 48),(R Z7007 u99 99),(R u48 Z2361 48),(R u48 Z2361 48)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z654,Z4887,Z654,Z654⟩,⟨(R u96 Z1644 96),Z5866,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u113 Z2552 113),(R Z7161 u71 71),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3538⟩,⟨⟨Z996,Z5184,Z996,Z996⟩,⟨(R Z1998 u55 55),Z6344,(R Z1998 u55 55),(R Z1998 u55 55)⟩,⟨(R u113 Z2924 113),(R Z7537 u99 99),(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z3771⟩,⟨⟨(R (R Z1304 u73 73) u81 81),Z5368,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨Z2218,Z6608,Z2218,Z2218⟩,⟨Z3088,(R Z7776 u99 99),Z3088,Z3088⟩,Z4015⟩⟩,⟨⟨⟨Z357,Z4693,Z357,Z357⟩,⟨(R u85 Z1510 85),Z5742,(R u85 Z1510 85),(R u85 Z1510 85)⟩,⟨(R u48 Z2403 48),(R (R Z7069 u71 71) u83 83),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3339⟩,⟨⟨Z721,Z5001,Z721,Z721⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6060,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2660,(R Z7415 u83 83),Z2660,Z2660⟩,Z3589⟩,⟨⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z5233,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨(R u112 Z2064 112),Z6376,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R (R Z2968 u50 50) u57 57),Z7566,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩,Z3831⟩,⟨⟨(R u74 Z1341 74),Z5409,(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨(R u48 Z2261 48),Z6670,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3126 u57 57),Z7815,(R Z3126 u57 57),(R Z3126 u57 57)⟩,Z4131⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4197,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u74 Z1350 74),Z5417,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u112 Z2279 112),(R Z6887 u71 71),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3134,Z7852,Z3134,Z3134⟩⟩,⟨⟨(R (R Z400 u68 68) u71 71),Z4709,(R (R Z400 u68 68) u71 71),(R (R Z400 u68 68) u71 71)⟩,⟨(R u32 Z1521 32),Z5747,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2408 48),(R Z7076 u71 71),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3372⟩,⟨⟨(R Z747 u11 11),Z5057,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R u98 (R Z1759 u97 97) 98),Z6080,(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,⟨Z2673,(R Z7422 u83 83),Z2673,Z2673⟩,Z3615⟩,⟨⟨(R Z1116 u21 21),Z5247,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R u112 Z2073 112),Z6398,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2984,(R Z7585 u83 83),Z2984,Z2984⟩,Z3849⟩⟩,⟨⟨⟨(R u4 (R Z163 u3 3) 4),Z4335,(R u4 (R Z163 u3 3) 4),(R u4 (R Z163 u3 3) 4)⟩,⟨(R u75 Z1398 75),Z5581,(R u75 Z1398 75),(R u75 Z1398 75)⟩,⟨Z2314,Z6943,Z2314,Z2314⟩,(R u54 Z3176 54)⟩,⟨⟨(R u75 Z545 75),Z4763,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u96 Z1560 96),Z5780,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2461 48),(R (R Z7100 u71 71) u83 83),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3439⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5096,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u98 Z1858 98),(R Z6138 u71 71),(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨(R u54 Z2750 54),Z7466,(R u54 Z2750 54),(R u54 Z2750 54)⟩,Z3668⟩,⟨⟨(R u32 Z1209 32),Z5274,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2136,(R Z6444 u83 83),Z2136,Z2136⟩,⟨Z3009,(R Z7620 u83 83),Z3009,Z3009⟩,Z3866⟩⟩,⟨⟨⟨Z268,Z4477,Z268,Z268⟩,⟨(R u96 Z1444 96),Z5671,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2343,(R Z6968 u83 83),Z2343,Z2343⟩,(R u119 Z3254 119)⟩,⟨⟨Z621,Z4836,Z621,Z621⟩,⟨(R u96 Z1603 96),Z5836,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2485 112),(R (R Z7143 u71 71) u99 99),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3493⟩,⟨⟨Z941,Z5145,Z941,Z941⟩,⟨(R u98 Z1951 98),Z6308,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R u119 (R Z2836 u117 117) 119),(R Z7500 u83 83),(R u119 (R Z2836 u117 117) 119),(R u119 (R Z2836 u117 117) 119)⟩,Z3737⟩,⟨⟨(R u96 Z1247 96),Z5311,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u98 Z2179 98),(R Z6574 u99 99),(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨Z3051,Z7717,Z3051,Z3051⟩,Z3886⟩⟩,⟨⟨⟨Z310,Z4615,Z310,Z310⟩,⟨(R Z1488 u21 21),Z5714,(R Z1488 u21 21),(R Z1488 u21 21)⟩,⟨(R u112 Z2376 112),Z7015,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3322⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z4910,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u96 Z1649 96),Z5872,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u113 Z2603 113),(R Z7398 u83 83),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3555⟩,⟨⟨Z1028,Z5197,Z1028,Z1028⟩,⟨Z2030,(R Z6351 u83 83),Z2030,Z2030⟩,⟨(R u113 Z2934 113),Z7544,(R u113 Z2934 113),(R u113 Z2934 113)⟩,Z3799⟩,⟨⟨Z1314,Z5377,Z1314,Z1314⟩,⟨(R u75 Z2234 75),Z6626,(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨Z3105,(R Z7785 u99 99),Z3105,Z3105⟩,Z4031⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4247,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1360,Z5485,Z1360,Z1360⟩,⟨(R u112 Z2286 112),(R Z6893 u71 71),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3147⟩,⟨⟨(R Z405 u68 68),Z4723,(R Z405 u68 68),(R Z405 u68 68)⟩,⟨(R u32 Z1531 32),Z5760,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2428 112),(R (R Z7082 u71 71) u83 83),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3378⟩,⟨⟨(R u75 Z763 75),Z5062,(R u75 Z763 75),(R u75 Z763 75)⟩,⟨(R u98 (R (R Z1763 u66 66) u97 97) 98),Z6100,(R u98 (R (R Z1763 u66 66) u97 97) 98),(R u98 (R (R Z1763 u66 66) u97 97) 98)⟩,⟨Z2677,Z7438,Z2677,Z2677⟩,Z3619⟩,⟨⟨(R u85 Z1127 85),Z5257,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z2084,(R Z6407 u83 83),Z2084,Z2084⟩,⟨Z2989,(R (R Z7598 u83 83) u99 99),Z2989,Z2989⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4359,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1413,Z5597,Z1413,Z1413⟩,⟨Z2327,(R Z6950 u99 99),Z2327,Z2327⟩,Z3207⟩,⟨⟨(R u75 (R u67 Z555 67) 75),Z4773,(R u75 (R u67 Z555 67) 75),(R u75 (R u67 Z555 67) 75)⟩,⟨(R u32 Z1575 32),Z5787,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2473 112),(R (R Z7106 u71 71) u83 83),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3447⟩,⟨⟨Z904,Z5110,Z904,Z904⟩,⟨Z1894,(R Z6146 u71 71),Z1894,Z1894⟩,⟨(R u54 (R Z2757 u50 50) 54),Z7472,(R u54 (R Z2757 u50 50) 54),(R u54 (R Z2757 u50 50) 54)⟩,Z3684⟩,⟨⟨(R u32 Z1218 32),Z5289,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R Z2159 u10 10),(R Z6500 u99 99),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z7631 u83 83),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,Z3872⟩⟩,⟨⟨⟨Z287,Z4533,Z287,Z287⟩,⟨(R u96 Z1451 96),Z5696,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2347,Z6984,Z2347,Z2347⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z628,Z4857,Z628,Z628⟩,⟨(R u96 Z1607 96),Z5856,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R Z7149 u71 71),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57)⟩,Z3500⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z5160,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨Z1959,Z6320,Z1959,Z1959⟩,⟨(R u54 Z2852 54),Z7516,(R u54 Z2852 54),(R u54 Z2852 54)⟩,Z3760⟩,⟨⟨(R (R Z1279 u9 9) u57 57),Z5337,(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨Z2200,(R Z6592 u99 99),Z2200,Z2200⟩,⟨Z3056,Z7731,Z3056,Z3056⟩,Z3985⟩⟩,⟨⟨⟨(R Z321 u3 3),Z4643,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨Z1499,Z5724,Z1499,Z1499⟩,⟨(R u112 Z2386 112),Z7024,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3326⟩,⟨⟨Z695,Z4926,Z695,Z695⟩,⟨(R u96 Z1653 96),Z5946,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2646,Z7404,Z2646,Z2646⟩,Z3561⟩,⟨⟨(R (R Z1038 u68 68) u83 83),Z5211,(R (R Z1038 u68 68) u83 83),(R (R Z1038 u68 68) u83 83)⟩,⟨(R u48 Z2041 48),(R Z6366 u99 99),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2942,Z7550,Z2942,Z2942⟩,Z3814⟩,⟨⟨(R Z1330 u10 10),Z5389,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u48 Z2247 48),Z6642,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3113,Z7797,Z3113,Z3113⟩,Z4043⟩⟩⟩,⟨⟨⟨⟨(R u4 Z154 4),Z4279,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1373,Z5529,Z1373,Z1373⟩,⟨Z2302,(R Z6899 u71 71),Z2302,Z2302⟩,(R Z3155 u117 117)⟩,⟨⟨(R u74 Z504 74),Z4740,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u32 Z1535 32),Z5766,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2432 112),(R Z7088 u71 71),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3385⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5067,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R Z1789 u3 3) u51 51),(R Z6114 u71 71),(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R u54 (R u49 Z2686 49) 54),(R Z7454 u99 99),(R u54 (R u49 Z2686 49) 54),(R u54 (R u49 Z2686 49) 54)⟩,Z3645⟩,⟨⟨Z1148,Z5261,Z1148,Z1148⟩,⟨(R (R Z2109 u9 9) u57 57),(R Z6417 u83 83),(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨Z2994,(R Z7605 u83 83),Z2994,Z2994⟩,Z3858⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4389,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u32 Z1420 32),Z5643,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2334,Z6956,Z2334,Z2334⟩,(R Z3232 u55 55)⟩,⟨⟨(R u75 (R Z561 u73 73) 75),Z4780,(R u75 (R Z561 u73 73) 75),(R u75 (R Z561 u73 73) 75)⟩,⟨(R u32 Z1579 32),Z5809,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2477 112),(R Z7122 u71 71),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3455⟩,⟨⟨(R Z908 u50 50),Z5135,(R Z908 u50 50),(R Z908 u50 50)⟩,⟨(R (R Z1919 u69 69) u97 97),(R Z6162 u71 71),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R u119 Z2822 119),Z7488,(R u119 Z2822 119),(R u119 Z2822 119)⟩,Z3703⟩,⟨⟨(R u96 Z1232 96),Z5303,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u98 Z2167 98),Z6508,(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨Z3032,(R Z7699 u99 99),Z3032,Z3032⟩,Z3878⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z4583,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R u96 Z1458 96),Z5702,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2351 48),Z6991,(R u48 Z2351 48),(R u48 Z2351 48)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨(R Z643 u9 9),Z4874,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u32 Z1631 32),Z5863,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),(R Z7155 u71 71),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117)⟩,Z3506⟩,⟨⟨(R u4 Z992 4),Z5173,(R u4 Z992 4),(R u4 Z992 4)⟩,⟨Z1977,Z6328,Z1977,Z1977⟩,⟨(R u119 Z2876 119),(R Z7532 u99 99),(R u119 Z2876 119),(R u119 Z2876 119)⟩,Z3765⟩,⟨⟨Z1293,Z5362,Z1293,Z1293⟩,⟨Z2210,Z6602,Z2210,Z2210⟩,⟨Z3078,(R Z7773 u99 99),Z3078,Z3078⟩,Z3995⟩⟩,⟨⟨⟨Z353,Z4685,Z353,Z353⟩,⟨(R u85 Z1506 85),Z5738,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨(R u112 Z2390 112),Z7035,(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3333⟩,⟨⟨Z706,Z4934,Z706,Z706⟩,⟨(R u96 Z1657 96),(R Z6050 u83 83),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R (R Z2650 u50 50) u51 51),Z7410,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3575⟩,⟨⟨(R u85 Z1070 85),Z5230,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u48 Z2050 48),Z6373,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2962,Z7556,Z2962,Z2962⟩,Z3826⟩,⟨⟨Z1337,Z5404,Z1337,Z1337⟩,⟨(R u48 Z2255 48),Z6652,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3120,Z7805,Z3120,Z3120⟩,Z4067⟩⟩⟩,⟨⟨⟨⟨(R u4 Z159 4),Z4303,(R u4 Z159 4),(R u4 Z159 4)⟩,⟨(R Z1383 u11 11),Z5558,(R Z1383 u11 11),(R Z1383 u11 11)⟩,⟨Z2308,(R Z6937 u99 99),Z2308,Z2308⟩,(R u54 Z3163 54)⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z4752,(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨(R u96 Z1556 96),Z5776,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2436 112),(R Z7094 u71 71),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3399⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5071,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1826,(R Z6126 u71 71),Z1826,Z1826⟩,⟨(R u54 Z2738 54),(R Z7460 u99 99),(R u54 Z2738 54),(R u54 Z2738 54)⟩,Z3661⟩,⟨⟨(R (R Z1172 u21 21) u55 55),Z5265,(R (R Z1172 u21 21) u55 55),(R (R Z1172 u21 21) u55 55)⟩,⟨(R (R Z2131 u73 73) u97 97),(R Z6424 u83 83),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z2998,(R Z7611 u83 83),Z2998,Z2998⟩,Z3862⟩⟩,⟨⟨⟨Z261,Z4435,Z261,Z261⟩,⟨(R u32 Z1430 32),Z5660,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2339,(R (R Z6962 u83 83) u99 99),Z2339,Z2339⟩,(R Z3236 u55 55)⟩,⟨⟨(R u75 (R u74 Z595 74) 75),Z4789,(R u75 (R u74 Z595 74) 75),(R u75 (R u74 Z595 74) 75)⟩,⟨(R u96 Z1599 96),Z5815,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2481 112),(R (R Z7137 u71 71) u99 99),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3465⟩,⟨⟨(R Z931 u81 81),Z5141,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1924,Z6294,Z1924,Z1924⟩,⟨(R u119 Z2832 119),(R Z7494 u83 83),(R u119 Z2832 119),(R u119 Z2832 119)⟩,Z3710⟩,⟨⟨(R u96 Z1241 96),Z5307,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u74 Z2172 74),Z6530,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z3047,Z7706,Z3047,Z3047⟩,Z3882⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4605,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨Z1479,Z5707,Z1479,Z1479⟩,⟨(R u48 Z2362 48),(R Z7008 u99 99),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3317⟩,⟨⟨Z660,Z4900,Z660,Z660⟩,⟨(R u96 Z1645 96),Z5868,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u113 (R u98 Z2556 98) 113),(R Z7162 u71 71),(R u113 (R u98 Z2556 98) 113),(R u113 (R u98 Z2556 98) 113)⟩,Z3539⟩,⟨⟨(R u4 Z999 4),Z5185,(R u4 Z999 4),(R u4 Z999 4)⟩,⟨(R Z2002 u55 55),Z6346,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R u113 Z2927 113),(R Z7538 u99 99),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z3773⟩,⟨⟨(R (R Z1305 u73 73) u81 81),Z5369,(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨(R u75 Z2219 75),Z6617,(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨Z3099,(R Z7779 u99 99),Z3099,Z3099⟩,Z4017⟩⟩,⟨⟨⟨(R u4 Z359 4),Z4697,(R u4 Z359 4),(R u4 Z359 4)⟩,⟨Z1511,Z5743,Z1511,Z1511⟩,⟨(R u48 Z2404 48),(R Z7071 u71 71),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3351⟩,⟨⟨Z724,Z5007,Z724,Z724⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6066 u99 99),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2664,(R Z7416 u83 83),Z2664,Z2664⟩,Z3591⟩,⟨⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z5236,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨(R u112 Z2065 112),Z6378,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R Z7579 u83 83) u99 99),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z3832⟩,⟨⟨Z1342,Z5413,Z1342,Z1342⟩,⟨(R u112 Z2269 112),Z6672,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R Z3127 u57 57),Z7816,(R Z3127 u57 57),(R Z3127 u57 57)⟩,Z4147⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z4221,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u74 Z1352 74),Z5453,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u112 Z2280 112),(R (R Z6888 u71 71) u83 83),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3141⟩,⟨⟨(R (R Z401 u68 68) u71 71),Z4711,(R (R Z401 u68 68) u71 71),(R (R Z401 u68 68) u71 71)⟩,⟨(R u32 Z1522 32),Z5750,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2409 48),(R Z7079 u71 71),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3373⟩,⟨⟨Z748,Z5058,Z748,Z748⟩,⟨(R u98 (R (R Z1760 u66 66) u97 97) 98),Z6092,(R u98 (R (R Z1760 u66 66) u97 97) 98),(R u98 (R (R Z1760 u66 66) u97 97) 98)⟩,⟨Z2674,(R Z7435 u99 99),Z2674,Z2674⟩,Z3616⟩,⟨⟨(R u85 Z1122 85),Z5253,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u112 Z2074 112),Z6400,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2985,(R Z7586 u83 83),Z2985,Z2985⟩,Z3850⟩⟩,⟨⟨⟨(R u4 (R Z164 u3 3) 4),Z4349,(R u4 (R Z164 u3 3) 4),(R u4 (R Z164 u3 3) 4)⟩,⟨(R u75 Z1402 75),Z5583,(R u75 Z1402 75),(R u75 Z1402 75)⟩,⟨Z2315,Z6944,Z2315,Z2315⟩,Z3181⟩,⟨⟨(R u75 (R u67 Z546 67) 75),Z4768,(R u75 (R u67 Z546 67) 75),(R u75 (R u67 Z546 67) 75)⟩,⟨(R u96 Z1561 96),Z5784,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2466 48),(R (R Z7101 u71 71) u83 83),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3443⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5097,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1869 u68 68) u99 99),(R Z6140 u71 71),(R (R Z1869 u68 68) u99 99),(R (R Z1869 u68 68) u99 99)⟩,⟨(R u54 Z2754 54),Z7467,(R u54 Z2754 54),(R u54 Z2754 54)⟩,Z3670⟩,⟨⟨(R u32 Z1210 32),Z5280,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2139,(R Z6446 u83 83),Z2139,Z2139⟩,⟨Z3018,(R Z7621 u83 83),Z3018,Z3018⟩,Z3868⟩⟩,⟨⟨⟨Z270,Z4481,Z270,Z270⟩,⟨(R u96 Z1445 96),Z5679,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2344,(R Z6969 u83 83),Z2344,Z2344⟩,(R u119 Z3255 119)⟩,⟨⟨Z622,Z4848,Z622,Z622⟩,⟨(R u96 Z1604 96),Z5837,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2487 112),(R (R Z7144 u71 71) u99 99),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3495⟩,⟨⟨(R Z957 u3 3),Z5146,(R Z957 u3 3),(R Z957 u3 3)⟩,⟨Z1954,(R Z6314 u99 99),Z1954,Z1954⟩,⟨(R u119 (R Z2837 u117 117) 119),(R Z7513 u99 99),(R u119 (R Z2837 u117 117) 119),(R u119 (R Z2837 u117 117) 119)⟩,Z3756⟩,⟨⟨Z1254,Z5312,Z1254,Z1254⟩,⟨(R u98 (R u74 Z2180 74) 98),(R Z6575 u99 99),(R u98 (R u74 Z2180 74) 98),(R u98 (R u74 Z2180 74) 98)⟩,⟨Z3052,Z7720,Z3052,Z3052⟩,Z3973⟩⟩,⟨⟨⟨Z314,Z4617,Z314,Z314⟩,⟨(R Z1490 u21 21),Z5720,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u112 Z2377 112),Z7016,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3323⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z4916,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u96 Z1650 96),Z5895,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u119 (R u113 Z2612 113) 119),Z7400,(R u119 (R u113 Z2612 113) 119),(R u119 (R u113 Z2612 113) 119)⟩,Z3557⟩,⟨⟨Z1030,Z5198,Z1030,Z1030⟩,⟨(R u48 Z2035 48),(R Z6352 u83 83),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u113 Z2936 113),Z7545,(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z3800⟩,⟨⟨Z1316,Z5379,Z1316,Z1316⟩,⟨(R Z2236 u99 99),Z6628,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z3107,(R Z7794 u99 99),Z3107,Z3107⟩,Z4033⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4255,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1362,Z5496,Z1362,Z1362⟩,⟨(R u112 Z2287 112),(R Z6894 u71 71),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3150⟩,⟨⟨(R u74 Z497 74),Z4733,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u32 Z1532 32),Z5762,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2429 112),(R Z7084 u71 71),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3380⟩,⟨⟨(R Z774 u71 71),Z5063,(R Z774 u71 71),(R Z774 u71 71)⟩,⟨Z1770,(R Z6110 u71 71),Z1770,Z1770⟩,⟨Z2678,Z7442,Z2678,Z2678⟩,Z3620⟩,⟨⟨(R u85 Z1129 85),Z5258,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R Z2105 u9 9),(R Z6408 u83 83),(R Z2105 u9 9),(R Z2105 u9 9)⟩,⟨Z2990,(R (R Z7599 u83 83) u99 99),Z2990,Z2990⟩,Z3855⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4361,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u32 Z1414 32),Z5603,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2329,Z6951,Z2329,Z2329⟩,(R Z3208 u118 118)⟩,⟨⟨(R u75 (R u67 Z556 67) 75),Z4776,(R u75 (R u67 Z556 67) 75),(R u75 (R u67 Z556 67) 75)⟩,⟨(R u32 Z1576 32),Z5788,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2474 112),(R (R Z7119 u71 71) u99 99),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3451⟩,⟨⟨(R Z905 u50 50),Z5116,(R Z905 u50 50),(R Z905 u50 50)⟩,⟨Z1896,(R Z6148 u71 71),Z1896,Z1896⟩,⟨(R u54 (R Z2759 u50 50) 54),Z7473,(R u54 (R Z2759 u50 50) 54),(R u54 (R Z2759 u50 50) 54)⟩,Z3686⟩,⟨⟨(R u32 Z1219 32),Z5290,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R (R Z2162 u10 10) u34 34),Z6502,(R (R Z2162 u10 10) u34 34),(R (R Z2162 u10 10) u34 34)⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z7632 u83 83),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,Z3874⟩⟩,⟨⟨⟨Z288,Z4575,Z288,Z288⟩,⟨(R u96 Z1452 96),Z5699,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2348,Z6985,Z2348,Z2348⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z633,Z4858,Z633,Z633⟩,⟨(R u96 Z1608 96),Z5857,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u113 Z2506 113),(R Z7150 u71 71),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3501⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z5162,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨(R u98 Z1963 98),Z6322,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R u54 Z2853 54),Z7520,(R u54 Z2853 54),(R u54 Z2853 54)⟩,Z3762⟩,⟨⟨(R (R Z1280 u9 9) u57 57),Z5353,(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨Z2201,(R Z6596 u99 99),Z2201,Z2201⟩,⟨Z3066,Z7732,Z3066,Z3066⟩,Z3987⟩⟩,⟨⟨⟨(R Z322 u3 3),Z4663,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨(R u85 Z1500 85),Z5727,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨(R u112 Z2387 112),Z7025,(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3327⟩,⟨⟨(R Z697 u10 10),Z4929,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u96 Z1654 96),Z5951,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2647,Z7405,Z2647,Z2647⟩,Z3564⟩,⟨⟨(R (R Z1039 u68 68) u83 83),Z5217,(R (R Z1039 u68 68) u83 83),(R (R Z1039 u68 68) u83 83)⟩,⟨(R u48 Z2045 48),(R Z6367 u99 99),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2946,Z7551,Z2946,Z2946⟩,Z3816⟩,⟨⟨(R Z1333 u10 10),Z5393,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u48 Z2248 48),Z6644,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3114,Z7800,Z3114,Z3114⟩,Z4045⟩⟩⟩,⟨⟨⟨⟨(R u4 Z156 4),Z4293,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1375,Z5537,Z1375,Z1375⟩,⟨Z2305,Z6932,Z2305,Z2305⟩,(R Z3156 u117 117)⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z4743,(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨(R u96 Z1546 96),Z5772,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2433 112),(R Z7089 u71 71),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3388⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5068,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z1791 u3 3) u51 51),(R (R Z6118 u71 71) u83 83),(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R u54 (R u49 Z2687 49) 54),(R Z7455 u99 99),(R u54 (R u49 Z2687 49) 54),(R u54 (R u49 Z2687 49) 54)⟩,Z3647⟩,⟨⟨Z1154,Z5262,Z1154,Z1154⟩,⟨Z2110,(R Z6418 u83 83),Z2110,Z2110⟩,⟨Z2995,(R Z7606 u83 83),Z2995,Z2995⟩,Z3859⟩⟩,⟨⟨⟨Z247,Z4395,Z247,Z247⟩,⟨(R u32 Z1424 32),Z5645,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2335,Z6957,Z2335,Z2335⟩,(R Z3233 u55 55)⟩,⟨⟨Z565,Z4781,Z565,Z565⟩,⟨(R u32 Z1580 32),Z5810,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2478 112),(R Z7125 u71 71),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3456⟩,⟨⟨Z920,Z5137,Z920,Z920⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),(R Z6164 u71 71),(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,⟨(R u119 Z2823 119),(R Z7490 u83 83),(R u119 Z2823 119),(R u119 Z2823 119)⟩,Z3704⟩,⟨⟨(R u96 Z1235 96),Z5304,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u74 Z2169 74),Z6512,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z3035,(R Z7702 u99 99),Z3035,Z3035⟩,Z3879⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4589,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨Z1466,Z5704,Z1466,Z1466⟩,⟨(R u48 Z2352 48),(R Z7001 u99 99),(R u48 Z2352 48),(R u48 Z2352 48)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨(R Z644 u9 9),Z4875,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u32 Z1642 32),Z5864,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u113 Z2550 113),(R Z7156 u71 71),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3528⟩,⟨⟨Z993,Z5178,Z993,Z993⟩,⟨Z1978,Z6338,Z1978,Z1978⟩,⟨(R Z2892 u118 118),(R Z7533 u99 99),(R Z2892 u118 118),(R Z2892 u118 118)⟩,Z3767⟩,⟨⟨(R (R Z1301 u73 73) u81 81),Z5363,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨(R Z2211 u11 11),Z6604,(R Z2211 u11 11),(R Z2211 u11 11)⟩,⟨Z3080,(R Z7774 u99 99),Z3080,Z3080⟩,Z4001⟩⟩,⟨⟨⟨(R u4 Z354 4),Z4687,(R u4 Z354 4),(R u4 Z354 4)⟩,⟨(R u85 Z1507 85),Z5740,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨Z2401,Z7036,Z2401,Z2401⟩,Z3335⟩,⟨⟨(R u74 Z714 74),Z4935,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u96 Z1658 96),(R Z6052 u83 83),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z7412 u83 83),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3577⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5231,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R u112 Z2058 112),Z6374,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2965,Z7564,Z2965,Z2965⟩,Z3829⟩,⟨⟨Z1338,Z5405,Z1338,Z1338⟩,⟨(R u48 Z2259 48),Z6664,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3121,Z7806,Z3121,Z3121⟩,Z4101⟩⟩⟩,⟨⟨⟨⟨(R u4 Z160 4),Z4307,(R u4 Z160 4),(R u4 Z160 4)⟩,⟨(R u75 Z1389 75),Z5573,(R u75 Z1389 75),(R u75 Z1389 75)⟩,⟨Z2311,Z6938,Z2311,Z2311⟩,Z3165⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z4757,(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨(R u96 Z1557 96),Z5777,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2437 112),(R (R Z7096 u71 71) u83 83),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3433⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5072,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u4 Z1828 4),(R Z6128 u71 71),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u54 Z2742 54),Z7461,(R u54 Z2742 54),(R u54 Z2742 54)⟩,Z3663⟩,⟨⟨(R u119 (R u85 Z1178 85) 119),Z5266,(R u119 (R u85 Z1178 85) 119),(R u119 (R u85 Z1178 85) 119)⟩,⟨(R (R Z2133 u73 73) u97 97),(R Z6428 u83 83),(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨Z2999,(R Z7612 u83 83),Z2999,Z2999⟩,Z3863⟩⟩,⟨⟨⟨Z262,Z4449,Z262,Z262⟩,⟨(R u32 Z1431 32),Z5661,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2340,(R Z6963 u83 83),Z2340,Z2340⟩,(R u119 Z3248 119)⟩,⟨⟨(R u74 Z607 74),Z4794,(R u74 Z607 74),(R u74 Z607 74)⟩,⟨(R u96 Z1600 96),Z5816,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2482 112),(R (R Z7138 u71 71) u99 99),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3488⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z5142,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨(R u54 Z1934 54),(R Z6298 u83 83),(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u119 Z2833 119),(R Z7495 u83 83),(R u119 Z2833 119),(R u119 Z2833 119)⟩,Z3715⟩,⟨⟨(R u96 Z1242 96),Z5308,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u98 Z2176 98),Z6532,(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨Z3048,Z7709,Z3048,Z3048⟩,Z3883⟩⟩,⟨⟨⟨Z303,Z4607,Z303,Z303⟩,⟨Z1482,Z5711,Z1482,Z1482⟩,⟨(R u48 Z2363 48),Z7009,(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3319⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z4903,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u96 Z1646 96),Z5869,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u113 Z2557 113),(R Z7170 u71 71),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3540⟩,⟨⟨(R u4 Z1005 4),Z5186,(R u4 Z1005 4),(R u4 Z1005 4)⟩,⟨(R u119 Z2006 119),Z6348,(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨(R u113 Z2928 113),Z7539,(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z3774⟩,⟨⟨(R (R Z1306 u73 73) u81 81),Z5370,(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨(R u75 Z2225 75),Z6620,(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨Z3101,(R Z7780 u99 99),Z3101,Z3101⟩,Z4025⟩⟩,⟨⟨⟨(R u4 Z360 4),Z4701,(R u4 Z360 4),(R u4 Z360 4)⟩,⟨(R u85 Z1512 85),Z5744,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨(R u48 Z2405 48),(R (R Z7073 u71 71) u99 99),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3352⟩,⟨⟨Z738,Z5028,Z738,Z738⟩,⟨(R u98 Z1749 98),(R Z6068 u99 99),(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨Z2670,(R Z7417 u83 83),Z2670,Z2670⟩,Z3595⟩,⟨⟨Z1095,Z5238,Z1095,Z1095⟩,⟨(R u112 Z2067 112),Z6380,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z7580 u83 83),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z3842⟩,⟨⟨(R u74 Z1343 74),Z5414,(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨(R u112 Z2273 112),Z6704,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R Z3130 u57 57),Z7817,(R Z3130 u57 57),(R Z3130 u57 57)⟩,Z4155⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29144 ok29144)
