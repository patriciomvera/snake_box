import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s16307 : Store4 := (node (node (node (node (node (node (lf 122889) (lf 90165456814116) (lf 122889) (lf 122889)) (lf 12819292335) (lf 17114734831) (lf 9371720694350722990108)) (node (node (lf 972878685320454280) (lf 1044946171204288562) (lf 972878685320454280) (lf 972878685320454280)) (lf 181425459019851) (lf 9445872513899808129212) (lf 9298239963929923944478)) (node (lf 128105521160359) (lf 6107603027) (lf 3359031) (lf 1126027460996972648)) (node (lf 1499191) (lf 17114587351) (lf 3375485) (lf 1125977980355887118))) (node (node (node (lf 900812294652559497) (lf 91264968376358) (lf 900812294652559497) (lf 900812294652559497)) (lf 1564833) (lf 9445818464107210014928) (lf 9371783744745506291740)) (node (node (lf 120957017759884) (lf 1126007667170099268) (lf 120957017759884) (lf 120957017759884)) (lf 121509793849485) (lf 3187075) (lf 9298140900131284402234)) (node (lf 1417261) (lf 8120901657) (lf 3342661) (lf 891787497708011528)) (node (lf 12416639129) (lf 1777825) (lf 9371648630159615164432) (lf 111055640870932))) (node (node (node (lf 43433863553039) (lf 107756703334442) (lf 43433863553039) (lf 43433863553039)) (lf 14228750533) (lf 17114800311) (lf 9371720695450234617886)) (node (node (lf 270353) (lf 1126029657402867794) (lf 270353) (lf 270353)) (lf 61028197523471) (lf 3473689) (lf 111061479538708)) (node (lf 25841409253391) (lf 67626072694811) (lf 3318163) (lf 1062924286098554888)) (node (lf 94905178124558541550665754) (lf 1117024664621220008) (lf 9371927853336512643088) (lf 91262820859930))) (node (node (node (lf 7674638256168252850312) (lf 137447141425194) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 110514274869385) (lf 69827377979451) (lf 8043618172535514284062)) (node (lf 100617059377319) (lf 8781650092566125297806) (lf 3227941) (lf 137449758998554)) (node (lf 7583703057) (lf 8389369885) (lf 3309935) (lf 1062926485121810444)) (node (lf 12685058221) (lf 16175177933) (lf 7379409283991684235292) (lf 1044943972181000218)))) (node (node (node (node (lf 581647) (lf 1125990074983792676) (lf 581647) (lf 581647)) (lf 17114325167) (lf 140203907735727) (lf 6862999529118679597084)) (node (node (lf 50031738740763) (lf 127550328815666) (lf 50031738740763) (lf 50031738740763)) (lf 44535388921925) (lf 115457138711704186097745982) (lf 8043618180232095678508)) (node (lf 101716168319113) (lf 48933972254741) (lf 3375425) (lf 630578720125583368)) (node (lf 12819292327) (lf 778333) (lf 3473789) (lf 1044913185855520782))) (node (node (node (lf 42334217707533) (lf 91264968441894) (lf 42334217707533) (lf 42334217707533)) (lf 1515697) (lf 1007699) (lf 8043735265026314502172)) (node (node (lf 52228882915343) (lf 1062958370959016006) (lf 52228882915343) (lf 52228882915343)) (lf 121509793800333) (lf 3449251) (lf 88520216551438)) (node (lf 59926403915789) (lf 14564368585) (lf 3260747) (lf 909801896485994504)) (node (lf 16711622825) (lf 66528037642313) (lf 8855148803294062952464) (lf 137447141163028))) (node (node (node (lf 113260302041231) (lf 127550328553514) (lf 113260302041231) (lf 113260302041231)) (lf 5839118407) (lf 17047683254) (lf 9150368773764572102686)) (node (lf 1319057) (lf 114912858267791) (lf 3293467) (lf 10804871194)) (node (lf 97318524477583) (lf 122060556427466) (lf 3490145) (lf 76971317084172)) (node (lf 16778772667) (lf 2056431) (lf 8043483061248158040088) (lf 5503270938))) (node (node (node (lf 46732801155093) (lf 107757643006002) (lf 46732801155093) (lf 46732801155093)) (lf 128107132035269) (lf 69827243499579) (lf 9371783745845017919518)) (node (lf 12215238823) (lf 5436448785) (lf 3457321) (lf 127554154201130)) (node (lf 16174686383) (lf 14832803997) (lf 3482023) (lf 747675606824828942)) (node (lf 16980091053) (lf 139104396091565) (lf 7895918118056491204636) (lf 129749620506650)))) (node (node (node (node (lf 22541666230281) (lf 891802891676336164) (lf 22541666230281) (lf 22541666230281)) (lf 499761) (lf 140203773255855) (lf 7379535384781250838556)) (node (node (lf 15944730714125) (lf 1071986461069115442) (lf 15944730714125) (lf 15944730714125)) (lf 59928551710733) (lf 1056895) (lf 8043618184630142189620)) (node (lf 8560118009301034123428) (lf 14564384967) (lf 3506497) (lf 74772293779464)) (node (lf 3825655833) (lf 1056857) (lf 3383707) (lf 3355656212))) (node (node (node (lf 112160656195725) (lf 1125991174495420454) (lf 112160656195725) (lf 112160656195725)) (lf 1613893) (lf 16980582581) (lf 9298140883638609985564)) (node (node (lf 10551960982613844549646) (lf 1044946171204354122) (lf 10551960982613844549646) (lf 10551960982613844549646)) (lf 8117504253868195217548) (lf 3293453) (lf 88519813054472)) (node (lf 130304007577765) (lf 51133398278219) (lf 3490125) (lf 1071931485487251464)) (node (lf 33539064422427) (lf 136905372803273) (lf 7527046280379342618640) (lf 1071965570347876372))) (node (node (node (lf 26939175854089) (lf 107757643005994) (lf 26939175854089) (lf 26939175854089)) (lf 14362984647) (lf 1693423836756377656) (lf 8043591150937750011934)) (node (lf 160532187676709) (lf 113813078204559) (lf 3490077) (lf 107762944606234)) (node (lf 131403384938639) (lf 6241869909) (lf 3211625) (lf 76971317215244)) (node (lf 8389107771) (lf 68727060930637) (lf 6862963498122637312024) (lf 111055640870938))) (node (node (node (lf 1499295) (lf 1126007667169984562) (lf 1499295) (lf 1499295)) (lf 128107132035209) (lf 2072701) (lf 8855364983772758523934)) (node (lf 89464347826477860678565896) (lf 14027448521) (lf 3260715) (lf 10805198898)) (node (lf 16174686377) (lf 8523604059) (lf 3408249) (lf 78070828843022)) (node (lf 8523341883) (lf 1957999) (lf 9297870667660967264284) (lf 747687701452734500)))) (node (node (node (node (lf 92369178460297) (lf 1062939679261343780) (lf 92369178460297) (lf 92369178460297)) (lf 96718788214909369626001440) (lf 62129856946225) (lf 8043618171436002656284)) (node (node (lf 51129237069837) (lf 909834882371895364) (lf 51129237069837) (lf 51129237069837)) (lf 114912724082885) (lf 2105599) (lf 8043708259921224646714)) (node (lf 1342104577880981547) (lf 1761479) (lf 3195205) (lf 738665111182671880)) (node (lf 8120639529) (lf 1827025) (lf 3539327) (lf 91264968343572))) (node (node (node (lf 1171471) (lf 1044926379995054118) (lf 1171471) (lf 1171471)) (lf 117111747322053) (lf 16913465524) (lf 6641602572536254922782)) (node (node (lf 1318945) (lf 1062977062656868434) (lf 1318945) (lf 1318945)) (lf 61028197556295) (lf 3490065) (lf 88520081621004)) (node (lf 1062952877965025444) (lf 52232909840411) (lf 3391829) (lf 891787498513547272)) (node (lf 32439015923739) (lf 136355549880520) (lf 8043618164838932889616) (lf 137447141425172))) (node (node (node (lf 82209907429036952849055752) (lf 111056177938474) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 57729259970569) (lf 16712016089) (lf 7527109338470707314718)) (node (lf 12081004709) (lf 131405532684431) (lf 3490079) (lf 17247649818)) (node (lf 3288719401) (lf 8389369941) (lf 3309933) (lf 1062926485121548300)) (node (lf 4094009373) (lf 1639378441600868428) (lf 6346391615862070296604) (lf 130849266090010))) (node (node (node (lf 48929945329673) (lf 1062958370958917682) (lf 48929945329673) (lf 48929945329673)) (lf 8560262142083443753096) (lf 14020102025499227422780) (lf 8855419026968287068190)) (node (lf 128104447402149) (lf 16174948557) (lf 3457325) (lf 111061479604298)) (node (lf 29140480991253) (lf 6375989279) (lf 3506553) (lf 78070828908558)) (node (lf 8523341871) (lf 1648386740367253550) (lf 6862963500321660567580) (lf 90165456748580))))) (node (node (node (node (node (lf 319497) (lf 1044925280483164196) (lf 319497) (lf 319497)) (lf 12819292319) (lf 16175194319) (lf 6715398554930970476572)) (node (node (lf 32437673631771) (lf 1062960569982206002) (lf 32437673631771) (lf 32437673631771)) (lf 14698537163) (lf 2089087) (lf 9372080983420424912926)) (node (lf 128104447402121) (lf 1522266157846528083) (lf 3359035) (lf 1126029660020228204)) (node (lf 1396149973103861810) (lf 17114587343) (lf 3391869) (lf 882783597793673230))) (node (node (node (lf 1155085) (lf 882796790993535014) (lf 1155085) (lf 1155085)) (lf 1548473) (lf 9445818464107209818288) (lf 8043681221830785957916)) (node (node (lf 120958896832669) (lf 909835981883523142) (lf 120958896832669) (lf 120958896832669)) (lf 114912724033677) (lf 3252619) (lf 9371927876426256826426)) (node (lf 24741897609229) (lf 14564384981) (lf 3162443) (lf 74772293959688)) (node (lf 12416622761) (lf 1712289) (lf 6862900443329807499280) (lf 127550328553492))) (node (node (node (lf 113811198713999) (lf 108856349179946) (lf 113811198713999) (lf 113811198713999)) (lf 1630279) (lf 16711868599) (lf 6641611579735509680158)) (node (node (lf 1319071) (lf 1126030756914511954) (lf 1319071) (lf 1319071)) (lf 61029271330831) (lf 3490073) (lf 137449758998548)) (node (lf 61026049810471) (lf 67626072629275) (lf 3375457) (lf 1071931485487513608)) (node (lf 12752224443) (lf 1958125) (lf 9372080975723843518480) (lf 91264968343578))) (node (node (node (lf 7674638256168252833928) (lf 1126029657402867754) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 128107132035271) (lf 68727731871803) (lf 8855274911780210950174)) (node (lf 100067236446375) (lf 8781650092566125265038) (lf 3260709) (lf 141298384650278)) (node (lf 11879702701) (lf 14832853205) (lf 3342703) (lf 1125976880844521484)) (node (lf 12685058205) (lf 16175177901) (lf 7526983236581629083676) (lf 1126008766681628698)))) (node (node (node (node (lf 581671) (lf 882795692421578788) (lf 581671) (lf 581671)) (lf 17114325151) (lf 132507191861423) (lf 8043591149838238384156)) (node (node (lf 1270046982769180699) (lf 129749620506674) (lf 1270046982769180699) (lf 1270046982769180699)) (lf 51132458688581) (lf 17114816751) (lf 8043699245025388494892)) (node (lf 128105521160357) (lf 12544200349672429731860) (lf 3408193) (lf 639585917232857096)) (node (lf 12819292327) (lf 778321) (lf 3506557) (lf 1062927584633438222))) (node (node (node (lf 42334217805837) (lf 1044926379994791974) (lf 42334217805837) (lf 42334217805837)) (lf 1515681) (lf 1007667) (lf 8043744272225569259548)) (node (node (lf 52231030431771) (lf 1071965570347974726) (lf 52231030431771) (lf 52231030431771)) (lf 130305886822541) (lf 3482023) (lf 10805583892)) (node (lf 90673421238059478307651596) (lf 14564368537) (lf 3293515) (lf 74772294025224)) (node (lf 1531963) (lf 66528037642281) (lf 9297870661063897497616) (lf 107757643005972))) (node (node (node (lf 113261375783055) (lf 129749620244522) (lf 113261375783055) (lf 113261375783055)) (lf 118211393167559) (lf 16644751542) (lf 9297942726354516951070)) (node (lf 1351717) (lf 131405666967695) (lf 3375389) (lf 3355713562)) (node (lf 131403519221927) (lf 137453853442267) (lf 3514795) (lf 738667310205927436)) (node (lf 4094124085) (lf 1958091) (lf 6420178589958019465240) (lf 129749620178970))) (node (node (node (lf 1499289) (lf 1044942872669356082) (lf 1499289) (lf 1499289)) (lf 114912455598217) (lf 8255135803) (lf 8043681222930297585694)) (node (lf 1384489) (lf 5436416017) (lf 3162411) (lf 129753177489450)) (node (lf 11879686289) (lf 14832738461) (lf 3506545) (lf 747675608972312590)) (node (lf 4228341815) (lf 132507057627309) (lf 8043492070646436053020) (lf 130849266352154)))) (node (node (node (node (lf 40133852274697) (lf 9224263839749136498724) (lf 40133852274697) (lf 40133852274697)) (lf 466993) (lf 1974385) (lf 7527109337371195686940)) (node (node (lf 33537051025429) (lf 1126029657402867762) (lf 33537051025429) (lf 33537051025429)) (lf 59928551661581) (lf 1056893) (lf 8043618185729653817398)) (node (lf 8560118009301034123400) (lf 14564384967) (lf 3522881) (lf 74770146344968)) (node (lf 3825639465) (lf 729121) (lf 3408255) (lf 5503139860))) (node (node (node (lf 112161729937549) (lf 882796791933206566) (lf 112161729937549) (lf 112161729937549)) (lf 178125984563269) (lf 16711852213) (lf 9371927859933582409756)) (node (node (lf 12819095695) (lf 1062960569982271562) (lf 12819095695) (lf 12819095695)) (lf 8707854109071898132620) (lf 3326221) (lf 1125988426656464904)) (node (lf 103915460010125) (lf 51133398212635) (lf 3457359) (lf 1125974681821003784)) (node (lf 67624059232283) (lf 136905372803241) (lf 8043555114444149587984) (lf 111056177938452))) (node (node (node (lf 26939175837705) (lf 108857154650154) (lf 26939175837705) (lf 26939175837705)) (lf 1646665) (lf 13872528070709319761976) (lf 6863008537417445982238)) (node (lf 99517413531813) (lf 122609439694991) (lf 3359007) (lf 108862456250394)) (node (lf 855780697969049742) (lf 6241869901) (lf 3309929) (lf 882782497342373900)) (node (lf 4094074925) (lf 68727060930605) (lf 7527046284777389129752) (lf 5503336474))) (node (node (node (lf 1761439) (lf 909835981346619442) (lf 1761439) (lf 1761439)) (lf 8560262142083443769540) (lf 68727732019293) (lf 9298086841542593069086)) (node (lf 97318121824421) (lf 16174948559) (lf 3309867) (lf 127554154201138)) (node (lf 3959857203) (lf 6376087583) (lf 3424633) (lf 882783596854001678)) (node (lf 4228309023) (lf 69826572574799) (lf 9371657643955939688476) (lf 747687703600218148)))) (node (node (node (node (lf 109961364504713) (lf 1071946878650302500) (lf 109961364504713) (lf 109961364504713)) (lf 1564861) (lf 111225898279995991998988336) (lf 8855274910680699322396)) (node (node (lf 85837127663781805736280084) (lf 1044942872669470788) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 114912724082829) (lf 2105597) (lf 8043735281518988918842)) (node (lf 163830319906859) (lf 5973401625) (lf 3227973) (lf 747672308289945608)) (node (lf 8120639513) (lf 1826977) (lf 5829873768000938803216) (lf 3355787284))) (node (node (node (lf 2080514063) (lf 1062940778772971558) (lf 2080514063) (lf 2080514063)) (lf 116561924391109) (lf 16644735156) (lf 6862963501421172195358)) (node (node (lf 270367) (lf 1071984262045827154) (lf 270367) (lf 270367)) (lf 43435743043599) (lf 3522833) (lf 88520215707662)) (node (lf 1062952877965025420) (lf 67626341195803) (lf 3359067) (lf 8707754990291166740488)) (node (lf 67623924949035) (lf 136355549880488) (lf 9297996761853464100880) (lf 90163309215770))) (node (node (node (lf 79724190736521) (lf 127550328815658) (lf 79724190736521) (lf 79724190736521)) (lf 114912455614661) (lf 2056315) (lf 7600896314765679738910)) (node (lf 1368103) (lf 131406606491791) (lf 3522847) (lf 127554154201114)) (node (lf 3288719377) (lf 6241820701) (lf 3162479) (lf 1125976880844259340)) (node (lf 8389107757) (lf 1639378441600868396) (lf 6420178592157042720796) (lf 137447141163034))) (node (node (node (lf 10330573028833030774804) (lf 1071965570347876402) (lf 10330573028833030774804) (lf 10330573028833030774804)) (lf 1663051) (lf 114852675792889672121417788) (lf 9150566932148176764958)) (node (lf 97318121824393) (lf 14027432081) (lf 3506477) (lf 1044946175029739594)) (node (lf 11363464596172608667668) (lf 8523603999) (lf 3539321) (lf 1044913185855258638)) (node (lf 8523341855) (lf 1648379043718479918) (lf 7527046286976412385308) (lf 882795691481907236))))) (node (node (node (node (node (lf 581641) (lf 1062939679261081636) (lf 581641) (lf 581641)) (lf 17114325175) (lf 16175194287) (lf 6862972507520915324956)) (node (node (lf 50029859676187) (lf 1071967769371164722) (lf 50029859676187) (lf 50029859676187)) (lf 119860593524939) (lf 14093889002893577404478) (lf 8043618178033072422952)) (node (lf 97318121808009) (lf 1744981) (lf 3391803) (lf 1126030759531855982)) (node (lf 12416639143) (lf 14966972575) (lf 3416479) (lf 891790797048430606))) (node (node (node (lf 24740957921293) (lf 891803990382493734) (lf 24740957921293) (lf 24740957921293)) (lf 1548465) (lf 9445818464106941382832) (lf 8043699236229295472668)) (node (node (lf 990895282853224588) (lf 8560199086184591867974) (lf 990895282853224588) (lf 990895282853224588)) (lf 130306155323533) (lf 3350935) (lf 9372026955618059157562)) (node (lf 59926403964965) (lf 14564384969) (lf 3195211) (lf 882780298319118344)) (node (lf 12416622745) (lf 9445732885817342951584) (lf 7526983229984559317008) (lf 129749620244500))) (node (node (node (lf 113811198828687) (lf 111055640870954) (lf 113811198828687) (lf 113811198828687)) (lf 5302198343) (lf 17114521783) (lf 6862972508620426952734)) (node (lf 1319069) (lf 100948774286038799349235726) (lf 3522841) (lf 90170758299674)) (node (lf 61026049810447) (lf 104576584825608357357961242) (lf 3408225) (lf 1125974681821265928)) (node (lf 137451705696443) (lf 2056429) (lf 5829873772398985314328) (lf 3355787290))) (node (node (node (lf 29139004497941) (lf 891820483057057842) (lf 29139004497941) (lf 29139004497941)) (lf 119310502125705) (lf 8523833435) (lf 9150422816960100646942)) (node (lf 11678318759) (lf 8781650092016033906830) (lf 3309861) (lf 141298384912422)) (node (lf 11879702697) (lf 14832853197) (lf 3408241) (lf 738668407570071566)) (node (lf 16980091061) (lf 16980484269) (lf 7600770212876601507868) (lf 111056177938458)))) (node (node (node (node (lf 1122313) (lf 8781532974780047196196) (lf 1122313) (lf 1122313)) (lf 516153) (lf 17114718415) (lf 6863008536317934354460)) (node (node (lf 1270064576834273307) (lf 130849266352178) (lf 1270064576834273307) (lf 1270064576834273307)) (lf 59928551710789) (lf 17114816703) (lf 9298077842039919706156)) (node (lf 128104447385737) (lf 14564368581) (lf 3440961) (lf 639585919380340744)) (node (lf 1564855) (lf 761945) (lf 3539325) (lf 1071934784022396942))) (node (node (node (lf 1207006484530167821) (lf 1062940778772709414) (lf 1207006484530167821) (lf 1207006484530167821)) (lf 1450145) (lf 679987) (lf 8855419025868775440412)) (node (node (lf 10551960982613844549658) (lf 1126008766681727046) (lf 10551960982613844549658) (lf 10551960982613844549658)) (lf 130306960629901) (lf 3514795) (lf 10805583898)) (node (lf 90673421238059478307602444) (lf 16711885001) (lf 3342667) (lf 1044909887320375304)) (node (lf 33539064487979) (lf 1621361844068098088) (lf 9371657637358869921808) (lf 108857154650132))) (node (node (node (lf 927837191354318991) (lf 130849266090026) (lf 927837191354318991) (lf 927837191354318991)) (lf 13826064583) (lf 17047404726) (lf 9371729702649489375262)) (node (lf 160531650773029) (lf 122609439695047) (lf 3391773) (lf 10804936730)) (node (lf 105015105872015) (lf 137453719216330) (lf 3539297) (lf 747674507313201164)) (node (lf 4094124077) (lf 2056395) (lf 6862900447727854010392) (lf 107756703334426))) (node (node (node (lf 1761433) (lf 1062957271447273522) (lf 1761433) (lf 1761433)) (lf 119310502109321) (lf 17114833147) (lf 8043699237328807100446)) (node (lf 57727112241189) (lf 7583965201) (lf 3195179) (lf 130852689133610)) (node (lf 16174686381) (lf 6376087639) (lf 3252619) (lf 78068681359374)) (node (lf 4228341807) (lf 139104127393965) (lf 8855148809891132719132) (lf 137447141425178)))) (node (node (node (node (lf 110512261177481) (lf 909817290185850916) (lf 110512261177481) (lf 110512261177481)) (lf 1056825) (lf 62129856946281) (lf 7600896313666168111132)) (node (node (lf 51129237069845) (lf 1126030756914511922) (lf 51129237069845) (lf 51129237069845)) (lf 100344827939109294114947084) (lf 1056889) (lf 8043681238323460374586)) (node (lf 8560118009301034107016) (lf 14967038151) (lf 3547567) (lf 74772293828616)) (node (lf 3825639449) (lf 106390194915959185433296928) (lf 3441023) (lf 90163309215764))) (node (node (node (lf 918828892453732493) (lf 891803991187963942) (lf 918828892453732493) (lf 918828892453732493)) (lf 178126521434181) (lf 16980287669) (lf 6862945487022662680606)) (node (node (lf 14966579343) (lf 1071967769371230282) (lf 14966579343) (lf 14966579343)) (lf 8707854109071898083468) (lf 3440913) (lf 725157614727577612)) (node (lf 130304812884133) (lf 67626206978075) (lf 3227987) (lf 882780299258789896)) (node (lf 34638576050203) (lf 132506789159081) (lf 9297933711458680799248) (lf 127550328815636))) (node (node (node (lf 82209907429036952849072140) (lf 1044943972181000234) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 57729259987013) (lf 13872528070709319761976) (lf 8043600158137004769310)) (node (lf 11544101029) (lf 131405532717199) (lf 3408159) (lf 111061479538714)) (node (lf 1071961176731410598) (lf 8389369947) (lf 3178861) (lf 891789696731332620)) (node (lf 4094074909) (lf 62129722466349) (lf 8043555118842196099096) (lf 127550328553498))) (node (node (node (lf 1761463) (lf 108857154650162) (lf 1761463) (lf 1761463)) (lf 7969930299079227113608) (lf 14020102025499227553884) (lf 8043735266125826129950)) (node (lf 101716168335525) (lf 14027448465) (lf 3326251) (lf 141300532396102)) (node (lf 1378133375436881971) (lf 8523604055) (lf 3449251) (lf 891790796242960398)) (node (lf 8523341879) (lf 69826572574767) (lf 6862945485923151052828) (lf 90163309264932)))) (node (node (node (node (lf 109962438246537) (lf 1125990074984054820) (lf 109962438246537) (lf 109962438246537)) (lf 1564857) (lf 111225898279995991730552880) (lf 9150422815860589019164)) (node (node (lf 85837127663781805736280076) (lf 1062957271447388228) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 121509793849541) (lf 2105593) (lf 8855419042361449857082)) (node (lf 163831125213227) (lf 5973385241) (lf 3260741) (lf 747672310437429256)) (node (lf 12416639157) (lf 1810641) (lf 6862891436130552741904) (lf 5503270932))) (node (node (node (lf 25840603766799) (lf 1071947978161930278) (lf 25840603766799) (lf 25840603766799)) (lf 13691846853) (lf 16913170612) (lf 8043555122140730982430)) (node (node (lf 270365) (lf 1126027458379579474) (lf 270365) (lf 270365)) (lf 52232104534031) (lf 3408153) (lf 1125988427059118094)) (node (lf 8707709976289488437388) (lf 67626072694859) (lf 3391835) (lf 909801897023062024)) (node (lf 67623924949019) (lf 131957033337000) (lf 9371783738148436525072) (lf 891802890870751258))) (node (node (node (lf 114908697059469) (lf 129749620506666) (lf 114908697059469) (lf 114908697059469)) (lf 119310502125765) (lf 8523849851) (lf 7822257243650597011486)) (node (lf 3691323431) (lf 8781650092566125297862) (lf 3178789) (lf 129753177489434)) (node (lf 3288702993) (lf 8389369933) (lf 3211631) (lf 891789697536802828)) (node (lf 8389107741) (lf 1639371844329504812) (lf 6641539521041959993372) (lf 107757643005978))) (node (node (node (lf 10330573028833030774792) (lf 1126008766681628722) (lf 10330573028833030774792) (lf 10330573028833030774792)) (lf 181424653697099) (lf 14020102025498287898684) (lf 9298140884738121613342)) (node (lf 128104984289447) (lf 16174948553) (lf 3277107) (lf 129751030005842)) (node (lf 12416622757) (lf 14967070935) (lf 3187075) (lf 1062927584633176078)) (node (lf 12819325111) (lf 13503584177088541343790) (lf 8043555121041219354652) (lf 891802890870865956))))) (node (node (node (node (node (lf 319503) (lf 1071946878650040356) (lf 319503) (lf 319503)) (lf 12819226783) (lf 140203907735759) (lf 8043564128240474112028)) (node (node (lf 50031738724379) (lf 1126010965704917042) (lf 50031738724379) (lf 50031738724379)) (lf 1679437) (lf 14093889002893577273406) (lf 7527109346167288709164)) (node (lf 128104984289445) (lf 46734814781461) (lf 3350935) (lf 630578717978099720)) (node (lf 12416639143) (lf 17114587295) (lf 3441021) (lf 909805195557945358))) (node (node (node (lf 42333143965709) (lf 909818389160411174) (lf 42333143965709) (lf 42333143965709)) (lf 1548449) (lf 9445818463007429755056) (lf 8043708243428550230044)) (node (node (lf 34636696870927) (lf 1044943972181098566) (lf 34636696870927) (lf 34636696870927)) (lf 130306960629957) (lf 3416479) (lf 88520082333708)) (node (lf 59926403964941) (lf 16711885015) (lf 3244363) (lf 891787497708077064)) (node (lf 12416524441) (lf 1908841) (lf 8043492064049366286352) (lf 130849266090004))) (node (node (node (lf 95668115996815) (lf 5503336490) (lf 95668115996815) (lf 95668115996815)) (lf 5839069255) (lf 17047683286) (lf 8043564129339985739806)) (node (lf 1319065) (lf 114912858300615) (lf 3277083) (lf 91270269943834)) (node (lf 61026049777679) (lf 104576584825608357357895706) (lf 3440993) (lf 76971317035020)) (node (lf 16778756283) (lf 1941707) (lf 6862891440528599253016) (lf 108856349114394))) (node (node (node (lf 46731190542357) (lf 909834881834975282) (lf 46731190542357) (lf 46731190542357)) (lf 128106595147913) (lf 8523833403) (lf 9297996769550045495326)) (node (lf 12215189671) (lf 5436465169) (lf 3326245) (lf 1125991177113255974)) (node (lf 11879702673) (lf 14832804045) (lf 3457393) (lf 738668409717555214)) (node (lf 12684992669) (lf 139104396091597) (lf 7822131141761518780444) (lf 127550328815642)))) (node (node (node (node (lf 1677860873) (lf 9224254832549881741348) (lf 1677860873) (lf 1677860873)) (lf 516145) (lf 17114718383) (lf 8043600157037493141532)) (node (node (lf 1286173) (lf 137447141425202) (lf 1286173) (lf 1286173)) (lf 42336231399437) (lf 9445881521099197104318) (lf 8043618181331607306286)) (node (lf 6789194545579406164104) (lf 14832804037) (lf 3473729) (lf 74770146295816)) (node (lf 1499303) (lf 761937) (lf 3359103) (lf 1125977980356149262))) (node (node (node (lf 94568470151309) (lf 1071947978161668134) (lf 94568470151309) (lf 94568470151309)) (lf 9445588753034933305504) (lf 16980582613) (lf 9150566931048665137180)) (node (node (lf 86441664369572614550798350) (lf 8781713137456840015942) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 8707854109071898132676) (lf 3547567) (lf 137449759055994)) (node (lf 97318390243469) (lf 14564270233) (lf 3457357) (lf 1062924286098292744)) (node (lf 33539064487963) (lf 1621357445551554600) (lf 6862963493724590800912) (lf 1044943972181000212))) (node (node (node (lf 113261375897743) (lf 137447141163050) (lf 113261375897743) (lf 113261375897743)) (lf 14362935495) (lf 2039929) (lf 6862999530218191224862)) (node (lf 160532187643941) (lf 131405532717255) (lf 3473693) (lf 8657453082)) (node (lf 131404458746023) (lf 137453853434058) (lf 3178857) (lf 747674509460684812)) (node (lf 4094124061) (lf 1941613) (lf 8043492068447412797464) (lf 108856349179930))) (node (node (node (lf 14429905049) (lf 1071964470836232242) (lf 14429905049) (lf 14429905049)) (lf 128106595131529) (lf 1144052860663316666) (lf 8043708244528061857822)) (node (lf 57727112224777) (lf 14027448525) (lf 3244331) (lf 141300532297778)) (node (lf 11879653521) (lf 6376087631) (lf 3375481) (lf 891790796242894862)) (node (lf 4228341791) (lf 1135039063399170220) (lf 9150296715071022415900) (lf 1126029657402867738)))) (node (node (node (node (lf 110512261243017) (lf 1044925280483426340) (lf 110512261243017) (lf 110512261243017)) (lf 1056817) (lf 62129856946257) (lf 7822257242551085383708)) (node (node (lf 33537051025421) (lf 891820483862380612) (lf 33537051025421) (lf 33537051025421)) (lf 100344827939109294114897932) (lf 1056881) (lf 8043699252721969889338)) (node (lf 32438747504683) (lf 14967038151) (lf 3178821) (lf 738665109035188232)) (node (lf 3825541145) (lf 1827037) (lf 3506559) (lf 91262820859924))) (node (node (node (lf 112161730035853) (lf 909818389697478694) (lf 112161730035853) (lf 112161730035853)) (lf 178126521466949) (lf 16913465556) (lf 8043537107742221467678)) (node (node (lf 999903581619609742) (lf 1126010965704982602) (lf 999903581619609742) (lf 999903581619609742)) (lf 1695823) (lf 3457297) (lf 88520081489932)) (node (lf 130303739076749) (lf 52232909905947) (lf 3277139) (lf 8560172030501967134728)) (node (lf 67624193450011) (lf 136904835670185) (lf 9371720687753653223440) (lf 129749620506644))) (node (node (node (lf 82209907429036952849072136) (lf 1126008766681628714) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 40136939708425) (lf 2040041) (lf 7379535385880762466334)) (node (lf 12080971941) (lf 122609439662223) (lf 3473695) (lf 10805198874)) (node (lf 1071961176731410574) (lf 6241869853) (lf 3244397) (lf 76971317280780)) (node (lf 8389107765) (lf 68726792233005) (lf 8043618169236979400728) (lf 129749620244506))) (node (node (node (lf 117659959279768) (lf 1044943972181000242) (lf 117659959279768) (lf 117659959279768)) (lf 8560262142083443769480) (lf 14020102025499227553852) (lf 8043744273325080887326)) (node (lf 92919941079177) (lf 14027432137) (lf 3391789) (lf 1126008769299300422)) (node (lf 1482805) (lf 6376054815) (lf 3473785) (lf 909805195020877838)) (node (lf 4228243487) (lf 1648386740367253582) (lf 8043537106642709839900) (lf 882795691481841700)))) (node (node (node (node (lf 109962438312073) (lf 91262820892710) (lf 109962438312073) (lf 109962438312073)) (lf 1564849) (lf 111225898279994892218925104) (lf 9297996768450533867548)) (node (node (lf 85837127663781805736230924) (lf 1071964470836346948) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 112713566560397) (lf 2105585) (lf 9150566947541339553850)) (node (lf 163831125229611) (lf 5973286937) (lf 3293509) (lf 74770146476040)) (node (lf 12416639145) (lf 1810593) (lf 8043483056850111528976) (lf 108856349179924))) (node (node (node (lf 43432789811215) (lf 1125991174495682598) (lf 43432789811215) (lf 43432789811215)) (lf 14228717765) (lf 17114800343) (lf 9297933719155262193694)) (node (node (lf 270361) (lf 1071986461069115474) (lf 270361) (lf 270361)) (lf 61028197556239) (lf 3424537) (lf 10804740116)) (node (lf 1433647) (lf 50033349713947) (lf 3539291) (lf 1044909887320637448)) (node (lf 67623924883483) (lf 136355079848104) (lf 8855419019271705673744) (lf 90165456699418))) (node (node (node (lf 7674638256168252850316) (lf 130849266352170) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 128106595147973) (lf 69827377979483) (lf 7896044219945569435678)) (node (lf 3691372583) (lf 8781587041621250719886) (lf 3195173) (lf 130852689133594)) (node (lf 3288670225) (lf 6241755165) (lf 3285391) (lf 8560181039900245147660)) (node (lf 12685107381) (lf 1639378441399271468) (lf 6862900449926877265948) (lf 108857154650138))) (node (node (node (lf 84628054252200188107194376) (lf 111056177938482) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 181425459003467) (lf 16980598973) (lf 9371927861033094037534)) (node (lf 101716168335497) (lf 14027399313) (lf 3424565) (lf 130852689133650)) (node (lf 12685058213) (lf 14967038159) (lf 3219847) (lf 1071934784022134798)) (node (lf 12819325103) (lf 1648386740299874350) (lf 9297933718055750565916) (lf 909817289648783396))))))
set_option maxRecDepth 524288 in
private def p16307 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x25de1bd81fb12091a5e1f983f5124118f6312866d01061a5a31dc12711b117662ec863d010e18ea4bac03f007a24824b9c05b003525c604e849b099f12ac267496f8d42020c318496d868606fc474496b8aaa148a4b4c52b09c9259e2a4851292cb12b42bc841e92c7117c33443d787ae046a4b0c5850a2113d627a856292bf163c242495d81ee007a069c0d30271149e293827c92b7094c4acc319049d255e07b80d49243248413e495589460472488c90d0a21237646e84f2893b244424e495381ee03924a8c18f01d1253e0b484228103081c05b4017802e069c040494d809e01244a5c16700c525260018738928f0ae413e44b3896614b24a2c47912872434285416d821a099c49a80d5049a05b449546e582421b9236cc1e102c608ba36bc6d90dae08ba49ec93d023525060018726927f05b4211493d8242035249dc2f3049924e607c80e491f323e423b457d84b215f249bc4ef04fd042e085817d82fa035a49ac10d04ce0ef2490c9210a5924ce2528562926309bc11f492f89c2231c08e492d84be08f22a0c2530a810406080818501cd24ae1798422925310541d7492789661482492c251049e0adc129892391b609f2490c4a50235247e0cd8508921f096c126490784be093247dc1450235136626c821891ef097c12746f5824a0342377c14102350f5609083d50dcb03ac06a43d5850e0f5411e8253075d18ce48980f702fe03940738201045d16460be80f501ad161648684788297052c07980e48aff0aa4120457d851a08ca2b8c1250ae115062a0824c846f0a3418382368ae303bc066456d896213ca2b4c24d04a608ca2afc0e901ce04fc07585578946046a2a8c4e509e615322a7c51b0a8e0f7a2a6c0cd023603ac09f80e48a97049c14883de8a830adc13e4507852209f2056c0bb015913460f88906894f124c25340bd817a1342244c4930ae1121e05e88f6864b124c1924453892a114a04ec0bd0139026e05e809a890b1244243447789221222228c4910909107e24a84508183124c23b40598182016202ac0c100a902fe24b841e80ff02fc03f407b817e01ea03ec0bf00f911e6249847888fb124c23e4475892611d223dc49308f5106e24b841a89b3152c26c44b38a0e12ca264c541099112c62a084b08a6715a4299452f8ad214ba27cc56909f114f62c2853c8a0b1614282453b8b2214ea263c55f098d151e2b685568a8b15fc2a845438afa153a1cac54d0729144e2a383948a2315141ca450f8a860e5210cc5110431127e2878218815f02ec05740578182015a058c0bb0161017e064805e893703043194499892e243a213c329084d0ac617b82b080c70324031406181920182050c0c50141109624f84248847127c2114421893e1082040c0c7010102de06180b6891f1264247448189361202284c219072a23ec28945038432070428185088a2b086428a85128dc70b6412842e580b600ca16fc2e507320b7a24ec6e5093a1264224818f0dc51b9600586f5085a1bba371c6e3085a1b922aec57f0ab9117622e86a0923b095411948ef91de047248ac03f0082191a479c3fb04fa136e2958560883b125c20e405f85fe017a052c0c5014912be0b5813a864b077423d4199864a0dfc17883a4815b02b41a284af09b5027e05e81d9004a027a078c19901e11a8e14f80308973152c25c463382c20bb402a44d186c22454268847c8c43098411e44d18b16152c26845838b0618cc31080890be5160e2c18669010a1a8a300c239056916de479841e8b43098400e4583810e020c33f4575837e0472015c5750b4200ac2db4575804e00a430044a783ba0d8423c84a70b0513a62b484e88a1b086403e850d097f15d425f491b8a1a086248cc0bf00fe016448bc4bf0aea12d2280c5910a01130e2a584c2922b077404f44b7872a12fc2ba8546895712ac25b44af895e14fa269c59109a5244e07b80d69223127424c8319088d11561ca84550a92151a484c26f047915ce48480ce897712bc25d44a984321434254857308a1159e2558566921f0584176841e8ae307741b0845508fa15c4486c5850b05242e11b852109ce0342484c4e50a3f150428f44c5895e13120edc1db03a207342ff41db8bf2076c30f442785ee109a483c49106a211a4482c395090e163c2a1490383c6028e06280a29203058c09d4427847209d2158c23906ce0ac21b2c49f084d0d8e1b183650481142e285821891ff10541fd48fd890e23e647c821891f712bc2a64549895215ca27bc58509ed14e62c28538895b12b42a483948a63152c29848f98a12163e2c8858e894f129c2b8845089ff15d427f48d984fa236408e453589de14d2281c5910a0523de24983610432027c28584cd8b0a133247ac497083a23ce10c85670ad2143a478c4eb0aab15f42aa48ef91b209fa250c11b09d612842aa83de91db12842aa83d891d7050408f44f5823e129625284f491d30a04293c8d9023d13be2b68526894713bc06684a309c1139e25284e691cf0a7c12048e5824a238e06888e189ba13aa29bc55f0a6d13762be84dc81bb03740ba44fd8abe13f246fc05b00952376295828091b7234411948d989e614ae2a0852a91af0a3413f48d5851a234e13f823711a3148c28bc57d0a2d233e11c82ae919b0ae41fd48cb82520a44048802c91930a3411b48c78ada13ba462c143023d) (q (ReplayFast.packedGroup 6 0x110c33b8375090a165c256843113bd06be0bd80830186060c06281af03d607c432a85830dd219f40618441094e19ea374c227073e11b42404405874608b42048422835f05ec04180c90186169c06283a3045a06bc0ae815b02c2176432384050cf106be0bd8083018606bc32889dd0192169c05c841f039e246c25f85150b1a1ba421a86eb0ce906be05c817b0106107c0e7891b097e277403281af00fd1bae033800f00fd1ba60bd81cf0106060c06189df0dcb11e433e46ab874608b41da83648c63004c175862f80fe13fe0488058883f030c24b84950cf2275c33d41af82f6030c04189dd0192003c2d3417b93ba08ac06480c30172031411685eb0b3e07bc20f8631035e10c4217860b0c52072c0ca8069063a1aac25485f713ae18b40b0891b097e13fc03f817b001a004c06589930c4512a6008815f136a01fa0d7c0c5083e18c406185eb03de27741d1822d0c5e066c19084a906ca18b437281cd039606bc2fe860b0dd217dc1d586f28dd3089c11680d28dcb0314064859f02c20c840cd8495017214542bd895c8c571bb437484150dd512a6062862f092a0e7c1138481018617ac0f780c90b3e02e41d1822d074e0f2422984230af618b40b08515039a072c2fe860b01a60eea20fc0c3018a17ac0f789dd03a212a4317819b0642107a228c32112b9107e24980c50192167c0c180c301720e8c20f83a708a615bc2bd858f0a2a05740ad81610bfa181c316893f08120fc42288582883f124c06280c90b3e02e41d1822d06ca107c31644a983a2124c23880c3018a17ac0f780c90b3e27740c180b9074608b419a846f0b061c0c25483650e0218b420a816108a2164c2cc890d0a2a11e40ca83590c16187621986288953060c06280c90b3e117435980130022188c1db85f688bb0324063845d076e006222ec0c9018e006a19dc02100221aca19ac0c3018e0cd20c1c0c3018e11740c18335888210fc03b418388ba0e7c113845b0902030c0628183066a022404384630be10cd622d839b0442123c06480c50aee0cd425480850b3a0bb4173861b080e185219ac1b30642066c1cf822708b61204280849306760cd4301c0b912c9171e06480c30b46058433145778186031433280850c39140606180c50dc912a606480c30b460bb41738663080e196a0d9c0c3018a031c2e380850b99060e22d839f044e120406480c301720e8c11680c703060d9425481b30cc216e435085d70d3e1a74249841d83ba066c1908161083a12ec2628515014e11ce24d809100f506ce06480c3017206cc0db89dd010619ec33e85a708e619e2254c0c90172031406386190c6218bc2cf85c90c5a06cc0db84738926066c190841f82c212a220ec57b083d060e22d839b04421174247839f044e120406180c5074e27640de81b3036e11cc0c183778c5e020c33d418393ba032405c80c5092a066c19084530ade15dc2bd85010ace14544f089db083a020c1bc83770b3e189c315818302b610442228602883b0fc406480c30b4e10740ad86790812191a4f0c3f10192030c4f080830b4e10741738679080e19ba4f0c3f1019203142cf841d05ce18b4203862688e706fc1cf822708b6120406180c513be18c423986ea93bf020c1b0867c93bb030c06280c70b9e020c2e449db892a11560cd832108a927661f880c9018602e406280c70cc216e435086190bae1a7c249836103360c8422985770af2159c20e869d080e1a641bc82e70959275e1d1822d07660d9222ec0c3018a11742c149d580ae12ac24f445d873e089c22d848113a6274422e44d9832202c626c80b093a7030c062846908c225f24e8c0c3018a117c372c6e50ccd273e36a86b705221b724e6c1230199272e0a283fa861b0c34187822e9393063c4cd48e391c604724e3c54509bd271612e823e877b097c1de49c387460e7c15789c18192031401849bf8192030c02449bd8192030c4ddc2d1009126e636982570d6126de22b8438936b12fc48d49b383ba11e225ac4530a9212d22b9c06700ca15ca4d8c457077d06860d080e6935f068c0ce80e6935b04dc06c49ab84ce093220ec16105da107248bc19b064201f448b8056935300f40fb80b0934f067c0b280e1022525760cd841e826704d409881c8825f04bc09981c8870f147c2a941998496066411e8367047d06960738201033a127202fc05f034a035a02fc01900be257215dc9a70417082c15f82c110e5082e44282bb10f502de1058387016d269e3bf877505721dda0ccc19906fe08fc191822e934b10541ee40a586d602924d1c3690149268606c81a301a9267e17e8424933b03dc4cb499b82a203a24ccc367045d265e06a81e101ad0e0e1c1848e932b095c1194993876e04520f4c1e90391264608180e4931f0a7412e822e931b032406380f70031262e06480c70031108617e842093130984310823f049e093415482ef06460dfc1174987851a09f24a2c05b05ca00c40f380a287270e341c8839308c207c44a2498586c2243426684f708f602740df812a880b0f8c202842293071b64211498183ca1b661e484808c670aac11e416b806e00c40b58060893b127436c43a5893a18ca0ccc49d033108be24e83a48393127411741c7838e086c0e4497f899e02724bec96f0cf91b96042861e8ae715cc11a43af875e1b941ee497b831e039a4bcc31904a1) (ReplayFast.packedGroup 6 0xea42f0824b0916111437b80e900161b9a053c09300ca021c04480c3018a0e8c1168423014e0dc41b78583080e1792053c09300ca022404380ab014e030c06283a3045a108c04b85f103a20d54249818301722582055c0c3018e03142e2831f0642178406985ee814f019406180930112021c06283a3045a108c04b85f103a2124c1f880c90b36031c2e2818301720e2c17382eb0bca1784055840b01a6160c2ed85ef03e2056c0cd88f880cb024c0c180c9018602e4062822707460e7c11681b3014e177c2d1817b00ca15dc0cd819707160bb417386630cb6108c055840b13060fc42c186450a0207e40ad81dd11f1065e06180a7012606cc06285df00ca15dc190817b06ae02e40cb858306e2075e256857912b9065e04981b300ca15dc190819b02f6030c06280a70bbe0d5c05c819712c9075626284bb0c5d065e04980c3014e0ce419b836f0cb610341cd822101e3123c1e686f881570e8c1168407084501960bd80c3014e024c06280f100ca02ac1b683710cbe10fc2c1417b8186029c0c180c50922124c357858308da199a032c0c3014e03142ef809303660c7418d831f0cba197c32b843f0b06034c2e3817b0866110c217864f0ca614040eb8065032a07d4243417b818603242d180c50bbe0e8c1cf8023004e180432c40d3874608b406940f1818603242d183a3045a0bb417586630cae034e1d883648157024c06180c5014e177c1ab80b9095a0e542c584c50126030c06280a70bbe0d5c0d98183018603242d180c50bbe26cc333842f0862197432781950dd5029e04981b30192030c05c80c5044e0e7c04283730b3a034c2c1849101e2186c17680a709020f340558577085e10c430b860906a20c7403485110d8214e419f830a81570e7c11380a70902034c1e680c9018a024c042859d01e2186c17680c30b0612441b981b30746066c190819703aa0ea4308817b018a024c04280f10156186a0eac0b90df6114c1998966832f113c06480c50b3a186c17680b907460e7c1d383b908a615e4256817b86a60d4430988cf0c2d029e05380c9018a024c042859d01e2186c17680c301a6160c24883730366060c05c850108de0d543818705082a1c040bd84550aed05ee06480c50b3a11743598013002218441db85f4814f03240628093010a1674078861b05da030c06985830922029c1b981b3030602e4113839f07e211dc2cb83c9090214041aa84ad064215dc2c9890d0b2e02e4062835508f212b40eb831d0c1210cc30b40f1818603140698583014e032404980850b3a0dcc0d98183074608b4063842306ca0fc41d3809708ee11bc2ca854901e215dc4eb83b1067617d2078c19b0642114a069c0c9018a024c042859d0306030c1d1822d01a6186c2118405080e1814026803d07921af2069c093010a03140698605019216741b981b3066a15dc190895d0ade134c4d440d3812602141cd80c50442103c24783350aee02ac1aa846d0c3d02ae04981b30642066c06480c5010a1674176849706e6180a053c0c9018a024c042859d0366030c10781fb014e07dc0f985830c0a183420284410c3615dc176800f122d024e06180c501e21984049869d015607ec0fb8583080a1a3a055c0c501e218640618661074608b4049869d0846025c4b781dd06c20fc406385d702f61a7c190819b072203242dc8183017202ac2c1837b08ee165c2cc84ad0a2a0b9c0ad869908161a3a055c3a3045a108c06485b90186198405c8405080e1a3c34c815b06f20b9c2844097844e0e7c36c4093818e03c42eb817b0d3e0c840cd8391018a186406485b90186198405c8227073e08b40b082ed083a25bc24080ab00f607540ec8093012e1a4434489190022034c34240ab8186198406281fb08da160a03dc0ab05da05842848219012a130c03d40ab82c202ac05482190972130c239417b872203c406385d7018a03242dc80c30cc2060c25a817b032e06440ca86850d261a444eb84410d3a160c176837b018e175c06286190186198405c843308621a6c4b7835b063a25821c8c0f1018619840c180c50922124c357858308da25ba0bdc0f1098212d40bd8183072113060618661018a07ec0f9858308821a4a25ac0c501e21864061866103aa0774348843112dd0e4606385d7018a186406186610172086428584c3121a0e4434d831d00ce01ea253c4c309720c7c3184391885e25bc1b0847882f703242dc815f02c21a144eb869c81e3060c06480c3017227740bd8083039e169c0788391071a0c7418f83210cea19ac33d813d035e107c28a815f02c218dc3558678883f030c0ca84330ca106be061858d085e1b9209ec0c3018a07ac0f886550882160a078c0c302f6020c06485a7039e27740c180b9018a06bc31b801102be065c20f8583094e19e424b82ed095207ac32a84410cf60eac07884b500b103c60cb815f0022030c0628227045a008c01280910bb201fc09e84c1019613a407844a9832e057c0088219095212e427f44a78192030c2d380b9074608b42118407080a19bc026864705ce24540f686a913a9107e4ee81970192030c04185a702be00440e780b9074608b424881f10952145410c80910b3212e402c838b05da11dc33c83f1084506be061817b010603242d389dd030602e4062841f035e08340c8819b032a195433d865113ae19e417684410b06))) (q (q (ReplayFast.packedGroup 6 0x54c01e88eb0c0a13ac1ab855507be0f740ee816105da027426780588083010401486dd0d9201341d1839f03060ad40f980f102f604742758555018e072c2e841f38d9205ec069811b09d6155406385d50397072c00786b08397032406389bf00360b541ee826f0dbe105436d418381920314017417b80761aea078c04d06e607bc13d80290dba1b2407886bb015e135429e81170942034e06480c301a5045e1aa8463068d03c601486c9009a1b7401e811b09d615541ef809b88c60f343704079821a0352020c029018a1b2402686dd044e08b406389c1027617ec2e9868b0d0e0d5c1b981ef039e010436a83cd044e0e7c24086e108c61a32020c6ad017225d405784d509ae134c26684ab013603c417380410a1e046c03c84eb00ae15540b083dc81e309f4490852302b615541ee800f05da015a053c4570771025e22b83ba80cb08b411084290dad013602680a708da025a026c06501e2073c04b804d018600a436e80c902f61b7c1e686d50d92045c0c183d1032e06c635d89bf056e034c4904197857e05144904183873603240618227074608b433e85ab0c7e0d5c09d802312e200e415f82e10ce5045e0e780c9018608b411083d3022e049c33e85ab0c960d5c4b8803902ad05ee1e4809681e3025c053848b00ca030c33083570192168c0538097009a00a436e83a3073e1b7c1e6846d0daa1b2433381dd07a20f4c32c88d905660afc0118970814f025c02680650052030c1e4846f0dbe0f34053866907ea05ec32240a7818600a436e804d012e0f2436f84150db6089c1e6846f08b60194064822d0442073c0788357014e16b40c18157007225c40118025027619020c1c6c90186089c116864d0286045c3638641127204e2053c3570dba1b7c20a8419082e1ab406180b9018e07c41b883f502f6172c05386430862276c324417b845a08840ab89bf045a08840aa86dd0dbe105436d86c9044e104c1cd80c307460b740bd825f077a0ee407c84310d7e1b1409c86cd02f2049431c417b8d921b5436e80c901860e8c1cf86d1055e270c14685a50d6e009434b40f18dba1b7c20a86db0d921b5420c847108261ab41cd80c301720e8c06385cf0cfe07c41f9866f0502029c16e85230ca21554218854b07721adc12f89c2812f00a4061839b04421b8404b80f1091e05ce0b9846308c219fa0b9c9630cc103c606180290dc2025c07881730cc2191422f840f0cd105ce061846308c2191c207867e81e3030c01486e1012e0324078846308c2169c33f8041081a19ba078c0c300521b8404b80c90cc2168c22f80410cd2103432d4097818600a4370839f044e120433e846b0ccd024e36b833d0da9010609f80c901860adc020404d8052030c064822707460e7c116804d09021b84049842301e219f433385ab08d21a0c2028407012e010432540f1845a0e8c061839f044e013424080290dc2024c21180f10cc2117c200866881e3030c2318461080219fa049c6630cf2118c340404d80ca030c01486dd012601342418173027e101433884110dbe03c41fe85610ac60f3429584a50daa1b241eb827c82e70f240b940978186101c04b867282e7024c061839b01920e8c11684230ce20f3402382e081e31b7436f80c301920e8c11684230b52120c06283f70ab615541ec83db050e009c09080350d6d0136049802908de0f3423886d50dba0324062804d050e02ae01889ce809b09f44768522808301340204093856e00a41e486df079a05cc36a40658052030c06280c9074608b42ef85eb0b3601942f68423012e17c423186e108de1014203809280cb030c06285eb0bbe00a436e80650dbe02ac2f8846307a20f4c37083cd0daa1b2407882b702e70afc4df86ba81e30e6c06480c3018a0e8c2f2892105c2034e09f80468157030c06280290192166c1768161018e17142f585df0d5a02e4113839f090211b422d85f303e20dc405385dd086210d42f785e706421342053c1cb032a05cc2814065818a030c03280970be1024e2ed804d0bca010602086ba80cb030c06285eb0bbe00a423183c90dc100a606180c5044e0e7c0c1809300ca022404380ab00520fc40538583079207c424084770be2164c1aa81d10b09029e04980650112021c06980290156031406480c30b36029c2f682ed092e060c05c8227073e122c24085f106aa07444b040d3818a030c06385c506360c842f4843f0bdd00a605580c50126019404480c90186021c2cd80a70bda0bb40b08497018e17140c180b9005217c41aa81d108f2162c256831d06360c842f385e90bde10cc21f85dd0b0606541c940298156031404980650112032406180870b36029c2f682ed02c2125c06385c50172089c1cf8481005210c421a85ef0bce066c190835108da144c25685830a9207c42298219074e06c43154029873e089c24080ab018a024c03280890192030c043859b014e17b40b08497018e17140c180b9074608b411085dd03960654374858303e20f3410c85150972166423b83f50bb6055c01c849b00460acc09d85e300521762055c093018a030c1cd822106e20ce419b858301e203140498065010e0224061839f015607440e585f113021772055c0650126022404380c3018a0dc42c1836f0bca10442ed81ed07e2031c2e2836d0bd210fc2f7819b0192166c05385ed05da05840c180b911ea) (ReplayFast.packedGroup 6 0x169c0e78029079e0e6c05c83a30132034c17680250bb20fb4336802706be01042b584b90a6212b402a8295057a00e413d866f08220b82020c0c90186169c176822d044202fc02083ab07e218dc0708154804b0bb4012812b09f613dc25c856500b202fc0068011074e269c31b4099818603242d380c507ce0fa43368035004e1ae204ac0c9018600ac03380830b4e00a406284970926034c33e83e707d219b401a80270d4d01fe06480c30056019c04185a702c2034c01480c502ba0f8c2ec407b818600ac0338083039e277405c80c500f60e3418d831d064219dc33a8093087e107c2c18515035e10bc4e9407b818600ac033808313ba00a41e780c500f606440cd81950caa024c32884410b0610c404d89df13a60c942c0858f090a0dd4221867680f70324061802b00ce020c2d381cf13ba00a41e783a1017203141d1849f0a2a142c10c84f90a5e159c2c684cd0986129c335807b0952026404f850913be0d7c04a835b0c7a01fc33a83e7001a08e40698279074e054a04fc02b00ce020c06186370cd603242d381cf00520f3c1d1822d071202b420d80d3076a109404f809b08f605cc2038409122a19ba04fc0c9018600ac03380830b4e073c4ee8029079e03141f483e70bb219b4012812d013e15cc14b40ad8072030c0158067010600a41cd80c5074608841f882c30cde0b8c125867706ea160c1e2848e813302e403381cf0a1601ec28a858d093e159c25580c9018600ac04185a700520f3c1cd80c50442026402a8389004a009c2ec863d07da0fac04d80d308f6010422d817307e2123a03dc0c9018600ac03380830b4e073c01483cf018a0ba4176863d01a60f9c1f5809b0bb200944c24067805600a406480c3017203141d1822d018e19842eb85b90306019c05e8093092a0c841e280ab0b0607ec03d869d032e0e9c0564099893e1424255809900a9065e24a83cf0912114c350857b07d214540ae8688817b00ac2608067030603242dc80c70bae030c3308029079e02e406283c50156160c24880bd0d3a058403d8515071a0c742c6869b08fa10bc35040bd815e00a2033c183019216e406385d7018619840158029079e02e406282150322066c0ca806501261a44220858306f610c4219809b0d360d8418e806708fa02f42c58025004e12b4344863d05da0fac34e418383b20774350868907ca00a20bdc47d05d224420a9c16105da16da09cc0c50192167c30c802b005205740b085fd07d2034a08cc3e713a1045e061802b00520f1408b8069010a06cc217865d00ce04e2034c02b022e06cc01483c5079e030c06280ab0b06046421784310c2e182403481398d860d0c1e386c08233030c06285df03f60dcc28089d106aa046423a411780520f1401583cf0186031404380890156160c234837103e2045c2f881d10183030408cc95f0b01045e06180c7018a171421784310bce1774078c0690d85034e06180c50c5a020c33c40af874608b422b80ad87861092055c39b044202761e1848e812700ac049869e813700ac06180c512f9024e06180c506ed019601580c3018a1a4c32980850c1901361e28028805700a41e2802a8083058420d403b8642247a015c2270dc208ac0324029818a00ec0648029024200ba014c03b00520a1c4e04029844e00ac01480c9073e010424086e1009a024c04d846308be16f204dc5bb08d2170a049c04d00521b841cd8221091e00a41158227045a08841e58092809b00a4370802b0d9203242dc81bb0d9901061e68041009a00a436486d504fe14b4252811b0136122c36f409b827e03240618197008e1aea026c02b00521b2406483a3045a0f242e084230dbe0f3404e85be808300ec011802b00521b2402680410135027634b86d481370324062859d08b61b7408e84eb0aaa026c0ee83de81370324062859d06ae0dcc04e84cb0a760d1421686cc808300a402083cd0da90106113822d00521b2411582210136010419886d6813706b43664041809a07bc1b9845b005202b402681ef08b600a402084d50a0a10b40e0404180521b2402680af032e0f2436f403b805600a436486dd0192089c1d1839f045a1adc09d812700760acc4e785b0807700a4015822d044e04ec36e86c90d6e049c06485af0b660f340648227073e120437084630b6900ae014803b00821b541438227073e088414283cd07961204370838313821b2436e80c9018a089c11686b70276009c093802b0bfa117c2ff4041850e0324062827b015500ee06280290dba1b24064803b0242049c01786b6807700a406186c9009a032401d86d512ea06c201dc0c500521b74364804d0192089c11680410276008c35186d101361ac401d837302f609ec01c80d3137a1b4c4ca851b118e151c08c83df07ba045c24d84bb0a7d00ee01480c501361ac436e80c9045a089c020813b0d461b44011804d07420e8c01d86bb137a1b4c4dc8275132a188c28d854707be0f741b08971039e1a5204dc0c500521b741168227008204ec01181390d920134110800d131a1b1c0c186bb02a600f437784eb0aaa0f7c1ee816105da016404d86070d1e07441b0897e813700a436e86c9045a089c020813b0272263436381830d761bbc275855507be0034011804d013603c20c1c0c501921a8c1d083a3018e26f44b98019021a09ca078c6c70d92031411682210d76)) (q (ReplayFast.packedGroup 6 0x2004215881c818310ac45040bf911210ac45e40bd824a154205dc13f12a102e60bc86f48163016c01740af885a1f52056c1b9023902ae0c7806081530014399409f800a1cd204ec0050e31026e00287248133001438b4095885a1dd2034c06907b9024e3bc808988561e3a043c429085a1e02042c33f046e0a3449b851a810700bc019807f86d6028a03ec2ad045d007e133801e80c304942af405f83c6078402f822503c60784030802e80f703441ef80698a8e1382033c18b029e03a2032c2090891017e01b82fb005d01660fe81c8807b0a6c01e40578206039a02ac18701fe039a029c209091d0146081801e809b06fc46240418626093a01fc267049d00f6150822e80770d2c007402b817625da014c0f700bd009e12d898e80470bbc0114025824e046a00bc32f002d008e178823c80270d3c1cb834c802304dc06a400f81860314015800f0b0600a41e280aa801f00440158013001e021c06180c7018a02242e2819b064203242cd849500520f3c05c846906e207c401185f106aa074423d858b0b1a12b428a82e905da05742f185ed07d61762011c00f03e2004c1b88469002200ac04380c3018e031404485c5033603242cd8495005202e401183530bc60f9c1f685ed0bb205840e688fc804700a40158013001e021c044802303e20dc423480110186031c06285c50642125405c89048047031406480c30b360ba417685e307ce17b2007c013018603140158029078a009404280ab0b060dc406485a306ae00440d98321092a02e400782e903ad003e009802b004a021406180c500520f14055858306e20d5c00881b303360c8424a8659001e0f8406180c90b4602e433185c705da008a007c0c30192003c2d140258056004c0d980c9018a167400780c3018a00ac01483c50156160c00985df06e603242ce80110366066c1908495079e02e401d803d0c360094108815d0bf20fac1f4861302f61402012c0c5017206cc064859d0186177c1b9803d0c3607ec01382e9004a0464309403d82c20bb4013403b818603142ef802b00520f14055858303f6004c064859d0366004424a80b906aa0d4c1a8803d0a02184c30b861b07da10d40b085f90c12074c01d403d818a0d541a9850107ce184a013c027072a12ec02b4025819203142ce83cf01720e3c174861307d60f9c0ed85010a2a163423d402383aa0e52008c011002600ac01180850186021c332835700520f3c06283a3045a0f1405581170b0614041b889d103ba11f42c0858f004a083c2e3847707660fc42124025804600ac0098087010a030c33281170a0207741ab8029079e11f42c0858f018a0f14055858313a20dc4012820d09090096011802b0026021c04280c30cca045c28081dd06ae00a41e7847d0b1a03141e280ab0b06124400880b90a2a00940fa8064804b124406180b9045a088428a81f90c8a03841e181548023004c0158023010a030c0438665018e173406485a30052031431a8011078a02ac08b858313a2262c3594023802600ac03480c3018a15dc04485ee802700ac01480c9018a009430c859f004605840698013015e024a009c029004a008c01580c50c3203242cf816101a6004c10980c70b920c8403e8025004604e404d80c50192167c0ae85fd005200ac30c816101a60fac312835d05d2084410b80c30bd60f3c05c84bd097e2434289847b06f201643134027815212dc03e4013818a03242cf815f0bee056c303815d0bfa031c2e4822b074608b4006801300a6014431183b5022a044c212813702a21ad2011c0c5004a18640148023004e07341f285fc80770c840cd850c804f009c0628025018600ac30c802908b602ac2338582804f031c06280250b92008c01380930336125430c80c30bd607bc05c891b0a92031c06280250b92009c2288092804f031c06280250b9200a41e28431085e182c07886288047031401280c30bd600ac0118583007601041c48619013607440f78029079e0302011c0c5018600942f580c90b3e0e6c11080230c4e009c01e8607082201342474027804a031404d803b01860e2430c81d1092617ac0f780c70b9202e426c860f0882024c0cd80b080470314012809b00760d6431480c300560d7431e83890c32074424980270bd607bc06385c90192167c05c803f09b2183c22080930336127c255853300ae015400680130046188c158842704f6090c16240418136030c06280250c3200ac014839b0442116c230809d0b0500ee06280250c32026c0e88493004e030c2f581ef018e1724064859f005602e402084610b060164313803f06f2136401d860f0882024a02cc45b0736088406180c50056026c012861908c2160c206848e80830314012861903a2124c01380c30bd607bc06385c9005600a41e780b908f6162c2c685150322066c0ca860f0126182c220858306f612b418e861c804f03140128619018603242cf802b00520ba4176863d07c2034a012c02b00520f3c061806713ba020c03f809500f608340db813d01260c84012809b13be0c942c384bf00fa00ac0338083018603242d389dd00fe025403d820d00520f3c0db802513be026c192858b094e19ac2c4856703da191c0f58655001a004431b89a7074e0ed424c80d2804b00ac03389dd010601fc04a807b027a024c19080c3018a07c42c181ed0c8e07ac32a81b50192) (ReplayFast.packedGroup 6 0x49409181f30eb60cfc09c88d3001208d4143808704ae0712132c00b04290926214842d109d08b609c8236842b10a408b842d10f907e622b8436838b0b943994117805607141838117085201140f9897912b20adc12981ef11a208d20f9c1f3078a0f1c44341f391260f3444141ef867e0a020e2c0450f4a0f141084117885201143ed83c50fad01b617f8278803f00fc086806d003d003e1a4800e81bb10ac45b40b988561d12045c1bd10c500ae022802b085a25e418c8081011610ac05c883f11821ee41e188c3029e082422b81b9118a22f427580ed022d02e61e483c5117e21743db883b037223140bc84eb09e2137427e80dd01e1022e21680450fd20f1421587ec8057011411880b9085610b44bc895906320bc4015881d11820f1c1e188b7029e07bc1968457050e0a3c13c80070ec61e3c09b82e480570114216842b12b2094c4bc82b701720f341e483c5116622fc42e87e90dfa1edc0f7814303720a1c1458289051e047c00380030ec213b4279878b0e82016c2ae84c90a3e00c41ff8235011e0c24015808a81bf037c08f40b9808a10ac2168081107e01d61e2883a807708841cf8227038a00ea022c04500ea0854214884680eb07e402280b9079a0f2c03a83cf024a07cc10a81bf0852047427584dd019a03b4444824912f108560fc8007008a02e41e682050f0107e602280b9079a07e44238429109d07e602280b9079a01d409281f90852044c41441f9822620c20f9c04501720f3410a8264808b10b421580b9079a011441f819b800e08143c74045808a02e2034c069019902e605c819b03e221fa0dbc21b0242020a05cc0b9033606dc4228075045a02e40cd81b708521e8418381f3049607e444341f389e6147c4ad8234836f01d40db81db094a0c1c0f9821107921e6c12587a683e7076c18380750f2e06cc3cd419b885a02e403a81f110b2031c0bc87b2817302e40f987d2817310b43f2842d0f2601d43e480b903361392125c143036106de290852d036d092605f84570496053e0a7844680f705dc03d40bf88ae029c1df8171125501d612480bf00ea0114216827d88520f34418416b86ce0da40b54275873a0e6417b834b0509092603a80bf045b07c40408218845710a444341f7931a07da10cc42d104d083e20a83ae817f01d410780be842f10b410ac4290fb5083e10283cd041d084621684290f51083e0038086840b0b444bc41fd88ae10ea05fc075017e07ce0f8816d885a1f4205fc0bf00ea07f421684290f42000c0b683c90f5105b63d383cf0e1e05b418c87a3082a07ca0fec30703b610b42148887085a0c1c0ed81f9060e076c216884507920f3c0a1897912b20adc12982350a32157400188ff0e5205b444041f98792221205fc0bf00ea10b43ca40bf817e01d40e5c42d0f7502fe05f8075085a10a407cc3cd101102fe03a830703b610b43ff40b780061c4203ac0b7017e07e40fe82050396085410b82cf01f2094403a80e6840b02dc0fc820483fb22ec40d86ff034a20f20fcc0bf016e07e40e582150796083a0fcc219017e02dc0fc822a817f084411680b703fa02fc1248045041909963e9842b079a1fb2108c3cf07e208b40fe80b7017e05b4109842b079a08420fec1fd100108b611680b7040b08640f8820484931bc40d28828845b02dc10c822b079e0fc40b6800303e21cf2115c1f1116108660f88814842f0f2c41e4215879622ea0fcc20f079207e4108842b0427000c395421180061d12107c3cf02da000c3a1420d88560f3441f420990c210ac42340bf879a02fa102c8b10df2069441b41fd88560f3440e41fb88ae111a0fcc9ab080624d20d2c93901f2035c0d280d483a724e407c813f127907364d7849c83970f2c40d41c182fe03620dbc987051a06da022c045039625e2040c1c112a201144bc8385010102de0e981cd079622340e681d3082a0e9c1e783cd111e211c1e587d3038e06fc4bc8959056e0b44141842103ea1a744148465038202dc35241d3839a0f3421583cb1186218420a87ed085606e44bc82b7059a0b440fa81d3107d07ce146824f04a607ca0e6c1f110fe07c40e641f78b2207da0e6c1cd0fc907de4ab895302c60e920e6c31904a20adc21588b710b20f240dc88b5082a07d441b81c1031e01140e641f58286231449983fa83e708cc28c851b0a8a151c1d741f1851a07be18c892483d710b43e741e180021c9a0eec42d1145076e19f88d4808b25e40e0804512a1076618c86e283af050c2ab41d5870e24a20e9c1c1010225420e7c2b712f1073605b844c8397072c4a841c1831e0c640e089588397063c18c8959059a02040e0c0e7002e01da0dbc2b70ad106d647883dc80fb0a9403e41b3833602f20d8c125023506be4c388d1119105ce3ab8123051e05cc2a841ad938e24a20cdc28d02e5065e0a2811e832b0c5416b825083230afc4554183851a248a0bdc4e502e7147c29585410465057e27384a502bd0586216887882bf04942a6415d885221f20adc31104ca093a0a9c1bd10ad053e2258205070504f619f88d68273146c28e84ef0a6e0c1c19f830304920a02096c4b304fd04ae14382e4805b049c01640258a36231c0124119924e00b208bc4dd01e1044e0c7855e81e305e406740d38016001438e40c982f2031a03dc47100f5031e0dc812511c5031600587f28187)))) (q (q (ReplayFast.packedGroup 6 0x7ea0a7c9790632053a0a0c0fd019b0504066818a82ef03b40eb40cd878a05dc0a081cb019a05b2068c0030e25033622d80af01da10b436786cb0fae1f1414680d1024a0c04066896904fd05de0a081cb078a05b421687d70f8a01ee092807a82eb10b400587ce82d310b43e241418fba061c1e280450fd101ee146807b060a0944485847102ee26da080c00b0f7901a60c383c507921f9c3f587e901da01a4001874905121c5207ec7ed08561f4a072c19904790196224817500a603a201ac45711ee01940e98101062a03f401a82950325019648388f706fe097c07283bd077e05a4122840b05e6050414a82a7047500d601a81c900ca03a2087c457021e0efc10e819f034605d4224824b136e11b4247416d82da1f920f1c0f712ae078c07142ef81ca253c04b41cb83961efa176c12311c50bae039804885d310b43c242e786fa0b9a16ec12502461d6216bc0050e3506ee10b87d281170b5c0dd808b0f9506ee0dd81b90fdd0b5e4258893037e1f5a163c085008a00ac44542b584b60b1c1264285847a09040fb81a5065209da023c047070a0b720c0c18100ad06f63c584150f11054e0de884302a61f1a0dec285037a06fc43e42858f9e06ec3f141bd837a06e442b4233854608f2077c12501dd089e0a1822681df03bc4aa4119812204641194265885a1c5a02fc1c900be0992136c0f301ea07220fec0f301ea09940fcc17f039104a602d812880f707f403d81f884d709ac2ad425191920a342a7417b851e05ec4e64221805e00c40908220834f049c0da402d852202440164027808209341288027045e0d8c142404184ba01020d0c1a70341093e127888f068621fa127c33f0682221a10ac42d10a5015602a81c880770afc01d81ed89b623fa0f3c12505ad059e15f82d682c7058c0b3808282cb052401a816483cb008c4874011856a00420e8c2d90499064e22b843703ca07f20bac44b0702112208ec2ab026e04744d64159837205d208ec0d5048208f421a83ef0786079a068c28d024a234c46483310a361484463854709ce047408d83df019a03440f6815903a211e40c98942814f08f412780a708ae0e6410a4261809e0124130826d12950b9e193822e84c309844a642e3885a208a16dc42d103507fe02482db03fd0b2e0058726854b081c0aa4283885a1cfa136c2fb047909ae2a183ac83ff0b2c11741e383fe0a0a0c5c42d0f99061e00587de82830504212416f885a1da200dc26d047e0cac00d40358316061c0e440158aea06fc15240118c660aac4d68137002209ac136816f002a00d40f180a285c30a541204279821a09bc13c422d84be08b216bc14511f624cc47f42cf901610a440742c5885a1cd2161c87d085221d214ec737010a1cfa0b8c7fb085a202a087c457014e0efc0b8810e85330a7414c82cd004e0104117426984b608ba130c2f105fe0122127c23f014e0be414a416b873a05aa116c24f049a09a411641df84c225620b2c25702ca072202cc1df00b108b61bf822c857b00fc498862113560c8c1b3837f04d208ba11cc239128901461378050856b0aac48442b1851e248a0ccc24d049e0bbc0cc4063808e018c027425984aa096439c405d80ba00c2100c90102c6086c0ab41e782e20ed44cf414188b208ba094c2e503ce00c206bc76b02822082034c12905221054034400f81ca039c06b80d50402003a0d6c0ef035a15c2031c2f500c5094618a825083bb077443942af861e0902152c4f309920232150c16302a90a6e216882c852f10b43fc40fb81f603fc0e4426985de0736134823c801f003c0e6422d801e08b20f4c00f03d101660078058848f003c1234265801e099203ec00f00f9069600781a4807b003c01e4295801e0c32097c00f025d04ce00781328333003c0cc4289801e2622013c00f004d0a0e007849c845f003c11741c9801e0722028c05700d6014213cc0d501ae08f411f83eb04eb10cc1e04273824624bc4e642638246046a01dc2bf03dd003e007839b0075003e1e6800e8497112420083b8844f10540da4221850e23ba007c39b044e0e7c110800e8387237408d400f8386003a0f4c0d701b203cc0f4424782ca03a410381c882cb039c0b280e8833b03ec0a480e482df0904139406382de018a082c10501a901660ce8058836b06d408d424585e6102c4a740a386d2028a11ac28f04fd08b611f823d064626620e9c26312760ee20e2c29f047905060a08145107906be1788274805308a4014415f85fa24fa09cc10d01ad02fe4d58267017d045e1688250810b02142168791060e045c3e782830fa207141e487d9078a0ae40d787d6810b10b409c8283010a08b40af830703b6074c3ff828903ee001439441d3824a044c144415f82720a0c21687a1027a14b425285230a2e0a34116808504f224740af87a303a61e52116c085050604e4216879b045a2112042c283027210b408b879f010a21ca0f9c125049603b42514139885a071414a82970272116c0f9413982720c1c19f8235048a091c0f7853506050a5e1e287a4852b071408b842d05170f1443c42898016209a141c3cd03890a0600587f084f3002c3cb41c5838a085a132c0d701b203d40974257831605340744215877e05c421141c5842a10a421681c510120994418821183ee02a20e2c211060e10a421682150492099441881130242) (q (ReplayFast.packedGroup 6 0x1ee216881c809b0b044e5403f885a00d2010c021017900d613d804d010200d438c80030fe500d6040827b00c2013401f81b908560304001883f078a20ec03e807b006a20ca060c71d01061d1203ec83b01de20e201fc03f104100be042802e80df10a403e401f83be01bc042804d003e1f32037c01f0fa601360ef802b0099015e215842d1141013600f842d0fb9010e215883e8077256407e8978803f077c021801f051200ea021c42d0077007c43f803b08560f2445b403b803e21fc45a895904ce22c40408837085622dc1e28859116606e406040218a56141a00fc1df00ae007c010808507e206f2017c06f0ff5008601d801f03a2094c02b88690042010c1e4824e80431b8c16c875700b60baa00fc01f010a015c4468021003e00ec42381f710520b1c017875701da0132017c05b026e26b4172802f055a240a026c2350a5a129402683c5111d03b61e2824e81a310540d3407d817e2022010c01f010a015c4238057111a200401d807d13560adc01088290106050c4b6888e80fb015c4468801003e00ec444807d105203b40f9817702f6222c09080d10ead01f60ad8195033a06cc12b888b00aa05cc03e8128803f015c080886f108221a400f886b03ee208c0a1842910e20f1443681cf024707b40f7410180ae1fec4348081104601be04181ca80af10b4015806e807f020c1044021807e099c4d5802100ad01be037842b078a2282037c03b03b200ac03740c1882a09c2037c06f03ee007c419889d113e226c20a82b110a101be040806f085607c441d80bf118101be03780c0807704040b1819f007607dc1e282648077067c0b18101028e00ec0fb81230792021a091c3c90852048a01dc01f03ee00ec3b4877b0efa1dfc09e85250eda15740a181d311fd00ee003882b105a20bc01d8145103d051e0808163033e1dcc4368147037b068c0e54147803e21ac01d814703ee208a0cfc1630ef20204003882882c710b40b18101047610ac0cf83c50465067e215801f033e1dac3c783c90f1a1dc40de82b1837209c60e781f4833f001c0cf423b82c6040400f889b10661e0c21588a1078a0f2444e889f10a2105415f81b903e9058e0fb810182c608ec040810104cb10a4091878082030404414425b8852202211dc163010210b421582338f1e001c41f4225885a072e214887082c7058c04081cb044a10b43b280070fe1089605f87f28397020c0e5842d078a07c441641cb81060f140cfc1f11075058e0b8808301020b8c037c8330106202a010c103132201bc0104043851e236c11a402180860082091c0071061044612d8232821f08940b14035806a043a041c0cb010503f615b8253056103c6164890e806309040518030817f02fc078842d0106002c408802b03be202a078c0bf010603c404287fb0016077c3fe40f18106200206fc42d0ecd02fe041800304ca1c62041c0df010603f405f885a81bf020c09180fd017e0f3403087b502f2031c1e288b8810703f406f879d01be03f41e68859079a018409180ed01e2139425880df01fa020c3a888cb078a2172041c1230016000c07680f109c2151c07e808302421c8c42982ef079218841e2885f050e269442e4083824603f405f81cb01b61c8c02d8083044a088c08888530b420bba06fc0ed024603f406f87930372255409283c50f6d037e09180ed01e2138c27e84e1118e05e41e680610372037c0ac412381fa02fc423812307922232091c88903e60af2023c023008d03f6216800b017e072c0cf823b01fa048c00181df07920f1439881f30e5d048e00181df0e3d03f6421824502ee07cc001812102461c9c3aa80fd10f109161e4887a8477067c0428841079221bc0f983c510d9067e042886b000621dc0ef872c817f002c0cf8271085a02fc1e482bb048902fe216823b079200ac1e28003017e1cd211dc23b112d0bbe429802b10a109c6138800b05de21a4116887485df21d402282bd878a222a138c00b033e0f24138822d078a08744a04271879202143e6884110de0cfc0a18865078a21b409281cf0385067e0058271079a067c11688a2833f09c41e6819e84e310b41e6827110fd067e0cf889884e3002c13842bb878a0872138c3cd04e20f34144c08510cd09c6116887284a310b44a4415f8016250204bc9b102be025a125c0030e1d091606d8003021e1ce211dc85300f60f14454421d84de029a10bc00b0f3d075e1e4873083a70adc4bc82ba836323940d841cb8016001c0e581d30f0a00ac3c1800303be1c320e9c42d03971de404280030eea1dcc0ef870a8377001c216878683530ae40f741a3879221ba0cfc085114601141e288b28333033c470811e8327002c408418b8016214a0c3c00b10e905d6002871282db10b44214169810a21920a0c0070ee90456216887a8203001c3bc406580ca06a408a40fd85560b92034c45700c90186034810100c2050421680fc828306ec030c18f078a072c0a0842d00c1050605587d6820305a43e4406180c21fa2068c15b032a01f417240cd800a1c52057c27105dd01a603487c1085a1f0a034c0690282033410b83c5079202bc080842d02e90336066806903be10b40684069828203340b687bf00d203f20bac7d70f8a07cc3ec4141828203340878174828303340c3810f857a097c08740cd819a085c0a0414f88ae053c4bc8319081a) (ReplayFast.packedGroup 6 0x4a6433808510fd049600587ac8227002c4a440a5934602941204105839204bc08240d1804a034400f83cd085610b40cd40d181a210b40c540d181a2002c21683cd023103ee0938291044d034621680d10016228c454875d0f5a1f7c093802d0ada02b2068c00b085a0f1408c401d84f20072009c013038e054c30c401d821a01e41378997095e0072053c27904390096012800302261c7c38387250596026c1e4873102860f141e680a70e5e03ec396829101a1044e0018025085a02e439182c5085a1c241e481130e860f141e681430e82029c39e829101a21cfa089c00b0e7103fe129820e817b10ac21680bc804f0b44013404b87960b444dd804b040e0a82053c25f014d03f615382ae807702d407f4025801603f4001803b0e3e1c1c38787270e56075c1e683c5028603ec3978025046d00ee21687390e120f3401d873c81fb000c05c809a803303544cb84af003103ee00f872881e304bc06a40e9891a0634224405d8546017206fc0870012040a06ec0dd01d101060ca804101e208ba05ec00b1159015e001809a80a3015c05e4027856a009a01fc0cb007d00d60658034805300a402840cf80421fca062c27b003d00860108050815700143a1405180a202ac06280cf0156037a07cc2910c7502ae07c80cf01561de41e28086815703e4067877d01561db207cc0cf085a03e41e2807c81f31e2c05587708137026c39540e9845621fa05cc42d0171033e00480508193082c0a281c280a3014404082c300a20204061c42b020622b205ec871085221a204dc4290e6502263c084290ef101f6216808880a3026c02887fd0eca01f400f80f880a3026c040805100d305a443a4051813602043ba806900a20782034c08101360a2c040809b079a21cc43b877500d204940b3824481370204061808105d20f340408069085a0f2403081b91146026c1e280bd028a065c3d684f102f2000427e81b102b2060439d409b87920f1404d40bd8f62032445740af83720bb204dc8a7115622a404c81e680d301a4421806901362104042884681531cac0428724813701a40ef871f00021db2034c215079a01a204cc1910f0901a6216819e80ab000439c402181020082027c30f0471008602783c900d2026443a8801108e013c44683c5079a222c43f82b900421d5c05e852b128e0014143872b0252015204cc04f079201a407e809910a61f7c07d87ac813302643ce804f078a0f3442c885f10ba0ae40bc818f01ce03a4075813f000a033c39184df015e157447f885a8133013c1e2812b009e0f341e2809b022602a43db82b901321eaa089c04f078a1e4c08987b7057206e4092802111b20a1c1208005061e1d1c4a2871082270f343d9409b813603ee0bc81b9031e039c07480eb027e066204dc04f079a0182034c04f0792013c2168069078a0214420884d1086212c1e6884505721f144a8813f000a048c38f8051109101a6216804f01360a2c05580688137013c1e2842d00d202140a3815110da21bc43381250572026c12b8021015e06743a9886b00b603ec089812882a310b40348147009e01840a880ab112105460c789510abe04fc09082dd024a220c15c833f035223a429280050356157439783ff00aa0b94241847f05460aa4224844d05ce11ba0a3c3cd009d04ae05588be82270a1c060c9a512d6251a054c0ab116502664c3852b017901a603487fc80ab067412b805481170014391404f810227240278209009e03f404580610132056c4a8815d027e25b415c8164813322b445b88c3057200143a2888f037225440c7897b027e157c0758527024204ac0b8408b809e03f40458113024a05ca045c04f01fa10ac1e3814710c1013e040804f00c901c6095827e80cb0214112404f939210a40818249009e0264030817b085a221c0d4852d0a5612944a8813f015202f408f8263011601ec3ad404f885202140bb8071009e0a7c473830f128a0192038c24900e20f1c21682dd022501c6060804f82a2266c16a8071009d067e423803510b105ee216889482ef10b443840ef81de20020b9c3c7111505c643082730ec503f6034881081f703ec07e40dd885a03720b2c42b1119051e0a387ec82c70014395415d916e10ac43f415b885621d20a3c7b911820324447413d8206046643a842b1159040e216815c815f040c05789b0820305fc21e40ff87320b4c4a640c180d2030207ec0190342072207cc0010e2d03be01a881481db08fc4e2857f032a09a2060c0c11025030e2168810818310ac3fe40bb8546073204ec293023101a603480ef00d202743fd80851001027603480ed0186027404287bf00161fcc1e68815018202ea077c80d010a206a061c0ef010a030a077c069059d03b63fb80850ff1030640a82b90f7e06e4405895112f604fc07f852700120a1c14787670e9604a40b240bb8572001438c8717067e06e405d88e8813b01a40b84099885a096a034c0ed013201a43fa409980d2030404e809900c2200415c828100a2200c4a8813f024625b440283c5101103160048764813b01a406087fe80d310b403480c480f70aac018c05b025200c2034c09d078a01ea032c06912a2063c4bd814900c9027614b80c1085a206440a82b9013a014440b8951027e018447f81b909e903b616d8806818301f41e6807b885601ea034c18f00d101f607c84291001))) (q (q (ReplayFast.packedGroup 6 0x3cc06a402380420f3c00b80270032004c0a481c9132e03ac070817f03d2040421c830f089e008c14282b300760a52011c13f079e005c00c83f100260e64011826100e611342418053079a00e420a826b07f100e60028021034a1f8442a87af0ebe02344524017800a004c010805d0102022a007c02103ee021401c80130042023c072800f0222097407a80f3002e017c0c4806d00ee0c5c117816b0afd023e0428039000a004c045c021034a022c1e6809281170fc421689510f9e074c43b808f10e502161e7801900d70014040842d03c101460b088a8804f08a4111813b134100160028021004e084401380590852058a013c0050109006601080f712ae267400c890100d6038a002c02103ee009c0b18027004207dc0ba802712a204fc01081f707920f141e681a5000a1ca4396873101461cba013c951027e00840fb83c9078a0f34216808b019a00840d281b9023e13b42ae80050e7e1d0c3a0873d082a2332009c021002610b4013808103ee027c44b40278026009c04283c500a1021601081f7000a02e2028c027002610b401083cd079207dc055808500a2001439e40858136004a028c255057200140c18740804f004c015842b085a00840d288a7115a25ec1e683c5079207dc07588a3115222ac39c825903aa15f2009c013010a009c0408874804f00840fb80050151004e0098021034a21a443580510346254404083cd078a04fc4328129004e028e15c8122813700ac0428021034a0a7400288a68127008414f81c5035e0a12047c13f024500ce0198056811b0cfc0168291025900fe13d801f007e1c6c415882f12b606b2043c829010a208a036c21b0406091a02ec257009500de410806d107a0a1c08e883b04820c3c11e8329105200dc06a89970242028c01883cd012e01bc41c816700ae251402e80a104ed00de14387c3105201b441e811d107608f4129824101d6021c09080d902fe028c01b4087815a13b42a28929107224b448480d3106901b61e4806c80ff231c05681210372047c002871d00620f2403f80d680fb001c41240718ab2154c120823f050e03fa034c069106d01be10c883680db00c44144069851a20ea032c833106a095441c405983ee0082012c3c50049015e0b7876a809f052c03381c9030a013a024c1850091013e033826d01cd012e2c881fd01e101260c48132808f01640f140458b2204cc06a80d902fe09b2021c003017d00f62168006806704fc0234031885a010a003c033010600c401e8205000d00f601980310106015a00ac05b068606fc00a4007800e0092019c00300de2002018c00b0062020c161403180061ff2012c08701250056110808f011a005426381210a5201c200dc08300a100360c980038036000c00683cd029d006e00183cd0111003600183c7003600341e681df0049003600183cd017a00341e68002804f21b4042888a801b003406f809300120462006c00300360f1c006800b02550036001800d00a2239c02781c48037000c006801b01b6009c1e6807d00060f34018402785a206540138117049a0c44036803d009600ca00dc06902bd003600683c700050036068800d0036000c1e68025858e014200dc1df0049004e3e980850f990036001800b10ea0f340814003801a000c00d801f0025006e006842d00060492009c42d016d0036001800d003e092a006c217000702c4009800d0036000c216802b1131006e0068003110601144334013801a006c00981110142000c0dd401b801a004c0888003000e02843bb40038036004c0068003023a0f1401580508007004c00d811d001a0f1403282430006051200dc09b0026003405a80490632006a05ac0b5001a007c05d8003058e1c9205dc00d045a026e04d80b1878a02c405ac003001a007c05c40b1801a015e00f805681430654050409b8136003400f80b100060a0a058c09b001a007c001842d01721d0438a8723079225e40dc8743056e10540fa409b801a007c4bc82b700061cb4395872f01361c7c38981d70286048a050c29501d9004e006801f004900360068012803b007409781c10209006e24681fa801b003400d80490112115c0744049821604bc07880d9020e07e200dc01b0112002c1e2821501420124005801b001a09442168897114e22ac454828d0286105400381b50f0a048403fc0b101b20b940bf807e8093002c00d82150142003400d800b00d210b408e88a7115622a40a18415009223cc47f855b0ac6150c25283d50235012606d82b70132237c02d8049021e0a92034c42d0225006e00680890036002c034886500061c9c03c813710f202d443a4069823a0f2405d894100f2043409c893104de24fc13a401b8016006c03440b5860e076c3e7401b801621dc00680030e4e050406d811d10f2210c00d805b10f6050c43a80470f9e048c08782b702aa02cc024404780b6011c46f40a18792022600580c3011101f6003807c8113002c1614031800e022200dc05b003600c415182a9045e02d40ff400d81a200340058068801b0034009c00b03b90036068800d02a2002c07d80fd0eaa1f3c050833f01220f1400940fb81a221e200ec10902f900360688025003a00340a8842902a6002c421887710e603ec0a3415380161d520a8c0d1030d051e0a3801f048a21f20a3c1d70e65051643a80c50e5504ae11882c700d1) (ReplayFast.packedGroup 5 0x2082006c0050002021c1e280308013003c0028001010e20cc01587990f8600240328821006200343a78075024e0272006c005001e00040438833005620d400487c310722084018807f078a146c48e83cd00d10026002800f0002021c419802b106a034c0028001010e043403c8031078a0f2404b4001800a003c000882900120f340184001801600241e6800102790026000800f00260034002800f0026033c037800f000a1f0c000883501a6002402b8821002e004402d8015107620fc1e480a7006e007441e8839036e030200bc005001e20a44108001106a1d3c0188005001e20a43e181b907920f1441e883b057203e2009c001001e00140658061002620d43cc882902f2034c00480571042031c057883b00f61d3a009c00101060222000c00f0002000c0ef801301de005c01a8212802f010c06e401383ca25e414c82cd05c100060078005000201bc10688288003003c00287c31052031438e800100ae25e40f282b700620f14050882110761d3c0dc80f8801f00f4002842d001e005c00f871b0002015c03780190fe2004c11681d9008203f440f803f0535006601e8005085a006413e806e803310b401e8005003220b40078013045a20ac3e080c50e3625e415b81ef000214ac02b81d9008220bc1878070803300f4002842d08520f144184013885a004c001802e802700142168086801f10b400780050026207a007c00b001d004e0098017885a00f4002827c8027003c01e8005085a0b5c002800f007a10b43e0808700de1e5c2148831079220bc15c81a90a4a0aec2ae882b078a20b4046841502461d340268032801f0014216807c800b00140408023001e1dbc00080590e41003e0098005010207ac00980190242008c040800f000a008401288790eea0f1c09a8873009e0cfc0648016804b10b4009c0190026001400780810046009c01088a90fbe1eb443a88530eba1e141e38135026206e404888a3009e029400082df01321ce430a89130052011a00cc0050102008c01089570032009402a802300320094010895700d5009e010811d00a1008e00980210032047400c80210046035402480e3029a0112011c019004203dc013804480330204007800500a1003e040800f000a1f7c3d6887510a606e4010813d12a20f340fb813f11461ce408f84f3000212c43c2802d00ba1d72007c00f0102005c1e58081000a07ac040800502da003c0408019000a10b43cf8755011a21ca00cc021002e019c0254017800a0452007c3cf000a008400780170032008c10d821f0276035401380810129009e0a680b300c5008e4a88021079e005c1f880270102008a013c1570402)) (q (ReplayFast.packedGroup 1 0x1c0024009800a003c015800b0011003600d880a8017002c0024009800604f40418810800b000400780050f32021c3e18009019e05e4006883b018e) (ReplayFast.packedGroup 0 0xf00020014001800d0012)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16307 : (runProg 6 (evenMask 217) (s16307,get4 s16307 0) p16307).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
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
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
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
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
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
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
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
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6305 := (m.poolC false [12, 24] [15] 0 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6635 := (m.poolC false [40, 53] [63] 0 0 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  intro h3 h9 h50 h57 h66 h69 h75 h85 h89 h105 h114 h115 h117 h122 h123
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u11 := (R u75 Z512 75)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u121 := (R u117 (R u113 Z2515 113) 117)
  have u97 := (R u117 (R u113 Z2516 113) 117)
  have u81 := (R u117 (R u113 Z2517 113) 117)
  have u58 := (R u122 Z2946 122)
  have u59 := (R u123 Z2999 123)
  have u73 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u81 81) u97 97)
  have u74 := (R u75 (R u73 (R u65 Z434 65) 73) 75)
  have u77 := (R u75 (R u73 (R u65 Z443 65) 73) 75)
  have good : Claims4 f s16307 := ⟨⟨⟨⟨⟨⟨(R u3 (R u1 Z89 1) 3),(R (R Z7515 u89 89) u105 105),(R u3 (R u1 Z89 1) 3),(R u3 (R u1 Z89 1) 3)⟩,(R u96 Z1603 96),(R u117 Z2815 117),Z5101⟩,⟨⟨(R Z617 u74 74),(R Z7706 u89 89),(R Z617 u74 74),(R Z617 u74 74)⟩,(R (R (R Z1897 u5 5) u33 33) u53 53),Z3208,Z5308⟩,⟨Z1024,(R u57 Z2089 57),Z3572,Z6670⟩,⟨Z1360,(R u112 Z2433 112),Z3873,(R Z7127 u89 89)⟩⟩,⟨⟨⟨(R Z192 u67 67),(R (R Z7571 u85 85) u105 105),(R Z192 u67 67),(R Z192 u67 67)⟩,(R u96 Z1646 96),Z2887,Z5147⟩,⟨⟨(R (R Z719 u74 74) u77 77),(R Z7753 u105 105),(R (R Z719 u74 74) u77 77),(R (R Z719 u74 74) u77 77)⟩,Z1959,Z3318,Z5745⟩,⟨Z1095,(R u48 Z2261 48),Z3641,(R Z6820 u85 85)⟩,⟨(R u96 Z1445 96),(R u112 Z2483 112),Z4767,(R (R Z7240 u74 74) u89 89)⟩⟩,⟨⟨⟨Z310,(R (R Z7633 u85 85) u89 89),Z310,Z310⟩,(R (R (R Z1763 u66 66) u97 97) u114 114),(R u123 Z3032 123),Z5221⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z7826 u105 105),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,Z1996,Z3436,(R Z6202 u74 74)⟩,⟨Z1160,Z2314,Z3756,(R Z6864 u105 105)⟩,⟨Z1489,(R Z2680 u114 114),Z4897,(R (R Z7412 u77 77) u89 89)⟩⟩,⟨⟨⟨Z404,(R (R Z7672 u85 85) u105 105),Z404,Z404⟩,Z1848,Z3109,Z5263⟩,⟨Z967,Z2027,Z3491,(R Z6346 u77 77)⟩,⟨(R u32 Z1221 32),(R u48 Z2364 48),Z3824,(R Z7017 u105 105)⟩,⟨(R u96 Z1556 96),(R u117 Z2763 117),Z5063,(R Z7455 u77 77)⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z101 1) 3),(R Z7521 u89 89),(R u3 (R u1 Z101 1) 3),(R u3 (R u1 Z101 1) 3)⟩,(R u96 Z1607 96),Z2822,Z5116⟩,⟨⟨Z634,(R (R Z7712 u89 89) u105 105),Z634,Z634⟩,Z1925,Z3235,Z5459⟩,⟨Z1029,Z2151,Z3614,(R Z6724 u105 105)⟩,⟨(R u75 Z1403 75),(R u48 Z2456 48),Z3877,(R Z7152 u105 105)⟩⟩,⟨⟨⟨Z263,(R (R Z7581 u89 89) u105 105),Z263,Z263⟩,(R u96 Z1652 96),(R u57 (R u49 Z2910 49) 57),Z5173⟩,⟨⟨Z739,(R Z7777 u105 105),Z739,Z739⟩,Z1968,Z3333,Z5883⟩,⟨Z1114,(R u112 Z2279 112),Z3666,(R Z6831 u89 89)⟩,⟨(R u96 Z1457 96),Z2645,Z4780,(R (R Z7247 u74 74) u89 89)⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),(R (R Z7637 u85 85) u89 89),(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,(R u3 Z1783 3),(R u123 (R (R Z3047 u115 115) u121 121) 123),Z5232⟩,⟨(R u112 (R u96 Z823 96) 112),Z2010,Z3447,(R (R Z6302 u77 77) u85 85)⟩,⟨Z1180,(R (R Z2343 u77 77) u105 105),Z3762,(R (R Z6939 u77 77) u105 105)⟩,⟨(R (R (R Z1518 u77 77) u85 85) u89 89),(R u117 (R u113 Z2718 113) 117),Z4916,(R (R (R Z7427 u77 77) u85 85) u105 105)⟩⟩,⟨⟨⟨Z475,(R (R Z7690 u89 89) u105 105),Z475,Z475⟩,Z1856,Z3121,Z5267⟩,⟨(R (R (R Z988 u67 67) u81 81) u115 115),(R u48 Z2045 48),Z3512,(R Z6470 u85 85)⟩,⟨(R u96 Z1236 96),(R u112 Z2387 112),Z3830,(R Z7096 u89 89)⟩,⟨(R u96 Z1560 96),Z2775,Z5067,(R (R Z7469 u77 77) u105 105)⟩⟩⟩,⟨⟨⟨⟨Z158,(R Z7532 u105 105),Z158,Z158⟩,(R u32 Z1633 32),Z2833,Z5138⟩,⟨⟨Z676,(R Z7723 u89 89),Z676,Z676⟩,Z1934,(R u48 (R u32 Z3274 32) 48),Z5603⟩,⟨Z1037,(R u123 Z2223 123),Z3618,(R (R Z6757 u74 74) u105 105)⟩,⟨(R u32 Z1419 32),(R u48 Z2466 48),Z3881,(R (R (R Z7191 u74 74) u77 77) u89 89)⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),(R Z7587 u89 89),(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,Z1712,(R u122 Z2985 122),Z5185⟩,⟨⟨(R Z749 u11 11),(R Z7797 u105 105),(R Z749 u11 11),(R Z749 u11 11)⟩,Z1972,Z3378,(R Z5970 u77 77)⟩,⟨Z1134,Z2300,Z3677,(R Z6835 u89 89)⟩,⟨Z1474,Z2671,Z4804,(R Z7261 u74 74)⟩⟩,⟨⟨⟨Z359,(R (R Z7645 u85 85) u105 105),Z359,Z359⟩,(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R Z3075 u58 58) u59 59),Z5242⟩,⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z2016,Z3456,(R Z6310 u77 77)⟩,⟨Z1193,(R u48 Z2349 48),Z3794,(R (R Z6975 u85 85) u105 105)⟩,⟨(R u32 Z1523 32),Z2748,Z4955,(R (R Z7436 u77 77) u89 89)⟩⟩,⟨⟨⟨(R u75 (R u73 Z550 73) 75),(R Z7696 u89 89),(R u75 (R u73 Z550 73) 75),(R u75 (R u73 Z550 73) 75)⟩,Z1863,Z3158,Z5288⟩,⟨Z1015,(R u112 Z2061 112),Z3522,(R (R Z6506 u89 89) u105 105)⟩,⟨(R u96 Z1245 96),(R u48 Z2404 48),Z3859,(R (R Z7111 u85 85) u105 105)⟩,⟨(R u32 Z1576 32),Z2787,Z5071,(R Z7490 u89 89)⟩⟩⟩,⟨⟨⟨⟨(R (R Z188 u66 66) u67 67),(R Z7547 u105 105),(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,(R u32 Z1642 32),Z2844,Z5143⟩,⟨⟨Z680,(R Z7741 u105 105),Z680,Z680⟩,Z1951,(R u112 (R u96 Z3300 96) 112),Z5727⟩,⟨(R (R Z1064 u17 17) u53 53),(R u123 (R u75 Z2235 75) 123),Z3633,(R Z6799 u105 105)⟩,⟨(R u32 Z1431 32),(R u112 Z2474 112),Z3886,(R (R Z7220 u74 74) u105 105)⟩⟩,⟨⟨⟨Z300,(R Z7612 u105 105),Z300,Z300⟩,Z1749,(R u122 (R (R Z2994 u114 114) u121 121) 122),Z5209⟩,⟨⟨Z777,(R Z7818 u105 105),Z777,Z777⟩,Z1989,Z3397,(R Z6054 u85 85)⟩,⟨(R Z1143 u85 85),Z2310,Z3708,(R Z6849 u105 105)⟩,⟨Z1483,(R (R Z2675 u114 114) u115 115),Z4854,(R (R Z7277 u74 74) u105 105)⟩⟩,⟨⟨⟨Z379,(R (R Z7660 u85 85) u105 105),Z379,Z379⟩,Z1834,(R u122 Z3092 122),Z5259⟩,⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z2022,Z3465,(R (R Z6324 u77 77) u105 105)⟩,⟨(R u32 Z1206 32),(R u48 Z2360 48),Z3816,(R Z6987 u89 89)⟩,⟨(R u32 Z1533 32),(R (R Z2755 u50 50) u53 53),Z5058,(R (R Z7440 u77 77) u89 89)⟩⟩,⟨⟨⟨Z580,(R Z7700 u89 89),Z580,Z580⟩,Z1870,(R Z3181 u58 58),Z5303⟩,⟨Z1019,(R u112 Z2070 112),Z3531,(R Z6602 u105 105)⟩,⟨Z1315,(R u48 Z2410 48),Z3863,(R (R Z7121 u89 89) u105 105)⟩,⟨(R u32 Z1581 32),(R (R Z2809 u51 51) u53 53),Z5091,(R (R Z7505 u85 85) u105 105)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z91 1) 3),(R Z7516 u89 89),(R u3 (R u1 Z91 1) 3),(R u3 (R u1 Z91 1) 3)⟩,(R u96 Z1604 96),(R u117 Z2816 117),Z5103⟩,⟨⟨Z621,(R Z7707 u89 89),Z621,Z621⟩,(R u117 Z1911 117),Z3211,Z5312⟩,⟨Z1025,(R (R Z2105 u9 9) u33 33),Z3589,Z6686⟩,⟨(R (R Z1383 u11 11) u59 59),(R u112 Z2435 112),Z3874,(R Z7130 u105 105)⟩⟩,⟨⟨⟨Z247,(R Z7578 u89 89),Z247,Z247⟩,(R u96 Z1648 96),Z2890,Z5152⟩,⟨⟨(R (R Z720 u74 74) u77 77),(R Z7769 u105 105),(R (R Z720 u74 74) u77 77),(R (R Z720 u74 74) u77 77)⟩,Z1963,Z3322,Z5746⟩,⟨Z1101,(R u112 Z2269 112),Z3661,(R (R Z6822 u85 85) u105 105)⟩,⟨(R u96 Z1450 96),(R u112 Z2485 112),Z4773,(R (R Z7242 u74 74) u89 89)⟩⟩,⟨⟨⟨Z336,(R (R Z7634 u85 85) u89 89),Z336,Z336⟩,Z1765,(R u123 Z3035 123),Z5222⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z7829 u105 105),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,Z1997,Z3437,(R Z6230 u74 74)⟩,⟨Z1161,Z2315,Z3758,(R Z6865 u105 105)⟩,⟨(R (R (R Z1513 u77 77) u85 85) u89 89),(R u117 (R u113 Z2708 113) 117),Z4903,(R (R Z7416 u77 77) u105 105)⟩⟩,⟨⟨⟨Z405,(R Z7681 u85 85),Z405,Z405⟩,Z1850,Z3115,Z5264⟩,⟨(R (R Z984 u81 81) u115 115),Z2028,Z3493,(R Z6408 u89 89)⟩,⟨(R u96 Z1229 96),(R u112 Z2375 112),Z3825,(R Z7021 u105 105)⟩,⟨(R u96 Z1557 96),(R u117 Z2764 117),Z5064,(R Z7460 u77 77)⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z104 1) 3),(R Z7524 u105 105),(R u3 (R u1 Z104 1) 3),(R u3 (R u1 Z104 1) 3)⟩,(R u96 Z1608 96),Z2823,Z5122⟩,⟨⟨(R (R Z639 u5 5) u9 9),(R (R Z7713 u89 89) u105 105),(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,Z1929,(R u123 Z3248 123),Z5476⟩,⟨Z1030,(R Z2159 u58 58),Z3615,(R Z6737 u89 89)⟩,⟨(R u123 Z1404 123),(R u48 Z2458 48),Z3878,(R Z7153 u105 105)⟩⟩,⟨⟨⟨Z267,(R Z7582 u89 89),Z267,Z267⟩,(R u96 Z1653 96),(R u57 (R u49 Z2911 49) 57),Z5178⟩,⟨⟨Z740,(R Z7778 u105 105),Z740,Z740⟩,Z1969,Z3335,(R Z5887 u74 74)⟩,⟨Z1119,(R u112 Z2281 112),Z3668,(R (R Z6832 u89 89) u105 105)⟩,⟨Z1466,Z2646,Z4782,(R (R Z7250 u74 74) u105 105)⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),(R (R Z7638 u85 85) u89 89),(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,Z1796,(R u123 (R (R Z3049 u115 115) u121 121) 123),Z5233⟩,⟨Z883,Z2013,Z3451,(R (R Z6305 u77 77) u89 89)⟩,⟨Z1181,(R (R Z2344 u77 77) u105 105),Z3763,(R Z6952 u105 105)⟩,⟨(R u32 Z1520 32),(R u117 (R u113 Z2719 113) 117),Z4923,(R (R Z7429 u77 77) u85 85)⟩⟩,⟨⟨⟨(R u75 (R u73 Z541 73) 75),(R Z7691 u89 89),(R u75 (R u73 Z541 73) 75),(R u75 (R u73 Z541 73) 75)⟩,Z1857,(R u57 Z3124 57),Z5272⟩,⟨Z989,(R u48 Z2048 48),Z3517,(R Z6474 u85 85)⟩,⟨(R u96 Z1241 96),(R u112 Z2389 112),Z3831,(R Z7100 u105 105)⟩,⟨(R u32 Z1573 32),Z2776,Z5068,(R (R Z7470 u77 77) u105 105)⟩⟩⟩,⟨⟨⟨⟨Z159,Z7538,Z159,Z159⟩,(R u32 Z1636 32),Z2840,Z5139⟩,⟨⟨Z677,(R Z7726 u89 89),Z677,Z677⟩,Z1943,(R u48 (R u32 Z3280 32) 48),Z5658⟩,⟨Z1040,(R u75 Z2224 75),Z3619,(R (R Z6782 u77 77) u89 89)⟩,⟨(R u32 Z1424 32),(R u48 Z2467 48),Z3882,(R (R (R Z7195 u74 74) u77 77) u105 105)⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R Z7590 u105 105),(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,(R (R (R Z1735 u2 2) u33 33) u50 50),(R u122 Z2988 122),Z5186⟩,⟨⟨(R u75 Z767 75),(R Z7798 u105 105),(R u75 Z767 75),(R u75 Z767 75)⟩,Z1974,Z3380,Z6026⟩,⟨Z1138,Z2304,Z3684,(R Z6838 u89 89)⟩,⟨Z1476,Z2672,Z4808,(R (R Z7265 u74 74) u105 105)⟩⟩,⟨⟨⟨Z365,(R (R Z7653 u85 85) u105 105),Z365,Z365⟩,Z1818,(R Z3077 u59 59),Z5247⟩,⟨Z920,Z2018,Z3460,(R Z6314 u77 77)⟩,⟨(R Z1195 u85 85),(R u48 Z2350 48),Z3799,(R Z6982 u89 89)⟩,⟨(R u32 Z1530 32),Z2749,Z4957,(R (R (R Z7437 u77 77) u89 89) u105 105)⟩⟩,⟨⟨⟨(R u75 (R u73 Z551 73) 75),(R Z7697 u89 89),(R u75 (R u73 Z551 73) 75),(R u75 (R u73 Z551 73) 75)⟩,Z1865,Z3166,Z5290⟩,⟨Z1016,(R u112 Z2064 112),Z3524,(R Z6510 u89 89)⟩,⟨(R u57 Z1261 57),(R u48 Z2405 48),Z3860,(R Z7118 u89 89)⟩,⟨(R u32 Z1578 32),Z2795,Z5072,(R Z7494 u105 105)⟩⟩⟩,⟨⟨⟨⟨(R (R Z189 u66 66) u67 67),(R Z7548 u105 105),(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,(R u96 Z1643 96),Z2864,Z5144⟩,⟨⟨Z694,(R Z7748 u105 105),Z694,Z694⟩,Z1954,(R u112 (R u96 Z3306 96) 112),Z5733⟩,⟨(R (R (R Z1065 u5 5) u17 17) u53 53),(R u48 Z2249 48),Z3635,(R Z6807 u89 89)⟩,⟨(R u32 Z1432 32),(R u112 Z2476 112),Z4751,(R (R (R Z7227 u74 74) u85 85) u89 89)⟩⟩,⟨⟨⟨(R u3 Z305 3),(R Z7613 u105 105),(R u3 Z305 3),(R u3 Z305 3)⟩,(R (R Z1759 u97 97) u114 114),(R u122 (R (R Z2996 u114 114) u121 121) 122),Z5211⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z7819 u105 105),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,Z1990,Z3399,(R Z6110 u77 77)⟩,⟨(R Z1145 u85 85),Z2311,Z3733,Z6851⟩,⟨Z1484,(R (R Z2676 u114 114) u115 115),Z4857,(R (R Z7400 u77 77) u89 89)⟩⟩,⟨⟨⟨Z380,(R (R Z7667 u85 85) u105 105),Z380,Z380⟩,Z1845,Z3105,Z5260⟩,⟨Z936,Z2023,Z3467,(R Z6326 u77 77)⟩,⟨(R u32 Z1209 32),(R u48 Z2361 48),Z3818,(R Z6991 u89 89)⟩,⟨(R u32 Z1534 32),(R (R Z2756 u50 50) u53 53),Z5059,(R (R Z7443 u77 77) u89 89)⟩⟩,⟨⟨⟨(R Z588 u11 11),(R Z7701 u89 89),(R Z588 u11 11),(R Z588 u11 11)⟩,Z1871,Z3182,Z5304⟩,⟨Z1021,(R u112 Z2071 112),Z3533,Z6606⟩,⟨(R Z1333 u58 58),(R u48 Z2411 48),Z3864,(R Z7122 u89 89)⟩,⟨(R u32 Z1582 32),(R (R Z2810 u51 51) u53 53),Z5093,(R Z7512 u89 89)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z92 1) 3),(R Z7517 u89 89),(R u3 (R u1 Z92 1) 3),(R u3 (R u1 Z92 1) 3)⟩,(R u96 Z1605 96),(R u117 Z2817 117),Z5104⟩,⟨⟨Z622,(R Z7708 u89 89),Z622,Z622⟩,(R (R Z1919 u69 69) u97 97),(R Z3233 u59 59),Z5368⟩,⟨Z1027,Z2136,Z3591,Z6698⟩,⟨(R u75 Z1394 75),(R u112 Z2436 112),Z3875,(R Z7138 u105 105)⟩⟩,⟨⟨⟨Z261,(R Z7579 u89 89),Z261,Z261⟩,(R u96 Z1649 96),Z2891,Z5160⟩,⟨⟨(R Z723 u74 74),Z7770,(R Z723 u74 74),(R Z723 u74 74)⟩,Z1966,Z3328,Z5749⟩,⟨Z1102,(R u112 Z2273 112),Z3663,(R Z6829 u89 89)⟩,⟨(R u96 Z1451 96),(R u112 Z2487 112),Z4775,(R (R Z7243 u74 74) u89 89)⟩⟩,⟨⟨⟨Z346,(R (R Z7635 u85 85) u89 89),Z346,Z346⟩,(R u3 Z1772 3),(R u123 Z3044 123),Z5224⟩,⟨(R u112 (R u96 Z819 96) 112),Z1999,Z3439,(R Z6294 u77 77)⟩,⟨Z1164,Z2318,Z3759,(R Z6868 u105 105)⟩,⟨(R (R Z1515 u77 77) u89 89),(R u117 (R u113 Z2712 113) 117),Z4904,(R (R (R Z7423 u77 77) u85 85) u89 89)⟩⟩,⟨⟨⟨Z471,(R Z7688 u89 89),Z471,Z471⟩,Z1853,(R u57 Z3117 57),Z5265⟩,⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z2029,Z3495,(R Z6424 u105 105)⟩,⟨(R u96 Z1232 96),(R u112 Z2376 112),Z3827,(R Z7084 u89 89)⟩,⟨(R u96 Z1558 96),(R u117 Z2769 117),Z5065,(R (R Z7461 u77 77) u105 105)⟩⟩⟩,⟨⟨⟨⟨Z141,Z7527,Z141,Z141⟩,(R u32 Z1628 32),(R u117 Z2827 117),Z5127⟩,⟨⟨(R (R Z643 u5 5) u9 9),(R (R Z7714 u89 89) u105 105),(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,Z1930,(R u123 Z3250 123),Z5479⟩,⟨Z1031,(R u122 Z2176 122),Z3616,(R Z6741 u105 105)⟩,⟨(R u123 (R u75 Z1405 75) 123),(R u48 Z2461 48),Z3879,(R Z7154 u105 105)⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),(R Z7583 u89 89),(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,(R u96 Z1655 96),(R u57 (R u49 Z2913 49) 57),Z5183⟩,⟨⟨(R Z747 u11 11),(R Z7781 u105 105),(R Z747 u11 11),(R Z747 u11 11)⟩,Z1970,Z3337,(R Z5895 u77 77)⟩,⟨Z1121,(R u112 Z2285 112),Z3670,(R Z6833 u89 89)⟩,⟨Z1471,(R (R Z2650 u50 50) u51 51),Z4783,(R (R Z7258 u74 74) u105 105)⟩⟩,⟨⟨⟨(R Z351 u67 67),(R (R Z7639 u85 85) u89 89),(R Z351 u67 67),(R Z351 u67 67)⟩,(R (R (R Z1814 u67 67) u97 97) u115 115),(R u123 (R (R Z3051 u115 115) u121 121) 123),Z5234⟩,⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z2014,Z3452,(R (R Z6306 u77 77) u89 89)⟩,⟨Z1191,(R (R Z2346 u77 77) u105 105),Z3764,(R Z6960 u89 89)⟩,⟨(R u32 Z1521 32),(R u117 (R u113 Z2724 113) 117),Z4926,(R (R Z7434 u77 77) u89 89)⟩⟩,⟨⟨⟨(R u75 (R u73 Z542 73) 75),(R Z7692 u89 89),(R u75 (R u73 Z542 73) 75),(R u75 (R u73 Z542 73) 75)⟩,Z1859,(R u117 Z3133 117),Z5280⟩,⟨Z993,(R u48 Z2050 48),Z3519,(R Z6478 u85 85)⟩,⟨(R u96 Z1242 96),(R u48 Z2402 48),Z3854,(R (R Z7107 u85 85) u89 89)⟩,⟨(R u32 Z1574 32),Z2780,Z5069,(R (R Z7473 u77 77) u105 105)⟩⟩⟩,⟨⟨⟨⟨Z186,(R Z7539 u105 105),Z186,Z186⟩,(R u32 Z1638 32),Z2841,Z5140⟩,⟨⟨Z678,(R Z7729 u89 89),Z678,Z678⟩,Z1948,(R u48 (R u32 Z3283 32) 48),Z5712⟩,⟨Z1041,(R u123 Z2232 123),Z3620,(R (R Z6786 u77 77) u105 105)⟩,⟨(R u32 Z1425 32),(R u48 Z2471 48),Z3883,(R (R Z7204 u74 74) u89 89)⟩⟩,⟨⟨⟨(R Z297 u69 69),(R Z7598 u105 105),(R Z297 u69 69),(R Z297 u69 69)⟩,(R (R (R Z1736 u2 2) u33 33) u50 50),(R u122 Z2991 122),Z5197⟩,⟨⟨(R u75 Z768 75),(R Z7799 u105 105),(R u75 Z768 75),(R u75 Z768 75)⟩,Z1976,Z3394,Z6030⟩,⟨Z1139,Z2305,Z3701,(R Z6841 u105 105)⟩,⟨Z1480,Z2673,Z4811,(R (R Z7272 u74 74) u105 105)⟩⟩,⟨⟨⟨Z377,(R Z7654 u85 85),Z377,Z377⟩,Z1821,(R Z3078 u58 58),Z5253⟩,⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z2019,Z3462,(R Z6318 u77 77)⟩,⟨(R Z1196 u85 85),(R u48 Z2351 48),Z3810,(R Z6983 u89 89)⟩,⟨(R u32 Z1531 32),Z2750,Z4961,(R (R Z7438 u77 77) u89 89)⟩⟩,⟨⟨⟨(R u75 (R u73 Z554 73) 75),(R (R Z7698 u89 89) u105 105),(R u75 (R u73 Z554 73) 75),(R u75 (R u73 Z554 73) 75)⟩,Z1866,(R Z3179 u58 58),Z5293⟩,⟨Z1017,(R u112 Z2065 112),Z3525,(R Z6576 u105 105)⟩,⟨(R (R Z1275 u9 9) u17 17),(R u48 Z2407 48),Z3861,(R Z7119 u89 89)⟩,⟨(R u32 Z1579 32),Z2796,Z5077,(R (R Z7501 u85 85) u89 89)⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),(R Z7551 u105 105),(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,(R u96 Z1644 96),Z2865,Z5145⟩,⟨⟨Z695,(R Z7749 u105 105),Z695,Z695⟩,Z1955,(R u112 (R u96 Z3309 96) 112),Z5743⟩,⟨(R (R (R Z1067 u5 5) u17 17) u53 53),(R u48 Z2255 48),Z3637,(R Z6811 u105 105)⟩,⟨(R u96 Z1440 96),(R u112 Z2478 112),Z4757,(R (R (R Z7231 u74 74) u85 85) u105 105)⟩⟩,⟨⟨⟨Z308,(R Z7614 u105 105),Z308,Z308⟩,(R (R (R Z1761 u66 66) u97 97) u114 114),(R u122 (R (R Z2997 u114 114) u121 121) 122),Z5217⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z7822 u105 105),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,Z1992,Z3433,Z6166⟩,⟨Z1147,Z2312,Z3735,(R Z6856 u105 105)⟩,⟨Z1485,(R (R Z2677 u114 114) u115 115),Z4858,(R Z7402 u77 77)⟩⟩,⟨⟨⟨Z383,(R (R Z7668 u85 85) u105 105),Z383,Z383⟩,Z1846,(R u57 Z3106 57),Z5261⟩,⟨(R u3 Z944 3),Z2024,Z3488,(R Z6330 u77 77)⟩,⟨(R u32 Z1215 32),(R u48 Z2362 48),Z3820,(R Z7002 u105 105)⟩,⟨(R u32 Z1535 32),(R (R Z2757 u50 50) u53 53),Z5060,(R (R Z7446 u77 77) u105 105)⟩⟩,⟨⟨⟨(R Z590 u11 11),(R Z7704 u89 89),(R Z590 u11 11),(R Z590 u11 11)⟩,(R (R (R Z1894 u5 5) u33 33) u53 53),(R Z3184 u58 58),Z5305⟩,⟨Z1022,(R u112 Z2073 112),Z3559,(R Z6635 u105 105)⟩,⟨(R u122 Z1348 122),(R u112 Z2428 112),Z3866,(R Z7123 u89 89)⟩,⟨(R u96 Z1599 96),(R Z2811 u53 53),Z5097,(R Z7513 u89 89)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),(R Z7518 u89 89),(R u3 (R u1 Z100 1) 3),(R u3 (R u1 Z100 1) 3)⟩,(R u96 Z1606 96),Z2821,Z5110⟩,⟨⟨Z628,(R Z7711 u89 89),Z628,Z628⟩,Z1924,(R Z3234 u59 59),Z5455⟩,⟨Z1028,Z2145,Z3613,(R Z6720 u89 89)⟩,⟨(R u123 Z1395 123),(R u112 Z2437 112),Z3876,(R Z7145 u105 105)⟩⟩,⟨⟨⟨Z262,(R Z7580 u89 89),Z262,Z262⟩,(R u96 Z1650 96),Z2892,Z5167⟩,⟨⟨Z738,(R Z7776 u105 105),Z738,Z738⟩,Z1967,Z3331,Z5879⟩,⟨Z1105,(R u112 Z2274 112),Z3665,(R Z6830 u89 89)⟩,⟨(R u96 Z1456 96),Z2628,Z4779,(R (R Z7244 u74 74) u89 89)⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),(R (R (R Z7636 u85 85) u89 89) u105 105),(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,(R u3 Z1774 3),(R u123 (R (R Z3046 u115 115) u121 121) 123),Z5230⟩,⟨(R u112 (R u96 Z822 96) 112),Z2004,Z3446,(R Z6298 u77 77)⟩,⟨Z1167,Z2319,Z3760,(R (R Z6910 u74 74) u105 105)⟩,⟨(R (R (R Z1517 u77 77) u85 85) u89 89),(R u117 (R u113 Z2713 113) 117),Z4910,(R (R Z7425 u77 77) u85 85)⟩⟩,⟨⟨⟨Z472,(R Z7689 u89 89),Z472,Z472⟩,Z1854,(R u57 Z3118 57),Z5266⟩,⟨(R (R (R Z986 u67 67) u81 81) u115 115),(R u48 Z2039 48),Z3496,Z6446⟩,⟨(R u96 Z1235 96),(R u112 Z2385 112),Z3829,(R Z7088 u105 105)⟩,⟨(R u96 Z1559 96),Z2774,Z5066,(R (R Z7468 u77 77) u105 105)⟩⟩⟩,⟨⟨⟨⟨(R u3 Z146 3),Z7530,(R u3 Z146 3),(R u3 Z146 3)⟩,(R u32 Z1629 32),(R u117 Z2828 117),Z5133⟩,⟨⟨Z671,(R (R Z7717 u89 89) u105 105),Z671,Z671⟩,Z1931,Z3261,Z5537⟩,⟨Z1036,(R u122 Z2179 122),Z3617,(R (R Z6753 u74 74) u89 89)⟩,⟨(R u123 (R u75 Z1406 75) 123),(R u48 Z2462 48),Z3880,(R Z7157 u105 105)⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),(R Z7584 u89 89),(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,(R u96 Z1658 96),(R u122 Z2984 122),Z5184⟩,⟨⟨Z748,Z7787,Z748,Z748⟩,Z1971,Z3339,Z5951⟩,⟨Z1133,(R u112 Z2286 112),Z3675,(R Z6834 u89 89)⟩,⟨Z1472,(R (R Z2651 u50 50) u51 51),Z4802,(R Z7259 u74 74)⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),(R (R Z7642 u85 85) u89 89),(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,(R (R (R Z1815 u67 67) u97 97) u115 115),Z3052,Z5236⟩,⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z2015,Z3455,(R (R Z6307 u77 77) u89 89)⟩,⟨Z1192,(R (R Z2347 u77 77) u105 105),Z3793,(R Z6964 u105 105)⟩,⟨(R u32 Z1522 32),Z2734,Z4932,(R (R Z7435 u77 77) u89 89)⟩⟩,⟨⟨⟨(R u75 Z548 75),(R Z7693 u89 89),(R u75 Z548 75),(R u75 Z548 75)⟩,Z1860,(R Z3154 u121 121),Z5287⟩,⟨Z1005,(R u112 Z2058 112),Z3521,(R Z6500 u89 89)⟩,⟨(R u96 Z1244 96),(R u48 Z2403 48),Z3858,(R Z7109 u85 85)⟩,⟨(R u32 Z1575 32),(R Z2786 u114 114),Z5070,(R Z7482 u77 77)⟩⟩⟩,⟨⟨⟨⟨Z187,(R Z7546 u105 105),Z187,Z187⟩,(R u32 Z1640 32),Z2843,Z5141⟩,⟨⟨Z679,(R Z7734 u105 105),Z679,Z679⟩,Z1950,(R u48 (R u32 Z3284 32) 48),Z5720⟩,⟨Z1044,(R u75 Z2233 75),Z3632,(R Z6795 u89 89)⟩,⟨(R u32 Z1430 32),(R u112 Z2472 112),Z3885,(R (R Z7216 u74 74) u89 89)⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R Z7605 u105 105),(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R (R (R Z1737 u2 2) u33 33) u50 50),(R u122 (R (R Z2993 u114 114) u121 121) 122),Z5203⟩,⟨⟨(R Z774 u77 77),(R Z7802 u105 105),(R Z774 u77 77),(R Z774 u77 77)⟩,Z1977,Z3395,(R Z6042 u77 77)⟩,⟨Z1140,Z2308,Z3703,Z6842⟩,⟨Z1482,Z2674,Z4812,(R (R Z7273 u74 74) u105 105)⟩⟩,⟨⟨⟨Z378,(R Z7659 u85 85),Z378,Z378⟩,Z1822,(R u123 (R u122 Z3080 122) 123),Z5258⟩,⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z2021,Z3464,(R (R Z6322 u77 77) u105 105)⟩,⟨(R Z1198 u85 85),(R u48 Z2352 48),Z3813,(R (R Z6985 u89 89) u105 105)⟩,⟨(R u32 Z1532 32),Z2754,Z5007,(R (R Z7439 u77 77) u89 89)⟩⟩,⟨⟨⟨(R u75 (R Z563 u67 67) 75),(R Z7699 u89 89),(R u75 (R Z563 u67 67) 75),(R u75 (R Z563 u67 67) 75)⟩,Z1869,(R Z3180 u58 58),Z5298⟩,⟨Z1018,(R u112 Z2067 112),Z3528,Z6598⟩,⟨Z1307,(R u48 Z2408 48),Z3862,(R Z7120 u89 89)⟩,⟨(R u32 Z1580 32),(R (R Z2808 u51 51) u53 53),Z5083,(R Z7502 u85 85)⟩⟩⟩,⟨⟨⟨⟨(R (R Z191 u66 66) u67 67),(R (R Z7567 u85 85) u89 89),(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,(R u96 Z1645 96),Z2866,Z5146⟩,⟨⟨Z697,(R Z7750 u105 105),Z697,Z697⟩,Z1957,(R u112 (R u96 Z3310 96) 112),Z5744⟩,⟨(R (R (R Z1068 u5 5) u17 17) u53 53),(R u48 Z2260 48),Z3639,(R (R Z6818 u85 85) u89 89)⟩,⟨(R u96 Z1444 96),(R u112 Z2480 112),Z4763,(R (R Z7239 u74 74) u89 89)⟩⟩,⟨⟨⟨Z309,(R Z7617 u105 105),Z309,Z309⟩,(R (R (R Z1762 u66 66) u97 97) u114 114),(R u123 Z3031 123),Z5220⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z7823 u105 105),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,Z1993,Z3434,(R (R Z6174 u74 74) u77 77)⟩,⟨Z1148,Z2313,Z3741,(R Z6863 u105 105)⟩,⟨Z1486,(R (R Z2678 u114 114) u115 115),Z4894,(R (R Z7404 u77 77) u105 105)⟩⟩,⟨⟨⟨Z403,(R (R Z7669 u85 85) u105 105),Z403,Z403⟩,Z1847,Z3108,Z5262⟩,⟨(R u3 Z953 3),Z2026,Z3489,(R Z6334 u77 77)⟩,⟨(R u32 Z1218 32),(R u48 Z2363 48),Z3823,Z7003⟩,⟨(R u96 Z1546 96),(R (R Z2759 u50 50) u53 53),Z5062,(R (R Z7454 u77 77) u105 105)⟩⟩,⟨⟨⟨Z591,(R (R Z7705 u89 89) u105 105),Z591,Z591⟩,(R (R (R Z1896 u5 5) u33 33) u53 53),(R u122 Z3191 122),Z5306⟩,⟨Z1023,(R u112 Z2074 112),Z3566,(R Z6638 u105 105)⟩,⟨(R u122 Z1351 122),(R u112 Z2432 112),Z3868,(R Z7124 u89 89)⟩,⟨(R u96 Z1600 96),(R (R Z2813 u51 51) u53 53),Z5100,(R Z7514 u89 89)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16307 ok16307)
