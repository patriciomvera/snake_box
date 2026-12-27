import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s30818 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3244363) (lf 90119) (lf 90119)) (node (lf 1351717) (lf 7822230227550390878248) (lf 1351717) (lf 1351717)) (node (lf 117661570228418) (lf 108862456250418) (lf 117661570228418) (lf 117661570228418)) (node (lf 136355549839528) (lf 1107975676206366756) (lf 136355549839528) (lf 136355549839528))) (node (node (lf 13624270987) (lf 1144021519950659638) (lf 13624270987) (lf 13624270987)) (node (lf 15906218149) (lf 9372026953419035902006) (lf 15906218149) (lf 15906218149)) (node (lf 8707854107422429315212) (lf 630578722004631560) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 136905641320661) (lf 134153975529546) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 82209907429036952849072140) (lf 7822230218754297856024) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 135802102669479) (lf 10805641224) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076798002144061472918) (lf 134149814779916) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 9298289549712696230074)) (node (node (lf 50031738740763) (lf 7600896313666168111132) (lf 50031738740763) (lf 50031738740763)) (node (lf 4228309039) (lf 882794047717539862) (lf 4228309039) (lf 4228309039)) (node (lf 14967070935) (lf 108861718052886) (lf 14967070935) (lf 14967070935)) (lf 3522833))) (node (node (node (lf 1006706695) (lf 3244397) (lf 1006706695) (lf 1006706695)) (node (lf 1026919682631049348) (lf 9371909854331165917228) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 14564270277) (lf 17248583748) (lf 14564270277) (lf 14564270277)) (node (lf 1639378441600868396) (lf 135251071254566) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 9887797121270329483274) (lf 8043483056850111528976) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 855780697969049742) (lf 9372081006510169096264) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 122609439662223) (lf 882780298319118344) (lf 122609439662223) (lf 122609439662223)) (lf 9298276040562678857908)) (node (node (lf 151736094523416) (lf 8043735262827291246616) (lf 151736094523416) (lf 151736094523416)) (node (lf 8120639529) (lf 1157515273583230988) (lf 8120639529) (lf 8120639529)) (node (lf 16711885001) (lf 7231862345302922264590) (lf 16711885001) (lf 16711885001)) (lf 9445872513899808129212)) (node (node (lf 120409073868947) (lf 8855419025868775440412) (lf 120409073868947) (lf 120409073868947)) (node (lf 516145) (lf 882794047985975322) (lf 516145) (lf 516145)) (node (lf 1056849) (lf 91269800181786) (lf 1056849) (lf 1056849)) (lf 3391773))) (node (node (node (lf 22541666230281) (lf 3375481) (lf 22541666230281) (lf 22541666230281)) (node (lf 101716168335525) (lf 9371900848231422787630) (lf 101716168335525) (lf 101716168335525)) (node (lf 8043708269824413548682) (lf 1157554860163170378) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 9298240007368016167116) (lf 901170) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 7527046280383705464964) (lf 7822320286348798918672) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16174686353) (lf 9372081009808703979598) (lf 16174686353) (lf 16174686353)) (node (lf 14027448521) (lf 135249057988616) (lf 14027448521) (lf 14027448521)) (lf 140204310421687)) (node (node (lf 87421443301523) (lf 7822131141761518780444) (lf 87421443301523) (lf 87421443301523)) (node (lf 67624193450011) (lf 1107974028415385612) (lf 67624193450011) (lf 67624193450011)) (node (lf 1126021967399051466) (lf 9076680867865308987406) (lf 1126021967399051466) (lf 1126021967399051466)) (lf 1056889)) (node (node (lf 846764701413228684) (lf 6862999530218191224862) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 2105529) (lf 1157532867380150308) (lf 2105529) (lf 2105529)) (node (lf 9445732885817342951584) (lf 129752707727386) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3457325))) (node (node (node (lf 900812294115631236) (lf 3441021) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 15772115119) (lf 9371864822732938641460) (lf 15772115119) (lf 15772115119)) (node (lf 114912724082885) (lf 17248993398) (lf 114912724082885) (lf 114912724082885)) (node (lf 111225898279995991998988336) (lf 134153572876356) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 81605370723237347941498886) (lf 6862900447727854010392) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 1098981675520925860) (lf 88520082333708) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 1098999269854716100) (lf 90169349013516) (lf 1098999269854716100) (lf 1098999269854716100)) (lf 69827377979483)) (node (node (lf 3825410071) (lf 7379481341585722294300) (lf 3825410071) (lf 3825410071)) (node (lf 4094009373) (lf 17248141326) (lf 4094009373) (lf 4094009373)) (node (lf 14832853205) (lf 7231862349700968775702) (lf 14832853205) (lf 14832853205)) (lf 3482023)) (node (node (lf 87421577519247) (lf 9150422816960100646942) (lf 87421577519247) (lf 87421577519247)) (node (lf 117111478853765) (lf 891803996489564198) (lf 117111478853765) (lf 117111478853765)) (node (lf 15369543845) (lf 7305793448880598712356) (lf 15369543845) (lf 15369543845)) (lf 3473729)))) (node (node (node (node (lf 1597573) (lf 3391821) (lf 1597573) (lf 1597573)) (node (lf 160531650773029) (lf 8043618178033072422952) (lf 160531650773029) (lf 160531650773029)) (node (lf 12101460473106039095304) (lf 129753177489458) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 16846266603) (lf 91266847490086) (lf 16846266603) (lf 16846266603))) (node (node (lf 1155085) (lf 1144052856904466556) (lf 1155085) (lf 1155085)) (node (lf 97318390243469) (lf 8043699252721969889338) (lf 97318390243469) (lf 97318390243469)) (node (lf 61028197556295) (lf 7231799291609604079624) (lf 61028197556295) (lf 61028197556295)) (node (lf 139104933028069) (lf 15838593132) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 97316511015053) (lf 9297969744653746339864) (lf 97316511015053) (lf 97316511015053)) (node (lf 855785096552431766) (lf 88519813742600) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 8120901717) (lf 9003074034455920082956) (lf 8120901717) (lf 8120901717)) (lf 68727329366109)) (node (node (lf 10404369013426366930954) (lf 8855274910680699322396) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 12819325111) (lf 1062938032812687382) (lf 12819325111) (lf 12819325111)) (node (lf 14967038159) (lf 129752439291926) (lf 14967038159) (lf 14967038159)) (lf 3326229))) (node (node (node (lf 1543626759) (lf 3342703) (lf 1543626759) (lf 1543626759)) (node (lf 3691307015) (lf 9372080991117006307372) (lf 3691307015) (lf 3691307015)) (node (lf 1663051) (lf 1157559257807093828) (lf 1663051) (lf 1663051)) (node (lf 132507057873069) (lf 891820483057057842) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 112710479093899) (lf 7526983229984559317008) (lf 112710479093899) (lf 112710479093899)) (node (lf 3288670225) (lf 8855419052257054507084) (lf 3288670225) (lf 3288670225)) (node (lf 999913480378728590) (lf 8707745983091911983112) (lf 999913480378728590) (lf 999913480378728590)) (lf 69827109511223)) (node (node (lf 1237015) (lf 9371909843336049639448) (lf 1237015) (lf 1237015)) (node (lf 12416639129) (lf 882794047046451212) (lf 12416639129) (lf 12416639129)) (node (lf 51133398212635) (lf 91268994875406) (lf 51133398212635) (lf 51133398212635)) (lf 69826975227999)) (node (node (lf 8043618172539944263818) (lf 9372026939125384740892) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 96718788214909369626001440) (lf 1157536165243994138) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1827025) (lf 10335174682) (lf 1827025) (lf 1827025)) (lf 3490079))) (node (node (node (lf 9740061028098951421958) (lf 3473785) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 11879653543) (lf 9298140893534214635566) (lf 11879653543) (lf 11879653543)) (node (lf 1679437) (lf 1107996569813041226) (lf 1679437) (lf 1679437)) (node (lf 9298226494919463764140) (lf 1099008059235991602) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1171471) (lf 9371927853336512643088) (lf 1171471) (lf 1171471)) (node (lf 168229171789875) (lf 9298239994716249522262) (lf 168229171789875) (lf 168229171789875)) (node (lf 16174948557) (lf 5682236762817187397644) (lf 16174948557) (lf 16174948557)) (lf 1144050661371822262)) (node (node (lf 118208171548823) (lf 9150296715071022415900) (lf 118208171548823) (lf 118208171548823)) (node (lf 16845873339) (lf 1157509776159227918) (lf 16845873339) (lf 16845873339)) (node (lf 1126020867820175514) (lf 9076689875064563744782) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 2105593)) (node (node (lf 1302559) (lf 8043591150937750011934) (lf 1302559) (lf 1302559)) (node (lf 9445588753034933305504) (lf 11007172644) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1990891) (lf 1098962979259269146) (lf 1990891) (lf 1990891)) (lf 3195187))) (node (node (node (lf 1006739467) (lf 3359103) (lf 1006739467) (lf 1006739467)) (node (lf 128655344124042) (lf 9298113875234985246772) (lf 128655344124042) (lf 128655344124042)) (node (lf 130305886871749) (lf 1157559260491448428) (lf 130305886871749) (lf 130305886871749)) (node (lf 16175177905) (lf 111063962566726) (lf 16175177905) (lf 16175177905))) (node (node (lf 96217938911371) (lf 6641584554839210524696) (lf 96217938911371) (lf 96217938911371)) (node (lf 1098981675520925860) (lf 725156514947497992) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 134155184283844) (lf 882782497342373900) (lf 134155184283844) (lf 134155184283844)) (lf 1702428837122097210)) (node (node (lf 828750302635278472) (lf 7379508363183486566428) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12685107373) (lf 141296774529038) (lf 12685107373) (lf 12685107373)) (node (lf 14832804045) (lf 738672809643114518) (lf 14832804045) (lf 14832804045)) (lf 3211529)) (node (node (lf 8191210140627843104918) (lf 8043699237328807100446) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8412670172896167502018) (lf 11141128230) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 974919) (lf 9076680879959936892964) (lf 974919) (lf 974919)) (lf 3178821)))) (node (node (node (node (lf 106662426919044) (lf 3375457) (lf 106662426919044) (lf 106662426919044)) (node (lf 125905692598437) (lf 9371864816135868874792) (lf 125905692598437) (lf 125905692598437)) (node (lf 13490512069) (lf 141303619682354) (lf 13490512069) (lf 13490512069)) (node (lf 2056427) (lf 108862791794726) (lf 2056427) (lf 2056427))) (node (node (lf 42333143932939) (lf 6715299469142098378768) (lf 42333143932939) (lf 42333143932939)) (node (lf 1433647) (lf 8855419042361449857082) (lf 1433647) (lf 1433647)) (node (lf 61028197523471) (lf 7305604282303086018568) (lf 61028197523471) (lf 61028197523471)) (node (lf 139104664461525) (lf 16375513198) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 7674638256168252850312) (lf 7896026202248525037592) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 9076653869361651826838) (lf 1157560353292206088) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8120901657) (lf 82472901722126) (lf 8120901657) (lf 8120901657)) (lf 114852675792889672658288700)) (node (node (lf 120407194837147) (lf 8043681221830785957916) (lf 120407194837147) (lf 120407194837147)) (node (lf 12819292335) (lf 1157559254720086038) (lf 12819292335) (lf 12819292335)) (node (lf 14966972575) (lf 137449020801046) (lf 14966972575) (lf 14966972575)) (lf 3424537))) (node (node (node (lf 4764917767) (lf 3457393) (lf 4764917767) (lf 4764917767)) (node (lf 11678318759) (lf 9371756733043346669614) (lf 11678318759) (lf 11678318759)) (node (lf 1486237360156401674) (lf 909835987185123398) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 139104396091621) (lf 1098986069003108402) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 95118293082253) (lf 7527028265980833103888) (lf 95118293082253) (lf 95118293082253)) (node (lf 11879702697) (lf 9298239989218691383372) (lf 11879702697) (lf 11879702697)) (node (lf 5436465169) (lf 108860778528776) (lf 5436465169) (lf 5436465169)) (lf 69826975031351)) (node (node (lf 30238247673863) (lf 6198817663272125448220) (lf 30238247673863) (lf 30238247673863)) (node (lf 12416524441) (lf 1157536164304470028) (lf 12416524441) (lf 12416524441)) (node (lf 67626072629275) (lf 9529868302) (lf 67626072629275) (lf 67626072629275)) (lf 1153061709118619870)) (node (node (lf 1946378253) (lf 6862945487022662680606) (lf 1946378253) (lf 1946378253)) (node (lf 1564833) (lf 1157554856941944858) (lf 1564833) (lf 1564833)) (node (lf 1810641) (lf 107762474844186) (lf 1810641) (lf 1810641)) (lf 3309861))) (node (node (node (lf 92919001325701) (lf 3219847) (lf 92919001325701) (lf 92919001325701)) (node (lf 11879653541) (lf 9372080992216517935150) (lf 11879653541) (lf 11879653541)) (node (lf 42336231399437) (lf 15838748780) (lf 42336231399437) (lf 42336231399437)) (node (lf 69826572574799) (lf 108864805060676) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 43431850270727) (lf 6346382606463792283672) (lf 43431850270727) (lf 43431850270727)) (node (lf 64324987412517) (lf 9372026973210245202010) (lf 64324987412517) (lf 64324987412517)) (node (lf 16174948497) (lf 7231799293808627335180) (lf 16174948497) (lf 16174948497)) (lf 113643749955258445950812216)) (node (node (lf 118209782145171) (lf 6862945485923151052828) (lf 118209782145171) (lf 118209782145171)) (node (lf 1126004373065261210) (lf 88520215904270) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 6241869901) (lf 134149948997646) (lf 6241869901) (lf 6241869901)) (lf 3227907)) (node (node (lf 34636696870927) (lf 9371765731446508404766) (lf 34636696870927) (lf 34636696870927)) (node (lf 1613893) (lf 90170758905892) (lf 1613893) (lf 1613893)) (node (lf 2007269) (lf 7231871364596804927524) (lf 2007269) (lf 2007269)) (lf 3326259))) (node (node (node (lf 5033287691) (lf 878288799225069596) (lf 5033287691) (lf 5033287691)) (node (lf 59926403915789) (lf 9372080995515052818484) (lf 59926403915789) (lf 59926403915789)) (node (lf 130305886871693) (lf 141303619682414) (lf 130305886871693) (lf 130305886871693)) (node (lf 16846348531) (lf 134153707094086) (lf 16846348531) (lf 16846348531))) (node (node (lf 927828394321764490) (lf 6641602569237720039448) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 34638307680279) (lf 725164211529007112) (lf 34638307680279) (lf 34638307680279)) (node (lf 135804250415303) (lf 7453376395475658784780) (lf 135804250415303) (lf 135804250415303)) (lf 139105067229403)) (node (node (lf 972878685320454280) (lf 9371756723147742019612) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 12685058205) (lf 1125988427059118094) (lf 12685058205) (lf 12685058205)) (node (lf 14832738461) (lf 8707610882799672016918) (lf 14832738461) (lf 14832738461)) (lf 3326221)) (node (node (lf 270367) (lf 8043744273325080887326) (lf 270367) (lf 270367)) (node (lf 8412670172895966150788) (lf 91270270533670) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16711983305) (lf 8707773020082839044132) (lf 16711983305) (lf 16711983305)) (lf 3293509)))) (node (node (node (node (lf 11074117765) (lf 3490145) (lf 11074117765) (lf 11074117765)) (node (lf 810742502202318980) (lf 9371765739143089799212) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 14564270279) (lf 1157533969039278148) (lf 14564270279) (lf 14564270279)) (node (lf 68727060930605) (lf 8707773021182350671910) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 42334217707533) (lf 8043465042451602014224) (lf 42334217707533) (lf 42334217707533)) (node (lf 12819226791) (lf 9372026955618059157562) (lf 12819226791) (lf 12819226791)) (node (lf 114912858267791) (lf 7453223270889304653832) (lf 114912858267791) (lf 114912858267791)) (node (lf 9298276040563618513076) (lf 137455329034356) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 3557007385) (lf 7600977376260437671960) (lf 3557007385) (lf 3557007385)) (node (lf 8120639543) (lf 1157507577001721868) (lf 8120639543) (lf 8120639543)) (node (lf 14564384921) (lf 7305604285601620901902) (lf 14564384921) (lf 14564384921)) (lf 139105067245757)) (node (node (lf 120409073885339) (lf 8043708243428550230044) (lf 120409073885339) (lf 120409073885339)) (node (lf 17114325167) (lf 738678859909857306) (lf 17114325167) (lf 17114325167)) (node (lf 761945) (lf 7453223280784909303834) (lf 761945) (lf 761945)) (lf 3195163))) (node (node (node (lf 22541129293831) (lf 3178869) (lf 22541129293831) (lf 22541129293831)) (node (lf 22542605918217) (lf 9150404811357684154414) (lf 22542605918217) (lf 22542605918217)) (node (lf 113813212455051) (lf 108862456578118) (lf 113813212455051) (lf 113813212455051)) (node (lf 139104127590605) (lf 108859033698354) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 112711552835717) (lf 7822230214356251344912) (lf 112711552835717) (lf 112711552835717)) (node (lf 11879686289) (lf 8855392031758801862734) (lf 11879686289) (lf 11879686289)) (node (lf 7583965257) (lf 909801898902110216) (lf 7583965257) (lf 7583965257)) (lf 140204444672215)) (node (node (lf 10256632915856673923078) (lf 6862900449926877265948) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 1531963) (lf 1157554856002420748) (lf 1531963) (lf 1531963)) (node (lf 138003676356811) (lf 7305793436785970806798) (lf 138003676356811) (lf 138003676356811)) (lf 1153061708849987774)) (node (node (lf 51129237069837) (lf 8043555122140730982430) (lf 51129237069837) (lf 51129237069837)) (node (lf 1548449) (lf 747687708901818404) (lf 1548449) (lf 1548449)) (node (lf 2105561) (lf 9002902905366661087258) (lf 2105561) (lf 2105561)) (lf 3506473))) (node (node (node (lf 110512261177481) (lf 3342715) (lf 110512261177481) (lf 110512261177481)) (node (lf 12550791341) (lf 7822257255745224917044) (lf 12550791341) (lf 12550791341)) (node (lf 59928551661581) (lf 16375881844) (lf 59928551661581) (lf 59928551661581)) (node (lf 8523735087) (lf 909834884250943556) (lf 8523735087) (lf 8523735087))) (node (node (lf 25840603750411) (lf 8043483061248158040088) (lf 25840603750411) (lf 25840603750411)) (node (lf 93091568025198314593337380) (lf 9372081028500401651824) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 7852499029) (lf 7305604284502109274124) (lf 7852499029) (lf 7852499029)) (lf 16712130777)) (node (node (lf 963870386419859607) (lf 6862963500321660567580) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 4094124061) (lf 909815644944941070) (lf 4094124061) (lf 4094124061)) (node (lf 6241820701) (lf 9003074035555431710734) (lf 6241820701) (lf 6241820701)) (lf 3326211)) (node (node (lf 86441664234464075638292494) (lf 7822257243650597011486) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 178126521466949) (lf 1157560355171254308) (lf 178126521466949) (lf 178126521466949)) (node (lf 15906676933) (lf 9002758795676143108132) (lf 15906676933) (lf 15906676933)) (lf 3350935))) (node (node (node (lf 1155211) (lf 878304192522305566) (lf 1155211) (lf 1155211)) (node (lf 11879686285) (lf 9371873831031705026614) (lf 11879686285) (lf 11879686285)) (node (lf 8707854109071898132676) (lf 1126035157578367094) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 68727597867061) (lf 1107994367904038982) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 9346855575561) (lf 7527055291976643887128) (lf 9346855575561) (lf 9346855575561)) (node (lf 65424633159703) (lf 882794046778015752) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804116066455) (lf 111060070252556) (lf 135804116066455) (lf 135804116066455)) (lf 9372081034555501134042)) (node (node (lf 50029859676187) (lf 8043600157037493141532) (lf 50029859676187) (lf 50029859676187)) (node (lf 4228341815) (lf 747686058896179222) (lf 4228341815) (lf 4228341815)) (node (lf 6376087583) (lf 82470754467862) (lf 6376087583) (lf 6376087583)) (lf 3408145)) (node (node (lf 1319071) (lf 9371927861033094037534) (lf 1319071) (lf 1319071)) (node (lf 118211393167559) (lf 1157560355305472038) (lf 118211393167559) (lf 118211393167559)) (node (lf 16712081577) (lf 11006754852) (lf 16712081577) (lf 16712081577)) (lf 3490121))))) (node (node (node (node (node (lf 17314168838) (lf 3260747) (lf 17314168838) (lf 17314168838)) (node (lf 29140078370853) (lf 7379517376979811090472) (lf 29140078370853) (lf 29140078370853)) (node (lf 1646665) (lf 111061479538738) (lf 1646665) (lf 1646665)) (node (lf 131956697792680) (lf 882796790993535014) (lf 131956697792680) (lf 131956697792680))) (node (node (lf 1269899) (lf 981891933633462330) (lf 1269899) (lf 1269899)) (node (lf 12684992653) (lf 9372062982216054931510) (lf 12684992653) (lf 12684992653)) (node (lf 8707854109071898083468) (lf 7231763262812585050120) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104664576213) (lf 135253487173706) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 82209907429036952849072136) (lf 7896017195049270280216) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 105015642742935) (lf 17248092168) (lf 105015642742935) (lf 105015642742935)) (node (lf 8120901719) (lf 135249326424076) (lf 8120901719) (lf 8120901719)) (lf 9372076526007534436538)) (node (node (lf 50031738707979) (lf 7822257242551085383708) (lf 50031738707979) (lf 50031738707979)) (node (lf 4228309023) (lf 891801246972297238) (lf 4228309023) (lf 4228309023)) (node (lf 14967070927) (lf 891795196973989910) (lf 14967070927) (lf 14967070927)) (lf 3178773))) (node (node (node (lf 1543577607) (lf 3309933) (lf 1543577607) (lf 1543577607)) (node (lf 1368103) (lf 9298140892434703007788) (lf 1368103) (lf 1368103)) (node (lf 13490495625) (lf 1157554859760517188) (lf 13490495625) (lf 13490495625)) (node (lf 1639371844329504812) (lf 137450094542886) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 9887797121271134789642) (lf 9371648630159615164432) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 3288719377) (lf 8855365009061525962828) (lf 3288719377) (lf 3288719377)) (node (lf 999913480378728646) (lf 9127215112) (lf 999913480378728646) (lf 999913480378728646)) (lf 2023543)) (node (node (lf 151738242007064) (lf 8855392002071987912728) (lf 151738242007064) (lf 151738242007064)) (node (lf 8120639513) (lf 747686058225090572) (lf 8120639513) (lf 8120639513)) (node (lf 14564270233) (lf 7453223274187839537166) (lf 14564270233) (lf 14564270233)) (lf 9445872510601273245884)) (node (node (lf 6862900449933387776138) (lf 9150566931048665137180) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 499769) (lf 1157532866709061658) (lf 499769) (lf 499769)) (node (lf 106390194915959185433296928) (lf 8707610884998695272474) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3440925))) (node (node (node (lf 40133852274697) (lf 3408249) (lf 40133852274697) (lf 40133852274697)) (node (lf 92919941079177) (lf 9150548926545760272430) (lf 92919941079177) (lf 92919941079177)) (node (lf 8634004080183119200394) (lf 111061479833674) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 9298240007368016167084) (lf 16375513138) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 7527046286980976582794) (lf 8043681215233716191248) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 32439284441139) (lf 9372026969911710318676) (lf 32439284441139) (lf 32439284441139)) (node (lf 16174948559) (lf 137448081276936) (lf 16174948559) (lf 16174948559)) (lf 135805995245751)) (node (node (lf 100615582834835) (lf 7895918118056491204636) (lf 100615582834835) (lf 100615582834835)) (node (lf 67623924949019) (lf 1125988426924900364) (lf 67623924949019) (lf 67623924949019)) (node (lf 999920078253801626) (lf 7453376396575170412558) (lf 999920078253801626) (lf 999920078253801626)) (lf 1056881)) (node (node (lf 990895282853224602) (lf 7379508364282998194206) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1450145) (lf 891802896977936420) (lf 1450145) (lf 1450145)) (node (lf 1925349) (lf 10335666202) (lf 1925349) (lf 1925349)) (lf 3506477))) (node (node (node (lf 900812294652502148) (lf 3473789) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 102266259734666) (lf 8043735278220454035508) (lf 102266259734666) (lf 102266259734666)) (node (lf 130306155323595) (lf 16778535034) (lf 130306155323595) (lf 130306155323595)) (node (lf 13577380161132323012656) (lf 135253084520516) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 81605370723245044522893318) (lf 7526983234382605828120) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 134153036562613) (lf 141303082745889) (lf 134153036562613) (lf 134153036562613)) (node (lf 120960776315076) (lf 91268860657676) (lf 120960776315076) (lf 120960776315076)) (lf 69827377979451)) (node (node (lf 5972893719) (lf 8043564128240474112028) (lf 5972893719) (lf 5972893719)) (node (lf 8389107757) (lf 1062938032275816462) (lf 8389107757) (lf 8389107757)) (node (lf 14832853197) (lf 7453223278585886048278) (lf 14832853197) (lf 14832853197)) (lf 3514795)) (node (node (lf 122606218076311) (lf 9297996769550045495326) (lf 122606218076311) (lf 122606218076311)) (node (lf 125908377247941) (lf 909818394999078950) (lf 125908377247941) (lf 125908377247941)) (node (lf 974959) (lf 107763145932836) (lf 974959) (lf 974959)) (lf 3506497)))) (node (node (node (node (lf 1204363) (lf 3457357) (lf 1204363) (lf 1204363)) (node (lf 160532187643941) (lf 7822320299542938452008) (lf 160532187643941) (lf 160532187643941)) (node (lf 12101460473106039078920) (lf 141303082745906) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 15906726091) (lf 107763280150566) (lf 15906726091) (lf 15906726091))) (node (node (lf 15944059559947) (lf 5756068777307456864272) (lf 15944059559947) (lf 15944059559947)) (node (lf 103915460010125) (lf 9298077849736501100602) (lf 103915460010125) (lf 103915460010125)) (node (lf 43435743043599) (lf 82472499068936) (lf 43435743043599) (lf 43435743043599)) (node (lf 139104933028053) (lf 134156257230956) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 114908697043081) (lf 9371756720948718764056) (lf 114908697043081) (lf 114908697043081)) (node (lf 1107989974287311014) (lf 1098966828892192776) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 5973385241) (lf 1098955282677874700) (lf 5973385241) (lf 5973385241)) (lf 68727329366077)) (node (node (lf 10404369013426501148682) (lf 9150422815860589019164) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 12819325103) (lf 1157554856673509398) (lf 12819325103) (lf 12819325103)) (node (lf 17114587351) (lf 10067230742) (lf 17114587351) (lf 17114587351)) (lf 3211543))) (node (node (node (lf 2617368583) (lf 3375473) (lf 2617368583) (lf 2617368583)) (node (lf 10846928735012546469894) (lf 7379508373079091216430) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 1486237360290627659) (lf 1157560357318737988) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 139104127639757) (lf 909834881834975282) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 112711552835723) (lf 7600770206279531741200) (lf 112711552835723) (lf 112711552835723)) (node (lf 7583703081) (lf 9298140910026889052236) (lf 7583703081) (lf 7583703081)) (node (lf 999913480378695822) (lf 9002893888271801679880) (lf 999913480378695822) (lf 999913480378695822)) (lf 8121147447)) (node (node (lf 17044108140551) (lf 9372026936926361485336) (lf 17044108140551) (lf 17044108140551)) (node (lf 16711622839) (lf 1157532865769537548) (lf 16711622839) (lf 16711622839)) (node (lf 67626206978075) (lf 882783596854001678) (lf 67626206978075) (lf 67626206978075)) (lf 115457138711704186634616894)) (node (node (lf 8043618171440365453450) (lf 9372062967922403770396) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1564861) (lf 10805788698) (lf 1564861) (lf 1564861)) (node (lf 2105567) (lf 84669777723418) (lf 2105567) (lf 2105567)) (lf 3178789))) (node (node (node (lf 9740205143287027277830) (lf 3506553) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 101716168335497) (lf 9298239972726016966702) (lf 101716168335497) (lf 101716168335497)) (node (lf 44535388921925) (lf 1157560357721391178) (lf 44535388921925) (lf 44535388921925)) (node (lf 9298240007367613317292) (lf 134148204118066) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 17043571204107) (lf 9372026932528314974224) (lf 17043571204107) (lf 17043571204107)) (node (lf 168229171806259) (lf 9372026971011221946454) (lf 168229171806259) (lf 168229171806259)) (node (lf 14027432081) (lf 7305550241306580729868) (lf 14027432081) (lf 14027432081)) (lf 1117028513516011702)) (node (node (lf 118209782161559) (lf 9297870667660967264284) (lf 118209782161559) (lf 118209782161559)) (node (lf 12819325083) (lf 738678859104550926) (lf 12819325083) (lf 12819325083)) (node (lf 1126021967331803290) (lf 111060204470286) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 2105585)) (node (node (lf 17044242358287) (lf 6863008537417445982238) (lf 17044242358287) (lf 17044242358287)) (node (lf 1614019) (lf 17248321572) (lf 1614019) (lf 1614019)) (node (lf 1925315) (lf 1107970178648227866) (lf 1925315) (lf 1925315)) (lf 3227955))) (node (node (node (lf 1812045835) (lf 3383707) (lf 1812045835) (lf 1812045835)) (node (lf 1417261) (lf 8043744285419708792884) (lf 1417261) (lf 1417261)) (node (lf 112713566560397) (lf 1157560360003092588) (lf 112713566560397) (lf 112713566560397)) (node (lf 1153054011597390000) (lf 909835983762571334) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 113811198697611) (lf 6715371531134182948888) (lf 113811198697611) (lf 113811198697611)) (node (lf 1499191) (lf 1157502079175065608) (lf 1499191) (lf 1499191)) (node (lf 1098999269854716100) (lf 9395650572) (lf 1098999269854716100) (lf 1098999269854716100)) (lf 1702429936633724986)) (node (node (lf 972865490711134344) (lf 7822230220953321111580) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 12685107357) (lf 1098966829294845966) (lf 12685107357) (lf 12685107357)) (node (lf 16980353237) (lf 7231871356900223533078) (lf 16980353237) (lf 16980353237)) (lf 3178765)) (node (node (lf 8191210140627843104910) (lf 9371864810638310735902) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 7822338331541218279556) (lf 17248337958) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 974887) (lf 108862657576996) (lf 974887) (lf 974887)) (lf 3195205)))) (node (node (node (node (lf 9463472261) (lf 3408225) (lf 9463472261) (lf 9463472261)) (node (lf 99517145063557) (lf 9372026945722454507560) (lf 99517145063557) (lf 99517145063557)) (node (lf 110514274869385) (lf 141303753916466) (lf 110514274869385) (lf 110514274869385)) (node (lf 1925323) (lf 891803993067012134) (lf 1925323) (lf 1925323))) (node (node (lf 42334217674763) (lf 7379382255796850196496) (lf 42334217674763) (lf 42334217674763)) (node (lf 61026049777679) (lf 9150566947541339553850) (lf 61026049777679) (lf 61026049777679)) (node (lf 61029271330831) (lf 84671522357256) (lf 61029271330831) (lf 61029271330831)) (node (lf 139104664461493) (lf 16509747310) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 7674638256168252833928) (lf 9371765728147973521432) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1107989974220062870) (lf 1125988426656464904) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 14564384981) (lf 9002686725987477143566) (lf 14564384981) (lf 14564384981)) (lf 114852675792889672121417788)) (node (node (lf 102814874558611) (lf 9371846795140289593372) (lf 102814874558611) (lf 102814874558611)) (node (lf 12819292319) (lf 1157560354231730198) (lf 12819292319) (lf 12819292319)) (node (lf 17114587295) (lf 6125057707475405668378) (lf 17114587295) (lf 17114587295)) (lf 3473689))) (node (node (node (lf 4765048839) (lf 3482023) (lf 4765048839) (lf 4765048839)) (node (lf 12215189671) (lf 7600878309163263246382) (lf 12215189671) (lf 12215189671)) (node (lf 1486237360290619402) (lf 13288874054) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 139104396091597) (lf 1107993268392067122) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 112710479126669) (lf 6715398548333900709904) (lf 112710479126669) (lf 112710479126669)) (node (lf 11879702673) (lf 9372026965513663807564) (lf 11879702673) (lf 11879702673)) (node (lf 5436448841) (lf 891787500392595464) (lf 5436448841) (lf 5436448841)) (lf 140204444672243)) (node (node (lf 47832447000599) (lf 6346391615862070296604) (lf 47832447000599) (lf 47832447000599)) (node (lf 16711622825) (lf 10805673996) (lf 16711622825) (lf 16711622825)) (node (lf 138003542139083) (lf 78072707956750) (lf 138003542139083) (lf 138003542139083)) (lf 1153061709118619838)) (node (node (lf 4093878299) (lf 8043537107742221467678) (lf 4093878299) (lf 4093878299)) (node (lf 2105535) (lf 1098966830100152346) (lf 2105535) (lf 2105535)) (node (lf 2105565) (lf 882790196742488090) (lf 2105565) (lf 2105565)) (lf 3326245))) (node (node (node (lf 110511187370117) (lf 3244411) (lf 110511187370117) (lf 110511187370117)) (node (lf 12416524453) (lf 7822239241346715402292) (lf 12416524453) (lf 12416524453)) (node (lf 59928551710733) (lf 17248911468) (lf 59928551710733) (lf 59928551710733)) (node (lf 69826572574767) (lf 891820485741428804) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 25840603766799) (lf 6862891440528599253016) (lf 25840603766799) (lf 25840603766799)) (node (lf 7852171315) (lf 9372081016405773746266) (lf 7852171315) (lf 7852171315)) (node (lf 1744981) (lf 82472767504396) (lf 1744981) (lf 1744981)) (lf 13872528070710259286072)) (node (node (lf 118209782210711) (lf 7379454319987958022172) (lf 118209782210711) (lf 118209782210711)) (node (lf 1548349) (lf 882794047180668942) (lf 1548349) (lf 1548349)) (node (lf 8389369947) (lf 135249460641806) (lf 8389369947) (lf 8389369947)) (lf 3260675)) (node (node (lf 52228882915343) (lf 7379535385880762466334) (lf 52228882915343) (lf 52228882915343)) (node (lf 46734412161093) (lf 141298250924068) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876165) (lf 7453232293481722200100) (lf 1876165) (lf 1876165)) (lf 3391797))) (node (node (node (lf 5033385995) (lf 878304192388087836) (lf 5033385995) (lf 5033385995)) (node (lf 11068532865974057410572) (lf 8043618185729653817398) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 114912724033677) (lf 135250735710318) (lf 114912724033677) (lf 114912724033677)) (node (lf 137455464251635) (lf 135253218738246) (lf 137455464251635) (lf 137455464251635))) (node (node (lf 927837190414786698) (lf 7527046284777389129752) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 30239992635415) (lf 738678858701897736) (lf 30239992635415) (lf 30239992635415)) (node (lf 119311441649815) (lf 108861046964236) (lf 119311441649815) (lf 119311441649815)) (lf 139105067229371)) (node (node (lf 1269787) (lf 6863008536317934354460) (lf 1269787) (lf 1269787)) (node (lf 16980091061) (lf 725164212468531222) (lf 16980091061) (lf 16980091061)) (node (lf 16980353181) (lf 747680008897871894) (lf 16980353181) (lf 16980353181)) (lf 3211535)) (node (node (lf 270365) (lf 8855419026968287068190) (lf 270365) (lf 270365)) (node (lf 1630279) (lf 1098969579348983846) (lf 1630279) (lf 1630279)) (node (lf 16711983273) (lf 909817292064899108) (lf 16711983273) (lf 16711983273)) (lf 3342661)))) (node (node (node (node (lf 13221601413) (lf 3514795) (lf 13221601413) (lf 13221601413)) (node (lf 1026919682631073957) (lf 8043618180232095678508) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 119310502125705) (lf 13153894433) (lf 119310502125705) (lf 119310502125705)) (node (lf 62129722466349) (lf 129753513033766) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 42334217805837) (lf 5829873768000938803216) (lf 42334217805837) (lf 42334217805837)) (node (lf 11745419407) (lf 9372080998813587701818) (lf 11745419407) (lf 11745419407)) (node (lf 122609439695047) (lf 90169080578056) (lf 122609439695047) (lf 122609439695047)) (node (lf 9298276040563618382004) (lf 137455463252086) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 5704491033) (lf 8043699234030272217112) (lf 5704491033) (lf 5704491033)) (node (lf 3825639449) (lf 725164211797442572) (lf 3825639449) (lf 3825639449)) (node (lf 14564368585) (lf 84671925010446) (lf 14564368585) (lf 14564368585)) (lf 9445872513900345131228)) (node (node (lf 120407194820755) (lf 8043735265026314502172) (lf 120407194820755) (lf 120407194820755)) (node (lf 17114325151) (lf 1157515274522755098) (lf 17114325151) (lf 17114325151)) (node (lf 761937) (lf 90170288537626) (lf 761937) (lf 761937)) (lf 3244315))) (node (node (node (lf 40133315338247) (lf 3277173) (lf 40133315338247) (lf 40133315338247)) (node (lf 10920724719606218145800) (lf 8043618181331607306286) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 120410282221707) (lf 1107994370789785670) (lf 120410282221707) (lf 120410282221707)) (node (lf 139104127590573) (lf 13556596786) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 112711552966797) (lf 7379517363785671557136) (lf 112711552966797) (lf 112711552966797)) (node (lf 16174686381) (lf 9150666037728258162766) (lf 16174686381) (lf 16174686381)) (node (lf 5436416017) (lf 129751499767816) (lf 5436416017) (lf 5436416017)) (lf 140204444672183)) (node (node (lf 10256777031044749778950) (lf 7379409283991684235292) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 67624059232283) (lf 88520082178060) (lf 67624059232283) (lf 67624059232283)) (node (lf 122610245001371) (lf 107761669537806) (lf 122610245001371) (lf 122610245001371)) (lf 2105473)) (node (node (lf 85837127663781805736280076) (lf 6715398556030482104350) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 2105533) (lf 1157516374705487908) (lf 2105533) (lf 2105533)) (node (lf 1777825) (lf 9076689881661633511450) (lf 1777825) (lf 1777825)) (lf 3522857))) (node (node (node (lf 110512261243017) (lf 3375485) (lf 110512261243017) (lf 110512261243017)) (node (lf 11745468555) (lf 8043618184630142189620) (lf 11745468555) (lf 11745468555)) (node (lf 100344237589254090412032012) (lf 16375619700) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 13503584177088541343790) (lf 9076707919149887209540) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 43433863536651) (lf 9371648634557661675544) (lf 43433863536651) (lf 43433863536651)) (node (lf 134702591025317) (lf 9372081032898448162936) (lf 134702591025317) (lf 134702591025317)) (node (lf 7852433477) (lf 84671790792716) (lf 7852433477) (lf 7852433477)) (lf 16712114393)) (node (node (lf 963870386419851410) (lf 8043555121041219354652) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 8389107771) (lf 9529729038) (lf 8389107771) (lf 8389107771)) (node (lf 8389369933) (lf 1107963581578461198) (lf 8389369933) (lf 8389369933)) (lf 3350935)) (node (node (lf 86441664369572614550798358) (lf 7896044219945569435678) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 117111747322053) (lf 141298384650278) (lf 117111747322053) (lf 117111747322053)) (node (lf 15906676901) (lf 9076545771971115532324) (lf 15906676901) (lf 15906676901)) (lf 3375425))) (node (node (node (lf 13624254603) (lf 981891931754414110) (lf 13624254603) (lf 13624254603)) (node (lf 15906250925) (lf 7896161326730020814902) (lf 15906250925) (lf 15906250925)) (node (lf 8117504253868195217548) (lf 7231754255613330292744) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 66528305913909) (lf 9076897071433748742214) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 26939175854093) (lf 7895990173451506008088) (lf 26939175854093) (lf 26939175854093)) (node (lf 93696104703966975552176150) (lf 1157532865501102088) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1108007568621101254) (lf 909804097925365772) (lf 1108007568621101254) (lf 1108007568621101254)) (lf 9372081034555501134010)) (node (node (lf 50031738724379) (lf 9371765730346996776988) (lf 50031738724379) (lf 50031738724379)) (node (lf 4228341807) (lf 1157516373765963798) (lf 4228341807) (lf 4228341807)) (node (lf 8523604055) (lf 7453367393773962166294) (lf 8523604055) (lf 8523604055)) (lf 3440913)) (node (node (lf 1319069) (lf 9372026940224896368670) (lf 1319069) (lf 1319069)) (node (lf 963883583378350274) (lf 1157562554328760358) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 16174882985) (lf 134151425392676) (lf 16174882985) (lf 16174882985)) (lf 3539273))))) (node (node (node (node (node (lf 1138821) (lf 3293515) (lf 1138821) (lf 1138821)) (node (lf 1315079681447624741) (lf 7896026211044618059816) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 48933166964805) (lf 1318962) (lf 48933166964805) (lf 48933166964805)) (node (lf 136354744303784) (lf 909818389160411174) (lf 136354744303784) (lf 136354744303784))) (node (node (lf 13624369291) (lf 1144026468625399884) (lf 13624369291) (lf 13624369291)) (node (lf 15906349229) (lf 9372080996614564446262) (lf 15906349229) (lf 15906349229)) (node (lf 1695823) (lf 78074452492296) (lf 1695823) (lf 1695823)) (node (lf 139104664576181) (lf 137452510462026) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 82209907429036952849055752) (lf 8043591147639215128600) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 135802505322663) (lf 1062938031873163272) (lf 135802505322663) (lf 135802505322663)) (node (lf 5973401625) (lf 137448349712396) (lf 5973401625) (lf 5973401625)) (lf 2072701)) (node (node (lf 10404224882845128286218) (lf 7896044218846057807900) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 4228243487) (lf 10805755926) (lf 4228243487) (lf 4228243487)) (node (lf 17114587355) (lf 9002902903167637831702) (lf 17114587355) (lf 17114587355)) (lf 3277077))) (node (node (node (lf 2617319431) (lf 3342701) (lf 2617319431) (lf 2617319431)) (node (lf 3691323431) (lf 9372026947921477763116) (lf 3691323431) (lf 3691323431)) (node (lf 14564270217) (lf 107762944950340) (lf 14564270217) (lf 14564270217)) (node (lf 1639378441399271468) (lf 1062940778907402278) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 95117487743115) (lf 6346391609265000529936) (lf 95117487743115) (lf 95117487743115)) (node (lf 3288702993) (lf 8855401037858544992332) (lf 3288702993) (lf 3288702993)) (node (lf 8191291231262545068174) (lf 7305793433487435923464) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 8523817079)) (node (node (lf 151738242203672) (lf 9298113859841822457880) (lf 151738242203672) (lf 151738242203672)) (node (lf 12416639157) (lf 1157516373094875148) (lf 12416639157) (lf 12416639157)) (node (lf 16711884953) (lf 90169483231246) (lf 16711884953) (lf 16711884953)) (lf 2089087)) (node (node (lf 8043492070650799079562) (lf 9298140883638609985564) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 499761) (lf 891801247240732698) (lf 499761) (lf 499761)) (node (lf 1827037) (lf 9002758790178584969242) (lf 1827037) (lf 1827037)) (lf 3359007))) (node (node (node (lf 40134926016521) (lf 3424633) (lf 40134926016521) (lf 40134926016521)) (node (lf 11342766245) (lf 9371909855430677545006) (lf 11342766245) (lf 11342766245)) (node (lf 8634058123378647646346) (lf 141300801060938) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 8855504637150434525356) (lf 16509747250) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 7527046286980775231620) (lf 8043699229632225706000) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1378133375436881971) (lf 9372062998708729348180) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 14027448465) (lf 9003074032256896827400) (lf 14027448465) (lf 14027448465)) (lf 140204310192311)) (node (node (lf 118207768879251) (lf 8043492070646436053020) (lf 118207768879251) (lf 118207768879251)) (node (lf 11585104751533025091610) (lf 725162012908371982) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 1126021967399051418) (lf 108861181181966) (lf 1126021967399051418) (lf 1126021967399051418)) (lf 2105599)) (node (node (lf 8117414157133615939724) (lf 7822230222052832739358) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 2105521) (lf 909817295487451172) (lf 2105521) (lf 2105521)) (node (lf 1990885) (lf 134150754304026) (lf 1990885) (lf 1990885)) (lf 3522861))) (node (node (node (lf 900812294652559497) (lf 3506557) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 128654538801290) (lf 8855392017465150701620) (lf 128654538801290) (lf 128654538801290)) (node (lf 114912724082829) (lf 17249026170) (lf 114912724082829) (lf 114912724082829)) (node (lf 13577380161132188794928) (lf 137452107808836) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 96216999387275) (lf 7822131139562495524888) (lf 96216999387275) (lf 96216999387275)) (node (lf 134152768102564) (lf 134151224172660) (lf 134152768102564) (lf 134152768102564)) (node (lf 134155184308437) (lf 747674511339733004) (lf 134155184308437) (lf 134155184308437)) (lf 68727731871803)) (node (node (lf 84628054252200188107210760) (lf 6715425576528734748700) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 8389107741) (lf 1157554856136638478) (lf 8389107741) (lf 8389107741)) (node (lf 16980353243) (lf 90170020102166) (lf 16980353243) (lf 16980353243)) (lf 3547567)) (node (node (lf 105014032031887) (lf 9371783745845017919518) (lf 105014032031887) (lf 105014032031887)) (node (lf 117111747289221) (lf 1157536166049300518) (lf 117111747289221) (lf 117111747289221)) (node (lf 909383) (lf 882795694300626980) (lf 909383) (lf 909383)) (lf 3522881)))) (node (node (node (node (lf 1597579) (lf 3490125) (lf 1597579) (lf 1597579)) (node (lf 160532187676709) (lf 8043699242826365239336) (lf 160532187676709) (lf 160532187676709)) (node (lf 114912455614661) (lf 10805428274) (lf 114912455614661) (lf 114912455614661)) (node (lf 1941739) (lf 882796793812254758) (lf 1941739) (lf 1941739))) (node (node (lf 24740152582155) (lf 5829855753602429288464) (lf 24740152582155) (lf 24740152582155)) (node (lf 130303739076749) (lf 9371864826031473524794) (lf 130303739076749) (lf 130303739076749)) (node (lf 52232104534031) (lf 6051225685288554807304) (lf 52232104534031) (lf 52232104534031)) (node (lf 139104933028021) (lf 135255768875116) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 6493974569610265067656) (lf 7379517368183718068248) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 1107989974287310998) (lf 1157559253780561928) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 8120901705) (lf 1107962482066833420) (lf 8120901705) (lf 8120901705)) (lf 114852675792889672658419804)) (node (node (lf 87421711769747) (lf 9297996768450533867548) (lf 87421711769747) (lf 87421711769747)) (node (lf 12819325087) (lf 88520753266710) (lf 12819325087) (lf 12819325087)) (node (lf 14967038111) (lf 134150485868566) (lf 14967038111) (lf 14967038111)) (lf 3277079))) (node (node (node (lf 4764852231) (lf 3408241) (lf 4764852231) (lf 4764852231)) (node (lf 100617059377319) (lf 8043591159733843034158) (lf 100617059377319) (lf 100617059377319)) (node (lf 12175256455500821782538) (lf 1126007669787672644) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 139104127639725) (lf 13153894450) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 86321394720901) (lf 8043492064049366286352) (lf 86321394720901) (lf 86321394720901)) (node (lf 7583703057) (lf 9371927886321861476428) (lf 7583703057) (lf 7583703057)) (node (lf 999912930287337614) (lf 9076680864566774104072) (lf 999912930287337614) (lf 999912930287337614)) (lf 66528440148023)) (node (node (lf 30238650343447) (lf 9372062965723380514840) (lf 30238650343447) (lf 30238650343447)) (node (lf 12416622761) (lf 891801246301208588) (lf 12416622761) (lf 12416622761)) (node (lf 67626341195851) (lf 891790796242960398) (lf 67626341195851) (lf 67626341195851)) (lf 115457138711701987074490430)) (node (node (lf 8043618172539877081226) (lf 9372080982320913285148) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1564857) (lf 17248239642) (lf 1564857) (lf 1564857)) (node (lf 1826977) (lf 1107970178647736346) (lf 1826977) (lf 1826977)) (lf 3227941))) (node (node (node (lf 92918464454789) (lf 3539321) (lf 92918464454789) (lf 92918464454789)) (node (lf 12416524455) (lf 9372026949020989390894) (lf 12416524455) (lf 12416524455)) (node (lf 51132458688581) (lf 1126010968322555978) (lf 51132458688581) (lf 51132458688581)) (node (lf 8523751535) (lf 135247849963570) (lf 8523751535) (lf 8523751535))) (node (node (lf 25839664226315) (lf 9372080975723843518480) (lf 25839664226315) (lf 25839664226315)) (node (lf 1482805) (lf 9372062999808240975958) (lf 1482805) (lf 1482805)) (node (lf 16174948553) (lf 7453124193896525578252) (lf 16174948553) (lf 16174948553)) (lf 1144050661371592886)) (node (node (lf 100615985488019) (lf 9371657643955939688476) (lf 100615985488019) (lf 100615985488019)) (node (lf 16845889723) (lf 1157515273717448718) (lf 16845889723) (lf 16845889723)) (node (lf 1810525) (lf 129751902421006) (lf 1810525) (lf 1810525)) (lf 3162371)) (node (node (lf 34636696870935) (lf 7527091324072197799966) (lf 34636696870935) (lf 34636696870935)) (node (lf 1630403) (lf 1062939682818326564) (lf 1630403) (lf 1630403)) (node (lf 133056612303042) (lf 9076897047244492931098) (lf 133056612303042) (lf 133056612303042)) (lf 3277107))) (node (node (node (lf 5033271307) (lf 3506559) (lf 5033271307) (lf 5033271307)) (node (lf 59926672416805) (lf 9150566944242804670516) (lf 59926672416805) (lf 59926672416805)) (node (lf 130306960629963) (lf 1126029660020228204) (lf 130306960629963) (lf 130306960629963)) (node (lf 16577896691) (lf 129755660517446) (lf 16577896691) (lf 16577896691))) (node (node (lf 113811198828687) (lf 7379454317788934766616) (lf 113811198828687) (lf 113811198828687)) (node (lf 31339772796951) (lf 725157614459142152) (lf 31339772796951) (lf 31339772796951)) (node (lf 1761367) (lf 7305793435686459179020) (lf 1761367) (lf 1761367)) (lf 140204713140467)) (node (node (lf 972878685320454294) (lf 8043591149838238384156) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 16980091067) (lf 1157559254183215118) (lf 16980091067) (lf 16980091067)) (node (lf 14832803997) (lf 7305658333195195957270) (lf 14832803997) (lf 14832803997)) (lf 3244301)) (node (node (lf 8191210140627843072142) (lf 8043708244528061857822) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8412634141899923931268) (lf 1062940782329954342) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 581671) (lf 891802893555384356) (lf 581671) (lf 581671)) (lf 3227973)))) (node (node (node (node (lf 11074084997) (lf 3440993) (lf 11074084997) (lf 11074084997)) (node (lf 99517413499013) (lf 9372080988917983051816) (lf 99517413499013) (lf 99517413499013)) (node (lf 14027399367) (lf 141304022384690) (lf 14027399367) (lf 14027399367)) (node (lf 1941613) (lf 9076689888258703278118) (lf 1941613) (lf 1941613))) (node (node (lf 24740957921293) (lf 7526956208386795044880) (lf 24740957921293) (lf 24740957921293)) (node (lf 11879702695) (lf 9298140900131284402234) (lf 11879702695) (lf 11879702695)) (node (lf 114912858300615) (lf 9076491713382424199176) (lf 114912858300615) (lf 114912858300615)) (node (lf 139104664330421) (lf 16778215534) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10403111059) (lf 8043618169236979400728) (lf 10403111059) (lf 10403111059)) (node (lf 3825655849) (lf 725157614727577612) (lf 3825655849) (lf 3825655849)) (node (lf 14564384969) (lf 6051225688587089690638) (lf 14564384969) (lf 14564384969)) (lf 114852675792886373586534460)) (node (node (lf 120407060603027) (lf 8043699236229295472668) (lf 120407060603027) (lf 120407060603027)) (node (lf 17114325175) (lf 1125988427595989014) (lf 17114325175) (lf 17114325175)) (node (lf 778333) (lf 7231862351899992031258) (lf 778333) (lf 778333)) (lf 3490073))) (node (node (node (lf 1122313) (lf 3506545) (lf 1122313) (lf 1122313)) (node (lf 12215238823) (lf 7896026214343152943150) (lf 12215238823) (lf 12215238823)) (node (lf 120410416455883) (lf 17248600134) (lf 120410416455883) (lf 120410416455883)) (node (lf 139104396091565) (lf 909835981346619442) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 112711552868493) (lf 6715425569931664982032) (lf 112711552868493) (lf 112711552868493)) (node (lf 16174686383) (lf 9372062994310682837068) (lf 16174686383) (lf 16174686383)) (node (lf 7583965261) (lf 111059801817096) (lf 7583965261) (lf 7583965261)) (lf 136905775538391)) (node (node (lf 30238650327047) (lf 6641539521041959993372) (lf 30238650327047) (lf 30238650327047)) (node (lf 16711622809) (lf 17248124940) (lf 16711622809) (lf 16711622809)) (node (lf 121510733373595) (lf 1098956382189010958) (lf 121510733373595) (lf 121510733373595)) (lf 9445881521099733975230)) (node (node (lf 6241361947) (lf 6862963501421172195358) (lf 6241361947) (lf 6241361947)) (node (lf 1548473) (lf 1157559254988521498) (lf 1548473) (lf 1548473)) (node (lf 1810593) (lf 108861986488346) (lf 1810593) (lf 1810593)) (lf 3211559))) (node (node (node (lf 92919001391241) (lf 3277179) (lf 92919001391241) (lf 92919001391241)) (node (lf 11342749833) (lf 7896026217641687826484) (lf 11342749833) (lf 11342749833)) (node (lf 59928820162629) (lf 1319022) (lf 59928820162629) (lf 59928820162629)) (node (lf 62129856700463) (lf 9002902928456405270596) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 43432789811215) (lf 7379400274593406222360) (lf 43432789811215) (lf 43432789811215)) (node (lf 4094074917) (lf 9298276037806919712880) (lf 4094074917) (lf 4094074917)) (node (lf 5973385285) (lf 6051225687487578062860) (lf 5973385285) (lf 5973385285)) (lf 13872528070710125068344)) (node (node (lf 819742003801809042) (lf 8043537106642709839900) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 4094124085) (lf 1157532865903755278) (lf 4094124085) (lf 4094124085)) (node (lf 6241869853) (lf 137448483930126) (lf 6241869853) (lf 6241869853)) (lf 3293443)) (node (node (lf 52231030431771) (lf 7527109338470707314718) (lf 52231030431771) (lf 52231030431771)) (node (lf 178125984563269) (lf 1098968479837356068) (lf 178125984563269) (lf 178125984563269)) (node (lf 1876133) (lf 91270471270436) (lf 1876133) (lf 1876133)) (lf 3359031))) (node (node (node (lf 9597722763) (lf 918841536836894748) (lf 9597722763) (lf 9597722763)) (node (lf 90673421238059478307602444) (lf 9371846809433940754486) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 130306960629957) (lf 137449758998638) (lf 130306960629957) (lf 130306960629957)) (node (lf 2007157) (lf 137452242026566) (lf 2007157) (lf 2007157))) (node (node (lf 927837191354310794) (lf 8043555118842196099096) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 65424633258023) (lf 747686057956655112) (lf 65424633258023) (lf 65424633258023)) (node (lf 135804653068487) (lf 891789699415851020) (lf 135804653068487) (lf 135804653068487)) (lf 139105067032763)) (node (node (lf 17044376608779) (lf 7379517370382741323804) (lf 17044376608779) (lf 17044376608779)) (node (lf 12684992669) (lf 738678859641421846) (lf 12684992669) (lf 12684992669)) (node (lf 6376087639) (lf 9002758787979561713686) (lf 6376087639) (lf 6376087639)) (lf 3244303)) (node (node (lf 270361) (lf 9150566932148176764958) (lf 270361) (lf 270361)) (node (lf 5302198343) (lf 1157559255793827878) (lf 5302198343) (lf 5302198343)) (node (lf 15369576617) (lf 9076707901557701165092) (lf 15369576617) (lf 15369576617)) (lf 3424585)))) (node (node (node (node (lf 13221798021) (lf 3539297) (lf 13221798021) (lf 13221798021)) (node (lf 1026915284316102788) (lf 8043699245025388494892) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 13490512009) (lf 13154656324) (lf 13490512009) (lf 13490512009)) (node (lf 68726792233005) (lf 11140972582) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 9887652997286160605194) (lf 6862891436130552741904) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 12819226767) (lf 9371864833728054919240) (lf 12819226767) (lf 12819226767)) (node (lf 113813078204559) (lf 91268592222216) (lf 113813078204559) (lf 113813078204559)) (node (lf 9150688575524852891828) (lf 1099008059236008044) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 5704687641) (lf 9371864807339775852568) (lf 5704687641) (lf 5704687641)) (node (lf 8120639541) (lf 1157509776025010188) (lf 8120639541) (lf 8120639541)) (node (lf 16711885013) (lf 9002704740385986658318) (lf 16711885013) (lf 16711885013)) (lf 9445872513900345131196)) (node (node (lf 102815008776331) (lf 8043744272225569259548) (lf 102815008776331) (lf 102815008776331)) (node (lf 516157) (lf 747686059164614682) (lf 516157) (lf 516157)) (node (lf 1056857) (lf 738675008666370074) (lf 1056857) (lf 1056857)) (lf 3277083))) (node (node (node (lf 22541666164743) (lf 3342709) (lf 22541666164743) (lf 22541666164743)) (node (lf 10920724719606218129416) (lf 8043699246124900122670) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 129207314800843) (lf 13557309514) (lf 129207314800843) (lf 129207314800843)) (node (lf 130307497500845) (lf 111058056986674) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 6346382602072256233604) (lf 9371765723749927010320) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11879653521) (lf 9298239990318203011150) (lf 11879653521) (lf 11879653521)) (node (lf 7583965201) (lf 9127706632) (lf 7583965201) (lf 7583965201)) (lf 136905775308983)) (node (node (lf 10256777044238889312262) (lf 7526983236581629083676) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 34638576115739) (lf 1098966829160628236) (lf 34638576115739) (lf 34638576115739)) (node (lf 138003676356763) (lf 882783599672721422) (lf 138003676356763) (lf 138003676356763)) (lf 1056895)) (node (node (lf 121506572230797) (lf 7895990176750040891422) (lf 121506572230797) (lf 121506572230797)) (node (lf 1515697) (lf 90170758414372) (lf 1515697) (lf 1515697)) (node (lf 2105553) (lf 111061009776666) (lf 2105553) (lf 2105553)) (lf 3375405))) (node (node (node (lf 756688309946753156) (lf 3391869) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 12550774923) (lf 7822338320538517733428) (lf 12550774923) (lf 12550774923)) (node (lf 100344827939109294114947084) (lf 17248977012) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1974385) (lf 129755526299716) (lf 1974385) (lf 1974385))) (node (node (lf 81604190059559036492267526) (lf 6420178589958019465240) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 134702859460773) (lf 141296371245064) (lf 134702859460773) (lf 134702859460773)) (node (lf 134704738771141) (lf 7231862344203410636812) (lf 134704738771141) (lf 134704738771141)) (lf 9445854497302812229816)) (node (node (lf 1253401) (lf 9297933718055750565916) (lf 1253401) (lf 1253401)) (node (lf 4094074909) (lf 10805690382) (lf 4094074909) (lf 4094074909)) (node (lf 6241755165) (lf 84672461881366) (lf 6241755165) (lf 6241755165)) (lf 3416479)) (node (node (lf 86441664369572614550798350) (lf 8043618172535514284062) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 125907840344261) (lf 882796797234806822) (lf 125907840344261) (lf 125907840344261)) (node (lf 16443547845) (lf 882795691481907236) (lf 16443547845) (lf 16443547845)) (lf 3408193))) (node (node (node (lf 10403045515) (lf 927848737702264884) (lf 10403045515) (lf 10403045515)) (node (lf 12684992677) (lf 9371900852629469298742) (lf 12684992677) (lf 12684992677)) (node (lf 8707800064226900869260) (lf 7305541231908302716936) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1675405039931916340) (lf 129755928952906) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 26939175854089) (lf 6715425574329711493144) (lf 26939175854089) (lf 26939175854089)) (node (lf 93696104730989123407757334) (lf 891801246032773128) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 999917878962077846) (lf 129751768203276) (lf 999917878962077846) (lf 999917878962077846)) (lf 9372081034555501002938)) (node (node (lf 32437673615371) (lf 7379535384781250838556) (lf 32437673615371) (lf 32437673615371)) (node (lf 4228341791) (lf 88520752775190) (lf 4228341791) (lf 4228341791)) (node (lf 6376054815) (lf 107762206408726) (lf 6376054815) (lf 6376054815)) (lf 3457297)) (node (node (lf 1319065) (lf 9372080983420424912926) (lf 1319065) (lf 1319065)) (node (lf 113263121064130) (lf 107762944606258) (lf 113263121064130) (lf 113263121064130)) (node (lf 16711753897) (lf 135250937036836) (lf 16711753897) (lf 16711753897)) (lf 3162443))))) (node (node (node (node (node (lf 1204357) (lf 3342667) (lf 1204357) (lf 1204357)) (node (lf 1315079681447624741) (lf 9371765736944066543656) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 40136939708425) (lf 2105394) (lf 40136939708425) (lf 40136939708425)) (node (lf 136355549610152) (lf 11140481062) (lf 136355549610152) (lf 136355549610152))) (node (node (lf 1663115) (lf 1144046259834699888) (lf 1663115) (lf 1663115)) (node (lf 15906218125) (lf 8043681238323460374586) (lf 15906218125) (lf 15906218125)) (node (lf 52232104534087) (lf 639585921259388936) (lf 52232104534087) (lf 52232104534087)) (node (lf 134706483601589) (lf 9003074068540780544074) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 79724190736521) (lf 8855247886883911794712) (lf 79724190736521) (lf 79724190736521)) (node (lf 135801968320663) (lf 1157554855733985288) (lf 135801968320663) (lf 135801968320663)) (node (lf 5973385289) (lf 1062926485256241164) (lf 5973385289) (lf 5973385289)) (lf 68727732084845)) (node (node (lf 10404368998033204142090) (lf 8043618171436002656284) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 8523341855) (lf 17248206870) (lf 8523341855) (lf 8523341855)) (node (lf 14967070879) (lf 111060741341206) (lf 14967070879) (lf 14967070879)) (lf 3293461))) (node (node (node (lf 4764803079) (lf 3285391) (lf 4764803079) (lf 4764803079)) (node (lf 2751782919) (lf 9372062976718496792620) (lf 2751782919) (lf 2751782919)) (node (lf 7969930299079227113608) (lf 141300398407748) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 132507057873101) (lf 1107976775717994534) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 112709673787531) (lf 6862900443329807499280) (lf 112709673787531) (lf 112709673787531)) (node (lf 7583703085) (lf 9371909871923351961676) (lf 7583703085) (lf 7583703085)) (node (lf 936862535504150670) (lf 107761266884616) (lf 936862535504150670) (lf 936862535504150670)) (lf 69827109511255)) (node (node (lf 151738242203676) (lf 8043744270026546003992) (lf 151738242203676) (lf 151738242203676)) (node (lf 12416639145) (lf 88520081686540) (lf 12416639145) (lf 12416639145)) (node (lf 1794139) (lf 738668411596603406) (lf 1794139) (lf 1794139)) (lf 69827243729007)) (node (node (lf 8043618172539944263826) (lf 9371927859933582409756) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 466993) (lf 909815645750247450) (lf 466993) (lf 466993)) (node (lf 1827033) (lf 891797393312727066) (lf 1827033) (lf 1827033)) (lf 3408159))) (node (node (node (lf 40134926082057) (lf 3449251) (lf 40134926082057) (lf 40134926082057)) (node (lf 97318121824393) (lf 8855419035764380090414) (lf 97318121824393) (lf 97318121824393)) (node (lf 8634058124478159274122) (lf 1098989370558283850) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 9298240007368015970476) (lf 16778215474) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 7527046286980976582788) (lf 9371864802941729341456) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 168228903354419) (lf 9372081013107238862932) (lf 168228903354419) (lf 168228903354419)) (node (lf 14027432137) (lf 1098953083654619144) (lf 14027432137) (lf 14027432137)) (lf 1144050661371822294)) (node (node (lf 100615985504407) (lf 8855148809891132719132) (lf 100615985504407) (lf 100615985504407)) (node (lf 12685107355) (lf 725164211931660302) (lf 12685107355) (lf 12685107355)) (node (lf 9224371956933029609626) (lf 891790798927478798) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 2105597)) (node (node (lf 990895282853224588) (lf 7896017198347805163550) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 2105505) (lf 1157536165915082788) (lf 2105505) (lf 2105505)) (node (lf 1876163) (lf 135250265948186) (lf 1876163) (lf 1876163)) (lf 3162419))) (node (node (node (lf 1138699) (lf 3539325) (lf 1138699) (lf 1138699)) (node (lf 128655344107658) (lf 9150539922645040398388) (lf 128655344107658) (lf 128655344107658)) (node (lf 121509793849541) (lf 141303082762348) (lf 121509793849541) (lf 121509793849541)) (node (lf 16175177937) (lf 1098986069003452484) (lf 16175177937) (lf 16175177937))) (node (node (lf 113811198713999) (lf 8043492068447412797464) (lf 113811198713999) (lf 113811198713999)) (node (lf 134153036538020) (lf 137449759055994) (lf 134153036538020) (lf 134153036538020)) (node (lf 134154915848388) (lf 9076545758776975998988) (lf 134154915848388) (lf 134154915848388)) (lf 69827243499579)) (node (node (lf 119307280507017) (lf 6862999529118679597084) (lf 119307280507017) (lf 119307280507017)) (node (lf 12685107381) (lf 88520216395790) (lf 12685107381) (lf 12685107381)) (node (lf 14832853149) (lf 8707601875600417259542) (lf 14832853149) (lf 14832853149)) (lf 3383707)) (node (node (lf 122606218076303) (lf 8043681222930297585694) (lf 122606218076303) (lf 122606218076303)) (node (lf 125907840311429) (lf 11141390374) (lf 125907840311429) (lf 125907840311429)) (node (lf 909351) (lf 9002893903664964468772) (lf 909351) (lf 909351)) (lf 3547567)))) (node (node (node (node (lf 1597587) (lf 3318163) (lf 1597587) (lf 1597587)) (node (lf 99517413531813) (lf 8855355982071061905448) (lf 99517413531813) (lf 99517413531813)) (node (lf 119310502125765) (lf 134151224066098) (lf 119310502125765) (lf 119310502125765)) (node (lf 16846250187) (lf 7453376409769309945894) (lf 16846250187) (lf 16846250187))) (node (node (lf 24740957888523) (lf 6346364587667236257808) (lf 24740957888523) (lf 24740957888523)) (node (lf 8707709976289488437388) (lf 8043735281518988918842) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 61028197556239) (lf 693629112761401352) (lf 61028197556239) (lf 61028197556239)) (node (lf 136905641074869) (lf 137454792163436) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 7674638256168252850316) (lf 7527091320773662916632) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1107986675685179542) (lf 1107974028146950152) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 5973286937) (lf 7231799294908138962958) (lf 5973286937) (lf 5973286937)) (lf 114852675792889672658419772)) (node (node (lf 102815008792731) (lf 9371783744745506291740) (lf 102815008792731) (lf 102815008792731)) (node (lf 17114325179) (lf 1098966829831716886) (lf 17114325179) (lf 17114325179)) (node (lf 17114587343) (lf 135249997512726) (lf 17114587343) (lf 17114587343)) (lf 3408153))) (node (node (node (lf 2617434119) (lf 3441009) (lf 2617434119) (lf 2617434119)) (node (lf 100067236446375) (lf 9297969756748374245422) (lf 100067236446375) (lf 100067236446375)) (node (lf 1486230763086635018) (lf 1157562556342026308) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 130307900154029) (lf 107759522054194) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 95117487743109) (lf 6715371526736136437776) (lf 95117487743109) (lf 95117487743109)) (node (lf 11879702701) (lf 9150666036628746534988) (lf 11879702701) (lf 11879702701)) (node (lf 7583965263) (lf 7453376393276635529224) (lf 7583965263) (lf 7583965263)) (lf 8523800631)) (node (node (lf 47830836387863) (lf 9372080980121890029592) (lf 47830836387863) (lf 47830836387863)) (node (lf 16711622837) (lf 909815644810723340) (lf 16711622837) (lf 16711622837)) (node (lf 52232909840411) (lf 909805195020877838) (lf 52232909840411) (lf 52232909840411)) (lf 140204578693311)) (node (node (lf 1286173) (lf 6715371534432717832222) (lf 1286173) (lf 1286173)) (node (lf 1564849) (lf 1062938033081122842) (lf 1564849) (lf 1564849)) (node (lf 1810649) (lf 1125984577425653786) (lf 1810649) (lf 1810649)) (lf 3260709))) (node (node (node (lf 110510650499205) (lf 3187075) (lf 110510650499205) (lf 110510650499205)) (node (lf 11342766217) (lf 9372062977818008420398) (lf 11342766217) (lf 11342766217)) (node (lf 59928551710789) (lf 15839010924) (lf 59928551710789) (lf 59928551710789)) (node (lf 7584210991) (lf 7453376426261984362564) (lf 7584210991) (lf 7584210991))) (node (node (lf 17043571204103) (lf 5829873772398985314328) (lf 17043571204103) (lf 17043571204103)) (node (lf 3557187621) (lf 9372081014206750490710) (lf 3557187621) (lf 3557187621)) (node (lf 14027399313) (lf 78074720927756) (lf 14027399313) (lf 14027399313)) (lf 2039929)) (node (node (lf 118208171532435) (lf 6641584557038233780252) (lf 118208171532435) (lf 118208171532435)) (node (lf 16845856923) (lf 747686058359308302) (lf 16845856923) (lf 16845856923)) (node (lf 6241869909) (lf 9530359822) (lf 6241869909) (lf 6241869909)) (lf 3195139)) (node (node (lf 52228882915351) (lf 8043600158137004769310) (lf 52228882915351) (lf 52228882915351)) (node (lf 1663171) (lf 1157554857613033508) (lf 1663171) (lf 1663171)) (node (lf 1941733) (lf 747687701452734500) (lf 1941733) (lf 1941733)) (lf 3309875))) (node (node (node (lf 1812062219) (lf 3539327) (lf 1812062219) (lf 1812062219)) (node (lf 59927477723173) (lf 9372026952319524274228) (lf 59927477723173) (lf 59927477723173)) (node (lf 121509793849485) (lf 1157562559026380908) (lf 121509793849485) (lf 121509793849485)) (node (lf 16846332147) (lf 13288456262) (lf 16846332147) (lf 16846332147))) (node (node (lf 783713206245908618) (lf 7527028270378879615000) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 34638307680295) (lf 725162012505718792) (lf 34638307680295) (lf 34638307680295)) (node (lf 65426780905495) (lf 107761535320076) (lf 65426780905495) (lf 65426780905495)) (lf 140204713140459)) (node (node (lf 7969822190145161576584) (lf 9297969746852769595420) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12685058221) (lf 1107974028549603342) (lf 12685058221) (lf 12685058221)) (node (lf 16980353229) (lf 91269531746326) (lf 16980353229) (lf 16980353229)) (lf 3293453)) (node (node (lf 1318945) (lf 8043735266125826129950) (lf 1318945) (lf 1318945)) (node (lf 8412670170696942895236) (lf 1157554857747251238) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16712081637) (lf 111061680865316) (lf 16712081637) (lf 16712081637)) (lf 3260741)))) (node (node (node (node (lf 13221568645) (lf 3473761) (lf 13221568645) (lf 13221568645)) (node (lf 125906229502117) (lf 7822230229749414133804) (lf 125906229502117) (lf 125906229502117)) (node (lf 114912455614601) (lf 891820489163980868) (lf 114912455614601) (lf 114912455614601)) (node (lf 68727060930637) (lf 111061815083046) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 42333143965709) (lf 7895891089861657165840) (lf 42333143965709) (lf 42333143965709)) (node (lf 11879702671) (lf 9371927876426256826426) (lf 11879702671) (lf 11879702671)) (node (lf 114912858300559) (lf 7231862342004387381256) (lf 114912858300559) (lf 114912858300559)) (node (lf 9298276040563618513108) (lf 135256305746036) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 10335994003) (lf 7822320290746845429784) (lf 10335994003) (lf 10335994003)) (node (lf 3825655833) (lf 725162012774154252) (lf 3825655833) (lf 3825655833)) (node (lf 16711885015) (lf 693632411296284686) (lf 16711885015) (lf 16711885015)) (lf 139105067245805)) (node (node (lf 102814874558603) (lf 9371864809538799108124) (lf 102814874558603) (lf 102814874558603)) (node (lf 12819226783) (lf 1157562553255018518) (lf 12819226783) (lf 12819226783)) (node (lf 778329) (lf 7305649328194964455450) (lf 778329) (lf 778329)) (lf 3522841))) (node (node (node (lf 13745036271623) (lf 3539313) (lf 13745036271623) (lf 13745036271623)) (node (lf 1384489) (lf 8855256906177794457646) (lf 1384489) (lf 1384489)) (node (lf 129206509478091) (lf 1157554859894734918) (lf 129206509478091) (lf 129206509478091)) (node (lf 132507057627309) (lf 13288128562) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 95118293049477) (lf 7379508356586416799760) (lf 95118293049477) (lf 95118293049477)) (node (lf 11879686313) (lf 9372081008709192351820) (lf 11879686313) (lf 11879686313)) (node (lf 5436448785) (lf 8707773004689676255240) (lf 5436448785) (lf 5436448785)) (lf 136905775538359)) (node (node (lf 47832447049751) (lf 6715326497336932417564) (lf 47832447049751) (lf 47832447049751)) (node (lf 9150418326558640242840) (lf 1062938032141598732) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 138003542139035) (lf 1107963581577969678) (lf 138003542139035) (lf 138003542139035)) (lf 1153061709118423230)) (node (node (lf 33537051025421) (lf 7527046288075924013086) (lf 33537051025421) (lf 33537051025421)) (node (lf 1548465) (lf 1107974029354909722) (lf 1548465) (lf 1548465)) (node (lf 1777873) (lf 891797395997245466) (lf 1777873) (lf 1777873)) (lf 3424553))) (node (node (node (lf 110511187435657) (lf 3309947) (lf 110511187435657) (lf 110511187435657)) (node (lf 6789194545579406164104) (lf 9371765743541136310324) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 59929625468997) (lf 2105454) (lf 59929625468997) (lf 59929625468997)) (node (lf 8523735119) (lf 111063828348996) (lf 8523735119) (lf 8523735119))) (node (node (lf 43433863553039) (lf 7526974227183351070744) (lf 43433863553039) (lf 43433863553039)) (node (lf 7852171301) (lf 9372063014101892137072) (lf 7852171301) (lf 7852171301)) (node (lf 6241820741) (lf 693631311784656908) (lf 6241820741) (lf 6241820741)) (lf 16712130805)) (node (node (lf 963857191877664914) (lf 6641602571436743295004) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 4094124077) (lf 891801246435426318) (lf 4094124077) (lf 4094124077)) (node (lf 8389369941) (lf 1062927584767868942) (lf 8389369941) (lf 8389369941)) (lf 3318163)) (node (node (lf 52228882882575) (lf 7600896314765679738910) (lf 52228882882575) (lf 52228882882575)) (node (lf 178126521434181) (lf 1157559255659610148) (lf 178126521434181) (lf 178126521434181)) (node (lf 16443613413) (lf 747687705479266340) (lf 16443613413) (lf 16443613413)) (lf 3391803))) (node (node (node (lf 10403029131) (lf 981891931620196380) (lf 10403029131) (lf 10403029131)) (node (lf 11879686309) (lf 9371864823832450269238) (lf 11879686309) (lf 11879686309)) (node (lf 130305886822541) (lf 141304022384750) (lf 130305886822541) (lf 130305886822541)) (node (lf 68727597867093) (lf 1098987168515080262) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1187857) (lf 9371720692151699734552) (lf 1187857) (lf 1187857)) (node (lf 65424633258007) (lf 88519813251080) (lf 65424633258007) (lf 65424633258007)) (node (lf 122609976533143) (lf 9002902897670079692812) (lf 122609976533143) (lf 122609976533143)) (lf 138004481663163)) (node (node (lf 32437673631771) (lf 7896026204447548293148) (lf 32437673631771) (lf 32437673631771)) (node (lf 16980091053) (lf 1157515274254319638) (lf 16980091053) (lf 16980091053)) (node (lf 8523604059) (lf 10066739222) (lf 8523604059) (lf 8523604059)) (lf 3375377)) (node (node (lf 270353) (lf 9298140884738121613342) (lf 270353) (lf 270353)) (node (lf 5302181895) (lf 1107976778603741222) (lf 5302181895) (lf 5302181895)) (node (lf 16712081609) (lf 129753378816036) (lf 16712081609) (lf 16712081609)) (lf 3457353)))) (node (node (node (node (lf 882795696314450053) (lf 3195245) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 1026919682362613892) (lf 9371864818334892130348) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 14027399365) (lf 13154394180) (lf 14027399365) (lf 14027399365)) (node (lf 1639378441600868428) (lf 134151559610406) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 9887797112474236461066) (lf 7379400270195359711248) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 105015105872015) (lf 9372026963314640552008) (lf 105015105872015) (lf 105015105872015)) (node (lf 122609439694991) (lf 747672312316477448) (lf 122609439694991) (lf 122609439694991)) (lf 9298262528114529304756)) (node (node (lf 5704687645) (lf 8043708241229526974488) (lf 5704687645) (lf 5704687645)) (node (lf 3825541145) (lf 738678858970333196) (lf 3825541145) (lf 3825541145)) (node (lf 14564368537) (lf 9076491716680959082510) (lf 14564368537) (lf 14564368537)) (lf 9445872513900345000124)) (node (node (lf 120407194820747) (lf 9371909845535072895004) (lf 120407194820747) (lf 120407194820747)) (node (lf 516153) (lf 88521021210650) (lf 516153) (lf 516153)) (node (lf 729121) (lf 7305658335394219212826) (lf 729121) (lf 729121)) (lf 3293467))) (node (node (node (lf 40133852209159) (lf 3252619) (lf 40133852209159) (lf 40133852209159)) (node (lf 97318121824421) (lf 8855355985369596788782) (lf 97318121824421) (lf 97318121824421)) (node (lf 8634058124478226456770) (lf 17248632906) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 139104127393965) (lf 15838576690) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 7526974222789667537028) (lf 8043618164838932889616) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 16174686377) (lf 9372026966613175435342) (lf 16174686377) (lf 16174686377)) (node (lf 14027448525) (lf 134149546344456) (lf 14027448525) (lf 14027448525)) (lf 140204310421719)) (node (node (lf 10256777044239291965446) (lf 7600770212876601507868) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 67624193450035) (lf 1157559254048997388) (lf 67624193450035) (lf 67624193450035)) (node (lf 138003407790235) (lf 9002893891570336563214) (lf 138003407790235) (lf 138003407790235)) (lf 1056893)) (node (node (lf 121508719730843) (lf 6715425577628246376478) (lf 121508719730843) (lf 121508719730843)) (node (lf 1515681) (lf 882795697723179044) (lf 1515681) (lf 1515681)) (node (lf 1712289) (lf 9002920919765170602010) (lf 1712289) (lf 1712289)) (lf 3391789))) (node (node (node (lf 900803498022609028) (lf 3416479) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 15772115117) (lf 8855355988668131672116) (lf 15772115117) (lf 15772115117)) (node (lf 100344827939109294114897932) (lf 16510099574) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 62129856946225) (lf 13154238532) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 81605370651179753903570950) (lf 6641539518842936737816) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 103366442524836) (lf 88519813898248) (lf 103366442524836) (lf 103366442524836)) (node (lf 134705007206597) (lf 7453223273088327909388) (lf 134705007206597) (lf 134705007206597)) (lf 2056315)) (node (node (lf 1677910025) (lf 9371720694350722990108) (lf 1677910025) (lf 1677910025)) (node (lf 8389107765) (lf 9530515470) (lf 8389107765) (lf 8389107765)) (node (lf 8389369885) (lf 6125057705276382412822) (lf 8389369885) (lf 8389369885)) (lf 3449251)) (node (node (lf 86441664369572614550765582) (lf 8855274911780210950174) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 112713432342661) (lf 1157532867514368038) (lf 112713432342661) (lf 112713432342661)) (node (lf 16443547813) (lf 11006263332) (lf 16443547813) (lf 16443547813)) (lf 3440961))) (node (node (node (lf 1171595) (lf 954870335466537012) (lf 1171595) (lf 1171595)) (node (lf 11611185293) (lf 8043744286519220420662) (lf 11611185293) (lf 11611185293)) (node (lf 8707854109071898132620) (lf 76974940848136) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1675407238955171892) (lf 13556891722) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 82208726765350394861289480) (lf 7379508360984463310872) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 101717107859607) (lf 909815644542287880) (lf 101717107859607) (lf 101717107859607)) (node (lf 1108007568621101206) (lf 9396142092) (lf 1108007568621101206) (lf 1108007568621101206)) (lf 9372081034554964132026)) (node (node (lf 50029859659787) (lf 7527109337371195686940) (lf 50029859659787) (lf 50029859659787)) (node (lf 8523341883) (lf 141297310908438) (lf 8523341883) (lf 8523341883)) (node (lf 8523603999) (lf 882787997719232534) (lf 8523603999) (lf 8523603999)) (lf 3490065)) (node (node (lf 1319057) (lf 7379508369780556333096) (lf 1319057) (lf 1319057)) (node (lf 117661167575234) (lf 141300398063666) (lf 117661167575234) (lf 117661167575234)) (node (lf 136355549839560) (lf 137449960325156) (lf 136355549839560) (lf 136355549839560)) (lf 3195211))))))
set_option maxRecDepth 524288 in
private def p30818 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x244e3a2874b15021d1c5428619143229e401a85b90b660f1c1e083bb07b629f40b8891302363d7a53cc5b90b663d6c53c8f6709c53d6e3a28749150616e41e383c106463dc461bc171122529e63a28749150629f42848747150a19dc3a58a8114f2185c53b861914322cfc39d83c507761b54422875f0ef63d6c7a98b0d117a174415686a1186e3da67a7828e9eb71d143a48a8314fa14243a38a850cee1cec36a88450ebe1dec3a58a8114f2185c53b861914322cfc2de85b31ed230dc2118482986f022405a88bd03ee3d6a53ccb3f0e8a1d24541874b15021d1c542873b160e10742118f6914f220bc3af88451ee230dc53e86770a121b5261bc7450e922a0c59f8b071ee21074211874b15023da453c882f0ebe1edc61b8f6f0a22244c02d8a070bda08ea7b8c3210646281c02d89129edf2cfc583841d08461d143a58a811ed229e4417875f108a1d24541873b0b7216cc7b6c6d51ed719d42754a79967e1d143a58a810e7616f42d985ab0cca12d425784bd14ee29e445e8483020e12aa7b4c2ab055a281c02c88bc9ecf2cfc3a2874b15021d1c54283db14ee185c2118b069ecb0ab47adc4bd02092cfe2e78b3f0e8a1d24541874b0e8e16e42d986411eb614242868a7d14ea0f6c2714f638a6230fa7b0c2ad097a19927aec35f0e293d6e3a58747167e190432187450b660f1c1dd8f5b1eba3d7e4bd80bb038d3d7630a87450e922a0c3a58a810e8e2a1439d85b9078e0f042af83650e2a3d6442e83a706420c8c3ae8a07122620b40b8866500b612e453a4f5b8e8a1d245418747150a16e42d986750cee139453e4f5986ca157c36a87151eaf210c7aac85f10b93d4e2de83c7078a02d40894f499e920f627a8c7490e9618027a4c7f30eb608327a3c7b11d73203c3f84b3f87762cfc1e085c30e9217243a38eb91e8d2cfe3a2874915061d1c5428b3f1ea219d433b8f4914fa182c2e1874b0e921d1c2de86010bfe083c78e864a9ea33d4410086150e8a1d2c5408747150a1cec044828d14320a9c1b182750f7e1f043ae8761105a218c38a859b0cc93d4659f860b0b92170c30a87450e921d2c5408747150a1cec2de85b3078e0eec0e3897b0abe0d9438a885d0eba20b45da86971e9a3c743258a77041e12d450382ab0cc92ed61dd83c105c52cfe2e485c30e8a1d245418747150a16cc1e383bb14ae1a6433c8f49167e071c5da8ebe9e9f083c3004f4d8e923d2e3a585fe9e93170c04486150e8a1d24541874b15021d1c542873b0b7216cc7a38201051a286432582a706c609d423b87c109d61d8453e88630cee155c38a4f478e8a1d245418747150a0f041dd82e914ae3d1633c8f3f9e7e2f5a7a1cee310852ed65da897a9e8316cc1e383bb038d2ed65da87450b720f1c1e083bb022a0b8c0b68a570232244a5dac1b117693afe75f8bb5167e1d142d983bb078e07140d8897a9d7f1d1444085b3078e0f041dd81c712f6020c0088ebf17ae0ba452b8f3f859e304275fc7450b720f1c1e08ebf002a29f40b8811b12253cf6038842e9e7701f40d64f3983c2069279bc2d704193cd63a587470c1a19020cec38d033a07aa799c2b7041e095a4aecf3306b60d5c4ae4f3392b20d8c4c64f318e82140c2ba85a29e5f0ecc2d581ea9e5b07ec0e14197832e064c0084f2b8baa0872792c5a31e4a2052794c5a30e5621a44084f2786e207ec0ca81c29e4b1d7c42286d29e4708b41504f218baa087a78fc077002106a628d84e4834f06a400581a69e270f2c26085831e363c4c2e084350a360fc2594cb2916560f2278ec3db0ad211ea78dc5610ac60fc278cc7dd07513c4e2608f130b813c5e1e583ee9e2b19b43644f13881e1292788c60d08fd3c3e03b80bc9e1b1d9440e4f0b845a0c22784c75f108920662d187a110be204a3e1c85f0f7d1d8e3b188190b45117e2ad861d04ea117c3e1880d90362032434c86b10d11e663cc878b90a21e2a783c23504ad1e6e41f879a9e0b01e40084f038ba60fba780c6090c911ffe3ff878a96430adc1b7820f163f2c8458f83c89dff19c42e64efd841e0dbc1704efb8c123be62e785cc82d307f40b44ef78c12173277ac4370b993bce1e680109de317642e6416f83fa05ba777c3cb00211ffe42887fe90af203c42b4eed8c221732775c6130b993ba641f87749dcf0f3c30984469dcb1d2c31b84c9057619aa1fdc3cd07f51cb639e872c9dc7217c3d04ee18e86198c76fc3a9106220cc3f04edd90be20b2429c83f10a53b6e03c827f01793b662ef85cc9daf0f34200478d904e1e3276ac5bd0b66004400b8ed38026120a75aceb508651d463a880029da33acc3cd4ec380ea3b0a3aac0030eae1d523b9c8510ee5200600b80108fd320fc40047b38fd2213c3e3475b8eb61eca763c74b0e8e3b1a767c3cf003611ac1f84ecb8e961d1c7654ea580063a941064783909e1e0a766c06b03620622765c2810c853b2620885fe9d8f11a43204ec58bce315a761c01b00213b060d881269d7f16e42d9801d09d53af61798b929d771f1c3d5c84f0f553ae616f86989d6f0b44164476b909e1daa3e6c8270f993ad600188011d6720fc3a846b18d62293a757ceaf07a93ac640788049d5f1ff4756c84f0fd13aae1ed84789d53082c753c0031d4b1eac427874c9d4701cc13884531d4306c40514e9f80ea00423dac8510f69) (ReplayFast.packedGroup 6 0x4cc3568bd9059e0bea3f8c3c107760ecc186822d022a0d4413447d383221d143a48ab507820eec18e82df14c11f063a28747156e06443a48ab507820eec1708f4514c1085e7b38c0b03222f3c3a282170f7f0f041dd82de8f7b108c1f6476587b21d7e7a3820a8eaf1d2c3a4833f849e1802177c2f307a50b6614d8230831f1d147b3874b15661d1c55b83bb078a06441478a1f0c322f3c1e082d9181502be0c88f670e8a1d1c55b874b15661d242d983c7078a0eec0c780af051e287c30c8b39160e071c4cb8095118e01340278606815f063c0c88f670e921d1455a8747156e1d2c559873b0b720f1c1e0808900263dd45838add02e2186448e8a1f0a220c8c05786d5118e213415684bd020a07663b28780831f06443a48745156a1d1c55b874b15661cec2dc83c707820eec01a818f02e22474288832303b2231c05780ad143e265c30c8f59023219d47b941d98e921d1455a83c7078200d42dc818f02e224741918511003602241778f670e8e2adc3a58ab3055a12f402181d9143e02dc4cb833f0232298219fc3bb03220f0416f41d98e7618640ec8665184620bc1ea875f0fe221143ab86d50f6219e4105418f806a0f041e281910e8a0bbc5088257000a3d9c3a38ab70e962acc2de85b3078e0eec1478113143e231c30c8b39012a03e44cb8b65038a0a6c131818f01dd0bbe01a87450b7a16e41e383c507820bbc08988c700822a0a177c7490e8a2ad41908237006a06443a38ab70e962acc39d85b9078e0f041dd8171123a180428880410ba2231c17480af015a298450f89970cf218647ac42d985be085e1678a6083230bbc00c81911e560b640c887490e96085a16cc19105de0064790419185de022410087450e921d1c55b874b15661cec0c88a9d0972076450f82110bfd0b0e3a487470b7216cc13ac4e30d350766153861906c609d43328edd0f7d0646177808904021d143a38ab70e962acc0ec803500b2231c0fb82ad097a04143bc875d0f7e0644530820f143e18641b1827483231d140ec805b123a01644638749156a1d1c55b8679032107663a28749156a1d1c55b83c10776076433a867905c629820ecc2ef00321d142de85b9078e0f141e082c3118e044403a81d9132e03141078a6102322a0a0ecc5bd078a0f1c08880c905de02241008f670e8a1d1c55b874b15661cec2dc85b307820eec0588a1f054e18641b18ae3160e09d43de87c10ece1d843d2886302e2070c38a891d02be05cc2ca8b8b03b207844f542c385de00642d983c7077603dc161820f018e030403b81c285871d142dc83c70782298454181918e921d1455a831d0e8e2adc1af874b15660ab40fb82ef00320804442873b0b660f1c1e083bb0766144408c8997038601dc7c0875d0fa6217416c819107521f7c3af88450da21a8c0cb8011151a0454161830d07a506463a28747156e1cec7bb89eb031e06445468aad067e154c3884f778e8a22141be8f769f031d243a28ab5063a1d1c55b835f0e962acc15681f7110a1cec3ee83a9032e0044546818d06fa27aa7bfc5bd078e0f1402c811285df1d142ea87490e9616cc1e383bb038e265c1778600950705c448e42ef8e8a0bbc5308f670e8e2adc3a58ab30b7a0f1c1e2820f0426095450f81131506231a7bdc5d50e961d2412286009dc33dfc5f742ef8e921d1455a831d0e8e2adc1af82cd0baa1d2c55985bd078e0f141e083b31ef61a64336860104aa0914089830b118e0f4c0fb82ad097a1aac6098bf90bce0bbc7704f7b8e8a1d1c55b8749156a19e47bd4f7f86163df617a83d29ef717543a587490c0209145fa85e718e1085e10b86009ef30f547a382089eef065c5464f758e921d1455a8747156e0f041dd86750cf23dce1748a609ee31d84418464b8cea0ba2323c64b0b86191a7b7c5111eb13d9e2e78f34814b0f141dd80a5042a3afe009828e814b16f41e383c500222cfc1078061014a01fc0874b3f878a0eec03c828e950706bc1358619012a031c59c4a818e961d24300805b0bfd29f63a5874917ae09543034a778e921d143644a758daa102c52bc8490d4320cc3fb469b8d42171434d4971823a046c4b84a198b9e17fa503c013002125ee00a8010917b22f4205491384020ba245ec3d109d514263b287ba87a714241e985b90b661392440c255043914263a5874912263d9a1e9c7450e922a0c4898747150a220453e867707a63c0c003801b1ed63afa1e9c7470e8a2a143a48a8314fa19dc3a58a81122629d459f85bd0b660f041dd83d314ee120c0448f6b18d2186450c80b5017622f44bd850906420c7452b8a069ed71d2c3a48f678ba217fa1e9c61707a6308a489cb3f0e8a1d2c5408747150a244c53b861718a53d7e3a4874707820eec2ee86a107e2007416f4a5794ae3d6e10782e89ea716e42d984e2986f02e40084a79822a0042489c913167e314a4e8c07b0021244e53c8035167e1d143a58a810e8e2a142de85b90b6618647ad8a191ea622f44898483011202ec4bd850914fa30dc7b589d0986f29e401a87450e922a0c2dc83c70782144461b49d18e8e1d1454283650abe1d2c54084bd055a07dc3a48a830e760f1c4e845098e8e1d1454283650abe1d2c54084bd055a07dc3a48a830e760f1c33b850913a31b5442188450eba1d7c3d0877b102a06ec08085a302e6074c0648f2f13a1)) (q (ReplayFast.packedGroup 6 0x16ac07489fb0afa0e142d18a4d096e12c40c78abf087603ac21c8413094903a63a587450b560f1c0a383d306f20e0454c8a4d01d206720cfc3c7078216e40b880350e8a1d243a58ad70a06204c3bc874715b2157c0f988870e76016c0288a9f0976168c79881030afa2b4406489fb0282067c79741498e961d141e083bb05520a945098a25041e0b7a07ec7450e961f743a38ad906ca07cc3a48ad70e7605240a2814b13f60f4c18c838307521d143a587490b720f1c1e0817101fa0bbc46580550c0d0bbe3a58745110e0aa415282a314262894526805104b6004207ec74b0e8a015c02d88cb0552284a07dc7dd0f4e1d1c3a2874b15b20d940f9814d0e922b5c39d85bd078e0f1418e811912560bbc2cb85030a1a2b2c54f8ab50292052c4fd83d307060ea40ef80c9021e232c07e874b0e8a16e41e083a1055203ec50981df00b627ec0a4816e81fb1d143a5874915ae0bbc2868a9f0a062b2c2cb811912560c743ee87a70e8e2b641b281f3029a1cec58c8149029627ec1e983830752077c15480fd1426016c57542ef8e8a1d2c3a48ad7063a1d1c56c8679108609d639d86d483b71d143a4874b15ae05140a18acb0d5a0f4a0a6c7450e962b7449582ef14de304c13a89710e8a1d2c0a689fb15ba24ac0fa88870b660f1c1dd81c302e601dc0cb835f00222a6442d819506fa1d9c56887a50af2076a1afc7470e8a1d2c56c874915ae0bbc537867906be25c4443873b00ee065c0088a99032a2b442a986e50e2109d63a387450e961d24177814d13f62b7449583c1076604a4097812d15960f4c18686c3153a09d42ee869885df0bbc1e083bb1ef60b7a5a4c7490e8a3c5253bc1151e3d1f7e1d481650fbe1e46423879092e31d143a58a768fab0b7c161414d92e21d2c3a2874715b2221c3a48ad707820eec1d987d516920c340a680110032006c16f8a6f0cf20b0c79f4b498faa25c417787450e962b7449588870b560f1c1e083bb07660c1c0f68b4900223b0c00c82df04eb1d243a385b90b6609d454e4b498e8a1d2c1d985ab078e1f54177830703d205cc351874915ae2b7449583230a2207d4044874715b21cec0c689a9153a157c1b2867503763d0c36847d58e8a1d2c56e892b0e921f54364866d153b1d143a585b90b660f041dd82e309ca3af23eac7d507a52a363ef83a88fab1d2c3a28971110e1f540088a7787760f0400c82df14de006c56e892b0b7216cc08e84e315851f563a287490e962b5c2dc85ab0faa1ab4565814f09fd25c61e3807515191f563a2874b15ba24ac2dc85ab0faa04545c984ff1e411f562d583c707661f540f4418d8b660f1c1dd818d03851f5609482ef04461d143a4874b15ae2b7449583230a221d1c56c873b0b660f1c1dd83b312e2070c33a89a90da2157c1b2884110861d9c3ae87d510ba0bf438883790dbe0d4454c42ef8e961d14443874915ae3b741778079002229dc4fd814d029e0f4c56586cd0d5a3b145fc4a778e8a1d2c1778edd110e01e40088add125625c433a874915ae0c8c288873b14ee1d7442186d494ef1d1c3a2874b15b20eec1778edd110e01e400881150b660f1c0e189a906ca157c56e892b12e219d40fa80890e7616ac3d0885d03761c440bc86df0a8a2b424b8c7450e9616e42d983c707820eec08a82e309ca070c4b88ac285df1d143a58add12560f041dd8c0b153a0bbc17183118e961d142dc85ab07820ecc188830907a604cc5658a7709fd0bbe3a587490e8e1d1453782ef0bbe0c4434c42ef8e8e1d143a58ad90e922b5c33c82ee953b1d143a5874715b21d2456b87bf14de19e41778add18161d143a5892b0f7e1d243a38a9d06231d2c3a285b90b560f041d9866d062213fc5a44f2182662b2a770c3c107760ba276ec7450e962b7449587490b7216cc1e283c107760064009801b04ae18042e884eb05d23af6561811d14dd304e08c89a89823174c2ff4c0b9d8a2dea5b2c791108e1dea5a4cacb02660f4a59fc5d50bfd2b7655a8add160f1d2c3a2874915ae05140a18acb07a61b343568c6095bb2b743a58745110e3c12571c86b0fa92b762dc83c70782004c0b84ab5878e0f042dc816c903320640dd443b8e961d142de85b3078e0f141dd847b08760204042843915a2043c0e28f2f157e232c4d489fb01aa05e45a44ab38cf23d72556c31d0da90bbe6088bf507820ecc5c8830905dd264e20389928efb168c3c8884710291d863b0877c833f067c0084aa78e961d1c3a289fd0c2e27ea54ec5d10d3122163a4874511091f4e2dc85ab09fe1f4c10b4a8d80ee3cba541cb3f0021287e3a4874507820ecc184830b0cda221627c86c68fa71d2c3a48745110906463a587470e8a06443e98ad89423302c63583c107663b824f5c5df043d265e615844f1895231e49686ad125122163f8861715ae1ab456547f18e921d1c3a28adb0d5a2b3a3e9c61b14511f062eb8f3483231d2c3a2819085f71d2c3a48606842f304c75e8bf88323185c30e8a24815f1f042e8874b0e92180405781911ece1d143a58ab30e8e2adc10b8619143e2cfc44280110fa61f042e8867503223d9c3a2874b15661d1c55b82170c32287c59f83bb078a02bc4428749156a1cec2dc85ab078e0f0416f8a610d320b0c2e4866d0cde0fb4208842309f6095c0b88aa70446247428186d510821d9c3ea87f107a6) (ReplayFast.packedGroup 6 0x97c2e642ef8b660eec1e381c5029a0f343a2854708be1bdc2e285c904ce09a413582ef089210041af875d0502192a1afc35f134e263c0c0894c88030f342de85b30b560f1c1d981e91e5e03b421c840107fa11ec0a783df00211d763a58749173618042ff8237080610447bc8ba28c970f340a6854708be1bdc2e285c905de09a413385bd0b660f141dd83b308fe0a3c21c8f7b05410d7e1af89e502f22a5a177c5b307760f1c0e280e90e961d1c3a280af088a19043ae83850c2e192c177475d81d21d1c3a289ad134e263c372861718dd1bde2a3845f0b660eec1e381c50e8a16f437b860d0c2611fc057875d03222ec41c28c6f188214c44d3475d8dee18343a487470b861a641dd874b078a3da237bc14d079a099c2be85cc8c972b4c0bd8a9a8afb0f141dd85df0bae0a3a2a3c7470e8a19bc30886fa88bf16cc2d5854488770f342e64439879a1d243a385bd0b66127422084470b86172430583fd0d2e0fbe1ed8482829b01fc0a642758e961d1c1f7414d810609d4043814c87df175c321414d8b7a0f141e3810f0b660eec0e28745070211fc0578191070a2ce40a688a2870b2ec40d88b3887031d2c3a385d70c1a190a18ec85d0eba20b433243119dbe199213ac083078e3cbc2de83c5077616ac043825d09520c4418e828f0bae09d21afc17b02ee27e218ec5bd0b660a0450f847f015e0c745a48a10863b16cc1dd83c7038a03a43a387450c2e0bbc55389ad02ee2a6a13ac3cd0e961d24300827507f90c4604385ab0b7a096c25483cd07fa08c413ac4110b7a16cc23d819d03b7083c161419d878a0eec3e0828e829b025c04c895e81d31d2c3a285b3078e0eec0a680e9038e26a20a3c41300bd03f63238191167103ee1e283bb041e17d479a828e81d3076c07481290e8e1d143a58ad906ca157c0a688870e922b5c39d85bd0b7216cc2d5819d158603f44958511064609d433a80fb031e3c7423f86150e2a21743ae88430da21a8c27f8acb09de0ffc61a40fb84ea07cc3a387450e962b642af8365033a2b0c07d8147037603f4495811914de03a4094814d0b7a0f1c1e283bb012e026c4658a25021e0c74147820f05b20c4218ec4490f8209d63a2874b01fa24ac08c8bb514dd051e3a2874b01fa24ac08c8a6f07820eec0a387a10eba210c3a2874b01fa24ac3a48ad70a220c8c13a42ef9752114c58e40fb83b603a4094874b0e8a16e42d985ab078e0f041d9817303d227ec0bb817915322b442a386f701f506763a2874b0339076e30980e902521d2c3a288870b720f1c1e083bb02da24ac08c811b14de2b0c16f82e30bbe1a1c2e6419d81fa046c49540fd81d204a455a40fb81f605b449540fb8e8a1d2c1d985ab01d204a41e381e913f61d1c56c88870e922b5c39d85b90b661444191812f025a2b2c1e984ff0a8a1a8c36186df0b9a03ec33a867909c229bc2f087be81f70d942af871101d73d5c36840e98e8e1d143a58ad906ca157c3a48ad70e760f041dd80e90eba217407580fb0c2a2acc38a864b14dd03ee0ce814d0e961d1444385bd0b66120c23f81db010e0bbc76a80fb01fa2b0c1ed8a9e85df1d143a5814d163203ac1e083bb160e24ac16f811914dd076e0ed87450e9605341dd83c501d60a3c51285b30b7a067423f83c7012a09c4465810f0c26021c132829b1d8a2eea0edc7450e9603ac074875d10ba1d1c56c83650abe1d2456b873b15661c5453786751dc10676075814d0e961d141e283bb015e06741478a250322026c59c419d81d603a43ae885d0e8e1d143a58ad90abe1d2456b873b07820eec30a87c115660ba453740eb81d21d7442e87470e8a1d2c56c83650abe1d2456b873b07820eec075861515661c5453781478cea0b8a075c14701d61d143a5814d110e16f42d981db090611fc1ed8ac3023624ac0ce80871da9076e17780e90eba03ac0a38f5303b50bee043801085df03ac211814683b702bc00a885d0e8e1d143a58ad906ca157c443874915ae1cec56186770e2a076c2f083f083b705343a58745110e0f141e083bb0766046c495819d00ae00444658087012e2cc42278b28833f17841f7419d878e0f042dc8b0702d9052603e8a78828f03ac12a82fa81d71d2c3a280fb158603ac3a2874b078e0f042dc81711256046453785bd078a053408988cb153e0bec07e820f012a289207dc74b0e8a16e41e383c1023603ea07ec7450e9616f41e283c7029a044c46585b907822bac02180fb82e224aa075cf7b0e8a1d2c2de83c5078e053408988cb1ea60f6c05780971d8a2c92074c7470e8a1d2c56c836503e605343a48ad70e7616f42dc85b3078e0f143c7884301f629bc074892b0a220c8c0b280350236044c56188cb0082010c5098a9f01d608041078a25012a3db415283d107b602bc25b845e81d71cec1e083bb01d503a62dc83c7078205b40a687450e921d2c2de83c7078a03a4465811300aa015c30340e98e8a1d243a58ad701fa2b2c07d8a6f029203a4190819f142503a63a2874b01f629bc07e8acb0fba07cc3a387450e962b641b2873b10861d2456b850302920ea440985b9078e0f041dd8171033e03a400a80eb85d219d436a40e9878e0f042dc817101ee1d143a4874b15ae140c443873b07760184074801103b60b8c33a86d081d31d143a4874b15ae140c3a38ad90abe07cc0a6873b0b7a))) (q (q (ReplayFast.packedGroup 6 0xb8c563811d14e1014e3a387450e922b6c02a831900aa016421181d70e8a1d1c02b88cd03ee00d4029881b0efe040c08280b1106e1f9c3dd8831106621243a48adb0e76029450a805b04aa24bc28880fb0da902c604480e90e8e1d1439d85bd0b66198c33280d70c2a0c7460c40a5846e02243a587490e8e1d142de85b3078a0eec11e82010c02173c241828f156e026451440538e8a1d1c02b88cd00aa016401a874915b61ee40298223049e2854190823a80af015421187470e8a0f1c2de83c5021e015c49780a5042a2b1c1538a290162046c4d642a78e8a1d1c55b804d01d21d2c135861b0c8e31a40548c22842b01342dc85b309d502963a38745009a16e42d980b30149075e02687470e8a03a41e385bd0b7216cc1e284bd096a233455b810f00ae02cc49780a5935a046c052405981d21d1c3a282ab055a285402c88cc81af1d1c3a285bd0b56124406b40a9809a1d1c3a285b90b660f4426d80a480ab1d143a380a9125e1d243a58607049e015446680538b7a16ac1e283b300a502a605481290e8e1d143a48adb1542143407484b9006a1d2c39d81f5064605943ca879710361f9c42587fb0daa102c1e8860704aa03ee02687470e8a1d2456d85b90b660f041dd82e909d629c433d8ac681af12ac56040a98e8a1d1c55a892f154200d43a587490c0e095405487470e8a1d2456d8323009a03a439d85b90b660f041dd82e914e20b5c17783d1023a0292054c7450e8e2ad449785ab07660f1c0f689fd154200d40268a7d16ee2d340eb81f10e8e1d143a48adb0a1a03a425c804d0e7616e42d985ab064604bc56785010d461b4c4228849108e20cc40a87f70b46102c26c83d1014b13ac563405389560a843a38745158203a452886550e8e1d145608a5101ae2da2028c81b0efd013e15684bd020101362e886750e8e1d143a48adb0e961cec1e385b3077602a40268f6b009e071c4d68051125e0c8c28886d5108a211c3bd882f00a63dfc300405383e600d407487470e8a1cec1e283bb119a017415684bd1ec2095407d810480a302a42e88a80809f02a42e887470e8a013c540892e809f022405480350cea1d1c3a2874915b603a439d81f50646144436a8845108e1dec0278f651199013e3a480a91ed617443a580590c01013605480350cea1d1c3a2874915b62224074874b0e760f1c2d983bb000e005c00982c3038e26b40f9804f1542181c25c850d00a2013449788cd06460ab436a8845108e1dec41781051ec2025430a80a51451013e3a38745077616cc1e38013038e26b40f98015006a19d43a48adb01d21cec1e28053009e24bc46683230a220ab425e86d5108a211c3bd882f020a3d8407dc0950c2a0a3c51440a9878e16f42dc83c1077605c47b5821501520b0c21380eb01f6006416f40fb8e8a1d1c4978889078e16e42d983bb14ee070c4d6811b09c62b1a054c7470e8a1d2456d83c7078216e40b8892f0a220c8c33a873b0daa212c40d879503ea085409481651ed6211442388151086217c40488890b7a16cc1e283bb07a20d8c05483db156e0a9c0e38113135a233408c8041012e29c450a80fb01f90a9e07484b50e8e1d14444873b078e16cc2d583bb011229dc0e189ad0aba168c22d84290a862b4c2978bac81531d1c3a288891ed60d8c1e383c10b7205c449782150ba216cc1dd8ac707e2046c4d681c3038e02a408a82a686c70f7c1f08f5e842b3dac2e8836308223d4410a82c30b7216ac1e083bb07660b7c1228309169213fa10ac7450e8e0f1c1e085b902e224bc3a4821486c71d1c3a283c7078216e40b8892f0b7216ac27e87490e8a085610a866d0d8d08563a3874507820ecc10a431d88b2120c55b431986420c8c50a805b125d0bbe25c850d14e9085618682ef1509071630981918cda063e2e885cc829b0a6c07a40eb831e07140a683cd0e961d1c075811503220a9c10a40fd8e961d1c07e80ae854f1d243a383c1077600441f2801d05be1a6a075c18f054e03ac1e983c107660854186866d0e9217743a3869707b63d2a153c74b0e8e06460578647032109d61e6801708260fb20c8c19118a508562de85b308f6120c305827481d70bac5a483c7078216e40b683bb0b66071c0c7867501d21d243a285ab09fe03ac17783190c3208544d582a7133d0c663a48745144e2884153c6ad054d08561758b490b7216ac27f8675031e0eec2d983c7038e0f040b680eb05de0f343a587490e8e1d1410a8acd023604cc5628b8b09c60e0432342ef8e8e1d143f882a7159d085639d821481d703a43a487470e8a1cec47b88db125a24bc494840106c6157c18c86190a0603ac38a421586463dba0cec66d0b99063e2be81c5029a0f343a587490b7a16e42d985ab033a0a041778a1f07a62d2450882150022045418e84ff031e120c7a7838488bf104c03144018e921d144634385879a1d243a3869b07030f6c1ff4215842a0074161431d822a1f4a177c14d038a3dec0ce42a782662e4a0cec3bb0afa0f343a487470b7216ac1e283c1033a0a3c31785cd0cda0b7c34d82c307b60f941ff8011022a13fa0e2c3bb07660bbc1a882ef079a19bc1c0866f0dbe19d41e6840101d202bc25a85b307760f1c0e2874b0e8e1d1439d864703220e144d6895f0ab61c34153831c870316f42d98401070211fc2418613087317742e644018afa) (ReplayFast.packedGroup 6 0x10341fe46ff88220ff237ec6ff0b921bf2463c2390411228e00b873a911317a42f18e12910f13b442f486b8f520ea242fc41107fd2176168820c90af174c00d873b07da144c2b485c090ab180c2ff833310a3145c36e484f8796174c2e6484985a20b1a423cead0005211617582370465210e1218218907f057c011883b827a1e34280483980421d52419c7550f9e0b1a418c327061920be16982c6904f132c08848218dda173240ec23f04611e863d087c6903703e40504817846e082240ac4ed090a3b5a409c0230ea920461bb8722901f0b3c3fd480b880612141fe4809804203e43a8876d0141201616887fb858e1fe675d820c8fef1fb43d286248feb01dc00d8eee88730f2c33784388fe31c1432e861e8fcf17841f847e5803a08823f1c66f1db11f86229842e8fbb1f0440347db9ee21e5a3ecc73f1eb1117e00b845e83871cfc0e147d78e822aca3e9c3271e151b563a086d48da71d0436941bb83e606ea395c73d0e5503fe0fb80fe8da31d04368470f8e7e1c3a082c1f7020904060fb81008ccb1d0c332416583ea0592388c73f0e211c5639f87148e1b1cfc38647138e7e1c4a330c7430cc11f163f387c48fa3206c3fc47a990361ea23acc7d90eb11f063ec87d08f131f643c447718fb21dc23cfc80f0f3d1e1e40787868edf203c3b747bf9066202a3dec8470fe91eee42f88088f6f217c3eb47a7904e20ea3cec8270f391e1641387848f4b20fc410476d907e1db23b4c8510ed11e8642788388b4720742d14797902e168a3cac8150b451e0640985a28eff20442d143a98fc60ea23a6c7e10751000e3a680028eb31d64001474f8e9e000a0f8c3cb1d85040e0fb810283bf07c40ef42c383fe0b0a0eec1ff03b9029600d80a4833f00740cf418d8796063202ac3cf00a9013e0fb804e8eeb1d0c7b0476787963c6a3aec32d1e651d4e00c8eda8e770f2c7814739865a3bf2089c1ff022504360ff810c822307fc08843ed87960fb2087c1ff021d07060fd81c088870f3c22141ed83f207b20f4c1f903d119ae3a5866a87d70f2c1f543f187960fc21f4c3cb07d10ffe1e683fe87fb0f341fe443f879e10fa223c3cf088d05c60fe817082d707f40b5416d83fa05b2220c3cf088111161e784448e6f182c76347238e8e1c8a39ac7450e711b763a486dc83d707e40f547338e8a1cda398c7450e691c863a287328e3f1d14398471d8e8e1c8238dc7470e3d1bde3a3871c8d631d1c38d450380f2140a0d4c3cb0351014e0fe80528d5b159c793467b810e3b9a331c8470f6d19561d485a31e1a1f92325c7db0751191e1d487e70fc912b603a81070181129e25685a9094d186e235828e8afb30d42f28c568a8f3b145f5414d80fe053202cc07f00b1143637588571009140e306828704cd14063a9800289b30a6c11a40e181f20382263c2d1040d0c66037831885f30be45fd44b98cee290225ac82710a9116e29f86f888033d8c5d643e58b5615021e9c617015d0f1e03983858a6210ca17ccc1505e62e5a10bc2f916f6085c17b8bda870304540f0815a85f3085c17a82f916fd0aae3a4874505560e0435486a714690e063a2874905560f4c3568a4486c71d1c0578a8b0dc22a22190ca1b0dc6288a18ecaab1552186450e4319839600a407180031d661dd202bc0570f2d0bbe34186910b990b0e15c810e855728e43588a42854f131c2b185c0842b1d0c33141dd899e043a0ebc747065e1a3436e41c783f6071a0e1c3650e2506a600b85d30f79014e0a5832900a506362ec83ec81fb000c768818480ab01ec22040538a3205b2026c21501fa014c03a80c90e8e1d1444480e9078e16cc1dd804d006a041c00888cd03ae07dc15684bd020626b43bb81c3032e06340ca886b02e62a6c4fe8ad30f4a0df42bc81dc809b01341e083bb0e8a1d1c2dc80550b6613ac563874915b60a9c33d81a8854f1d143a383c7078216e40b8892f009a01542d984eb158e03f444483bb161a046c0af89ad172229dc0e140fd80aa004c00c80fc842b1d1c3a28f41135a075e02a804d0e8e1d142dc85b307820eec2758ac7023e06a61718a7080ab06a421180548353174c7a64059853609a2029c05300b203ee3a58749015310446084059809a01645b680a901f50166054805300b2107420880fd809a1d1c3a283c70b7216cc1e083bb05d205c42758a71125e0474563405980b203a43a38745154212e43a48adb0a1a014c1f984090ff2206c42580a9009a1d2c39d83c1077617fc2e982e901f62ab453840598e8e1d1455083c70b7a0f1401a8111119a03e402c40d78c1a176c76540b1864208f2054c0530e8e1d143a4874b078e16f41e280a9119a044420e8b3e8153014c054841d0152005407b825500c102a605887470e8a022402c8055154101663a28747078e0f042dc8171125e01343a48adb01d2010c02c80a9161902c63a28747078e0f042dc8171125e080402685b30776071c4d6811b02322b1c53884eb0bc202c404a8a29041e3d42058c3d10e8e1d143a48adb01d20f041d98aeb00b201045508a1507b62c8407e40a588d601ec05f40598a2212f415681f700860414205878100af1f9c3fd40538e8e1d1402b8aa10b7a0f141e38053022223343a38745078e16e41e08171125e010c581405780a6015602687470e8a0f1c2dc85b307820eec0b8892f0352)) (q (ReplayFast.packedGroup 6 0x1d2c3a383dd1562174c3a387490e962b5402683b3132e181c35383f915910f761d980d70b7a16cc1ee43e387a615f45a485d518ae0ecc2e280d70e961d242de85b30ba611e432b85d10c0e107442c80e9110a2ae45578a0f15460fe455286a717b22c4411c83e317f12ae61d985e3132d22163a587490e8a16e42d986c707f2138455d8aa31572113c33b8c2890b316f41d985b301ae11e430b864d015d195e1d98c3e87cf01cc21943e3949208c21e9c5d30b7a0ecc2d980d708f22d2462b83e707a60f8a1f3c65700990f4e32883d287c7195c07443dd88f20f9c1ee83e30e751f5620183d68c431f34163461f87f2181a1d9cc5716920ecc5a9804d0c9a0ecc36f804d0faa2d34310826b1692170c30f8449164a221442c4b25810e099c22283390a4e1ba2310c3b3169218845a9804c8c432c941d98b49169a19343108b538ba21c1c62e4b4d904a22163e087998e921d142e286c905d6301c2e885d5058e31741688bca88b703a430b804c87670ecc2e187450e8e171437c8c6487672c9463287490e8a171436486c709da149c2e187470b7216ac37d845b0672221427e85ab076607a417583c507820eec1848b87169a2d843cc8aac969b12740a64799839600a4037818b0f3204fa442c5c5110a15f222dc5c50b861d1c3a2845a9693035c6294b3f8bce2fba59cc7ab04192cd604384449657276c4e5813311c1279637089e4964301bc4cf4b1d810e099a58cc08704d12c3603d846b08852bee02e85f500bd2b6e13f80190439293e17584d894971a8c3954a498b7a16ac14d84a8948f005412180628973005425c481983e60d8404d88188973090c10e40d78972035a51dc2d70415035e06b874b0e8e16f42d9860d0b9e190c3208a37850e11ea517ca2f1852136c6104a198bae17323abc34f0a051cde22483d481d70bac42440d78e6e182c06b8c2701d61d2c3a385bd0b7216cc2d585e717be173c7a887570c82190c1168afb089211c413584d9165620245654401838e069206bc74b0e92035c2018a1881af182c3a587470802173c135860b0e8e1d2c32080d708923d4411b83d50fe61d6c1048bca9463179c5fa4a1f861a08ca32cc06f0ea903ae075857d079a193e3068ef8895f1834143807904c910062e7864285f312bc10bcf550f0102b603e81a3015a03ba075cc5701d6076e32c864f01d103ae2be80fb042e08d417581db18ae1d2c3a385c50b92190c13580eb05f230a47bd8bff100a2f0217cc66f0cda30bc3938c2a81d715f410b823103b61d2c3a385c50b92190c3a48745009a293c17c8c29050e03aa17cc6750cf21ce4518421783b61d243a285b90b66085c0268a4f05f219b420084b981f615f217cc1db0afa28dc10b81db0afa03ec17c44019852138425c42f997be0f041d9830b1efa2ffa10bc2170ce2315c2f385e317f10aae041834f04d1085e0ed8c570afa0f041d98217143e2cd41848ed707fe0aac17c83df8bce2f7a17cc5c50e8e1d2c2e486410afa0f342de85b30b560eec1d9846907be12a42a0814906a2100451d86e314910aae2f38bfa842f085c17c857d03b61d243a282ab0d9a28de07d8c2a85f3315c2be84f90fa9085e0ed8c570b8a1d1c3a585c90c8215f43a487450b6616ac10b86cd146e0be43268a4b0dc22b6c5238bff08d2150256dcb8705e62faa51bc74b0e9228dc3288b0d1465085e3a58217163128be26d8c5c945b28c451686e1145d076e2e287470e96172432081db0c8609ac224857d15b608dc5988281163a0bac59a83ff08062c8460388051795206e034881a966b1b0c3394b318ce2315c592c5e318c12c867bc8bd6901301a44044b1d8e961d241e283c11e0e10742ff47d598c21c9c63241db87a2076c1e083bb0fa9076e2e287470e96172432183d103b52c663268a3683b7076c7a84b0d87f217fa583c6090fc52c0e37c8c7695d7182c03d847108851cde2ec873695bb182c2214adb8b9e3d4256cc2ad097a2b5e41a866495a700741f64ad18b8610641ff85170bfd2b3e15a866a959b0e5c0f5405b80b60cc40b84acb96a62d542e04ac78806180a562c02519611fa63f4842e95871dc44034ac18e223d5478c4abf85d608ca53ec24504650aee2ea8255083a29f410e83fd0576253255bc0291015061e280879d030d2ad61b782af07912ace59a8b3307912ab65d68bab07912a9e27d81569543114c2278ce8953f147c0b64a9d857619aa54dcf090da92a6638585530ca92a5e26183fc951700943ac4a858fd210c24f5c25305b627aa540c4db147129f62ea8255083a180a53cc40314ef13b41ff4a75848a08c2528c4bf09512936783822e9147108c4514a458c06290e15a894c94833ae41ec4a39889e0f62405c751133e1fa44054a358f660b22514c2cb144f1f342804a258f660f62063c0c7000a030a511c7030df20db43914a218a9e0f6250ec01300c5285619586dc942710541fe431385ee0b2a187c313075a0c3a508c5d308220fb2423c84707b127f675c8eb113f70f54405c80b085d22262f58888935b107465349ab8bba0fb24d4c24d0461269e20183fc933f211c1ea498f849a0bfc1194971804614024afc4c90cd52536261866a925f0084687492d834a07ec0de85c0831f19bc0c7492b8bea08ca494c2f7109123de3b887f291b73b5c1ff848508062336757842e9197) (ReplayFast.packedGroup 6 0x27fa505c5bb077e07ec1dc85b507860ec40fe8b2917ba2be400c8bbf04ae08e44a988ed0236138c5054b93898a2e4a5f7c32d064a08ca01fc7871d721d54092803f07ad2fae00c828d04412f960d18567038d2f7e20e83fc96cb0ab425e82148f2b0c8c288816516ca040a226c44b089a1e52368c3230da12f6e28d851307fd0a2e2d285b109510a26144828b05c92f66040849d08852f5e3078efe97a70c0c11a4bcf89b60f5c0928bcb8f121fca267c4cf02212f1e1198391064a01320eec01503ba2f061948232969301e4523c27f04cd077602e81dd148d12262448b49091e124471a4b499c7a122c71c4a3d872a28f43904843842608c2329c843064a194a12dc25b052a09645a44bbb84ce09a413e8277176b0a6417244899a6634b42448d2e84b709142ea8005043a096c53a432b848a0cac1194bb184b229d25a4c24504ca099c53e861f05320c945a44b9784fe2e5a5d6c2810bb619125d4c5d5002a095410e828105752e8e2ea85aa9737177c0ce4b9784ca099c2e08b0290b315bc42c4b938566039c0874b9184fe0a042414b8b8c260e641c78b18970f148428e819e96ff184c1c8838916312dee1cc8aaa96ef1bf4381866f0e452db600e85e1010e184c5648221043a099c1b38b1c90b3216438e8b6986da099a5b0c0870c261f9e240801d0bc21f9c2228ad30a36160c2b084c105cd2d5630984810cf62d4e1fe8ed7154716045514b4d8502176c3244b03803209fc56d8ac1160608825a4c36705c92cfe10b871096630a441324b1184ce099410e822115920d9c5884b0386ce2c0a592c34f03552c763098a0f04ca2c461c58b0385620b9256ec571038d2b563c4812695930884196821c958309fc00c8adb065a088255ec01504862ae255dc56905cd2ae610e836f043d1206043844288fb12042d8847c9087005442142198ea6006406282190996090c0884ab58b1e1cca558c36b0179186e234861a955f101c1ea4aab8b1e1cd2554c33102a928fe51f8058951309a41b482648ae72a242b981a6954b093c1184aa38a2a0a9a544c0830c220d3c37e870304ce069c33783770e46140c0e34a83850a29961a48266947b0c041724199846228f413440c3850e140c061836b03323cb252fc467081e0b9a524c0870c262c6451fc231147b09941c48327056d28c613482b704c928be1c98591094e12a40f684c102a60ffa507c61316390ade15b836905c9280626d83d69373091430249b583fe07f400a824300b9265e0ff81f912df0a6c077494f8bce30321efc1ff03f203ba03ac075020e004c1ef80bf06ea3cb2496ca150d6e3bea484c6bd1429167e2cc859d0b3e1b8c1bf8ac091d31f0c139488588d22b72000c001006e027a42cc3770c7e1c72292c525066a05c242bc2c102252056292816c8f3317d42e6475f831e1c8a3a5c4f91dad1d260f6830705411d1e4748a010236253a30fc5d50435170603c82650716099a2dcc0c5017e0ae408845b380521dcc3c580e3102a04fa2bec24d060208ca026c04d1569151e026885688b7013449642a7809a0a9a1e4c04d1e250b9e02685c085cb01341e441db85ce0ed417240af84f60992026c0af009a0f3c0ed861e87831d6c104404d809a151a1ddc3b313ed03ee5348909023625ba026cb490afa1d7c63287470b7216cc1e083bb009a19b46038c5d0e0e0b8c27282d314d203ec51740e982f22632026cc6118ae31940ed874b0e921c9c074804d08b6186430085ff1ef603ec11b840317963de4610475f815e0f3c0ed8eea8e8b1d7c1eb4653848608ca057c0af0ca63192353c01b08f1195e3378eec8ca7076c2be83cd0c3f2cc477645bd8afe0e1c79445ab8ce23bb2256c99513d205dc54443e585c608821b1c933137205ec4da431d820e017a108c611069e099a06bc36314c902be5a485ab18ae16f42d980d70afa03ec23c8c3f07ca12b43a580af04220c7455482590ca628f22d5cc570b7a16cc06b857d01f611e43a58c3f0e8e12b405786e10c9a2ac21f2c5b30dbe0f92256c0d718a6113c61043e385e60b1a1e9ceb907ad0aae30882aa878b13e418543b3952a05dc4d243638c32285a18ec747015e2aac371836284231d2c3a3831c83b70f4c2fa83d3046e0ecc0ed8c4507c609ac1088bc704121ebc3e683c487c715f41d981db188a170c2de85ab07c60ecc2f38be487bf004c25643c58bc61e6462541db8cae174c1d985c30b7a16ac2be83fd095201fc0ed82650536315c1ef85d1146216f41d985b301ae174c23c844f015e193430f41db8b7a0ecc2d585d507a615f41fe84a9090a0ffc32b85d30ba208dc2e385c50b861d1c3a283c5078209ac353825703b631c45e98c270412113c3d887ad1d621e9421586250a4e1c1c58146a781ae0eec1e2828f0b720f0408380131506017c0a2816c83b70ecc52485d3184216f41d985b301ae174c23c844f03b5187e2de83b30b66035c2e984790baa17441e083bb05d2187a0edc0af0e96076c3268a3e8caf17541e9823701ae319c5e7865704d608243d787cd0bc61e64635465781ae319c2de83b30b8616ac2be83fd095201fc132829b167d187e3a587490e8e2ac4557867914bd0f8e1fe84a914920f7603f826487a7315c1f1804d0c9a0f8c1e9857d0b8a1d2c3a487470e8a2af41ee861f0d8d0f763a3874b07c60f4c55e857d1692)))) (q (q (q (ReplayFast.packedGroup 6 0x16fc03f80870951310e0ff81fb07720f0c1478079003602fa620cba71636114c5d7450d88d6006c586844517b20f241f6438580e60d0c29883850e4e143261fc24f0466018c3028329102930e65ed82e6986b149c2234c2f855e0a3a615c129185305cc08b458d82a616340f44a1d821e287408844818c26120215cc2b90225309e037875889bf137426f82e6984b11a42224c1380e2304a611c3ff09823b5a610c36f05bd28663368a18983319c43048702982f111425f8446982b182433787170e011a9e06380bd0ac61a9a609c021091e3ad2091c007000a3ce2000c001024502d605a80ee98230a7414b82e4981b001c0c980c4981711ac2204c07859e2ffe10682c904d60ce41334a238c1e288a0cfc3cb033d2fee442858308892e2e30983ab069a2e2c5bb4bf98822174c3014bf7800e02fa5facbf500d201c45974bf596b201b458a4b3b84e208224abc1ff167523c60fd81fd11e2046c4ab43c5877e07e41d881fd02aa0f140ab4bf197e201a40378b1a97e32c540358b46977f0ce41644b7d8026017a455c5eb17c1036e2f685e917ed03660fc81fd022a0c1c0aa40cd83fe07e406c80db019a22aa215c5bf0b6a213c2e685cf09050f7e033842b07be24345be43df87be01a45ae43df87be245a5dbc1ff03f203c25becc3307be245c0348b5d03fe019c59dc1f912de2ba2565cb2d0bd22d02486c1ff03f222c624e80f087bf019c0fd81ff07be004c05e826b017e1124565875303fa2f2460282cf041a1ec475c83d50806017a3fcc5e717cd0f7e21581ff03f61d4c033890d159622c41ef8b5d00de2eac29f8c5518c62f2462781f9167610d406380bf04d6001c0d183390ff2301259dc613079e12041fe844908060f543f787a7165231640c885e318bd2ca638384db05ae19fa58bc5eb17cd2b2e21581ff03f6029460e48b187be30cc2dd842b03fe07ec05285bf084e019c486875301122d745e48c4f160201bc2038bab045a14fc05f80bd18c6112413583d51ef21fb411b87a50c46189432e87070c06174462c43df8856019c0ff861303f20f7c14d88b115952be62f68af495d317b42f28bf0959707fc0fd80a5011216ec2df8067017e2f640098427045a2b2c60b85e518492b2e5058407145730e42f38be094172c5c57a49ff9866101c11c8f78938717b45ce4917877e0ee41e183b1156523be5d2840715e122c621a80f0885710ac61e47f9859e1fe4164442b885601c45ae442b885607fc0fc806701de265c48b806d00e62ba41df81ff03f207ec2da83c303fa1d4c06380bf018609ac12c80070026006c0d18af104ae2e845ce8b99175e08e422788b111de010c7bc4953880e08b2215c1ff00ce07e407884850b5a16fc4cb84a3122e01cc215895292c30b3c164442b83fe07ec3a984490b5a16fc2da81fd0a4e2eac2a08be717920d3c108850304d602e421584790ffa051c3d588c71601254e0368ae8922f2f8c2f38c4291db1b5c34c48c197ce22de2f68c32913f179462a4893974a17a45db422d83fe07ec0fe88b7045a227c449811b11da2302486c1ff0b6a11c406148d586ca1c42116c22d116e2ccc00c81fd03f623541df83b911da245c08f82df11fd08b65998013003222dc00380051456243457c803702be2e041168953059e2ff24a9c1fd03f20554175883317f908b600381fd03f2243445b8b3300262be40af8b8102aa01040028019145616ec2d683bf03fe0ee42df85b514162ff416f82cf138627fc065822d01de2b2a486c005000e2ccc00c8013145607e40fe890d0082258408c8b7d15de055c594895316762bd42f685eb15fa13e45874b2983f22ccc00c83bf07722efc0678b28977f0104154831f01fe1dec331822704752df65998005000e00640098a2b12c204644868041077e07e41dc8b7d15ea2cec4a9812b16512cee0ff81f9167625bc5764b3b877e07e41dc8b3a96fb00140038b330032004c4868041162d2cee0658b2985be270a58bc5e7161125d62e886d70c092586002800716660064009890d00822584515496995ea17ac5874961877e07ec1dc8b1715ed254e0ff81fb0eb2000c4cf87f30f5611241eb80c7023a09ac106490d94560efc0fc81fb07720f0c0fe890d1276254c12b8961045a05544ba812d05be07ec4b482cf16f925860fd81f9127628ac1df81ff077203bc4b080d316a22c5e16f82cf12d128ae1df81ff03f207ec1e181fd15e6057c0208b7502aa28ac49d895304ae08b40778b2912c128ae0fe81f915e6057c5ba815500820efc0ff83c302322c5c4ff89c304ae08b40778a2b1653034c5a54b17877e0ee416f4ae99646179c59d4a0387a61f3a486c11b02321d12476c5bb0b6a138a45dc1ff03fa280c4868041117522de0038005077e07fc0fc81fb078607f400e801700362ba445b889f127623540af8041162e254c0aa8257045a03bc5df8960916f005c00d8ae9116e08dc47648b7802e006c574801d000e00141df81ff03f20ee41e181fd1652057c08c8b1702aa0b7c45b89c313fe095c11680ef14562efe0698b149653006c00e8bbe91db006c00e88ed16522efe1d883c3077e0ee458f81fd05be2c9c16788fe96530efc0ff83b90232010416f88b691db0efc1dc81fd11d9282e1df81fb07720f0c1d881fd1416007400d8b1f04ae2ba4591823912a623b6476811905be) (ReplayFast.packedGroup 6 0x25f42fe8950836b07ec05881790b7e0f0c0da866b131106d60d980b102f216b40fd83b10e6a1ccc35183b318c215642a9898d0dde06d22acc0b111a607fc0fd8179113a12f42bc81ef0e590ece2d683b10e6a07fc0fd8179113a12f415687430af2234c0fc81ef077216d40fe86bb0cf225cc0ac8985025a0c5c5c485050dae1c8c5c78a9901d106d60fd8873077216d42a9854f131a260c1778722836707ec058817910e607e41c38ebe816302c42df83c3036619ac54841b383fa02c448a855915261444191870903f6261c0ff88bf03f227740f783b90b6a07541d9871d0e4606d40d9804e836b220c0fc89dd03f60e1c4d1835e809f013c25e82ad036a1952027c2ad009d0756156832306ca1674027c1d503a60ea4028804e8b3b0d942af84bd055a144419186550b4607440ec804e8ab31c2405881fd122a07ec4c381ff117e07e44ee83210b760efc0f783b90b6a244c2ce831f062e0c6c5048a7314b617e435d8a9106be12f42bf85590e461b742fe83b30d462a1c2af850f0b7915660fe891503f6261c0fc89dd03de19d4347868d151e0ecc2ac850b167d1c26058888303f2277419081fb077216d439e873f15ce0d7c1d986ef0ebd16760588383122616740fe891503f6261c0ff88bf03f2277419081ef077216d41e183a91e322a34028886d1eaa198c543886f1412010408d8a8f0e121c8c1d985f70abe070c11e8a91040212f430c810514360224147486f81620e0c489859d10dd0e0e0fc89dd03f60e1c1c1835f0d7629ca489c1fb0162261c0fc89dd077216d41ae836514b631e41d9486f83fa24540fd898703fe22fc0f783a910da17f4543486d80a23aea384c6750d160ecc2af87108b3b07fc45f82a9055a28242fc8a9081630c840ff81f903de07ec571870902ee0d6445680b10b2e16742cc850b0a0a143c28889ef13e2279c4fa83790cf20d7c34a86b90c8e0aa415689b30bf627ca35cc1f9063e17f44d946958b760efc0fc886f10ce1cac35186dd0cea1a2c34a46798b5a0ec435c873486f307e40fd837906fe273c35d835e816307e4384817703fe22b41ac8ae3077e07bc0fd83b90cf226cc02082a9063e21b41af8ce913e61d0c25e8c7706f2273c35d89f50362041408c877b13923c2433186d5016219d44894c77863e0aa402083a900a23aca436cae3063e07fc0fc8177115a0aa4020835903de16fc1e1873d06fe0ea40d88051020a12f463b467983f21c240bb81ff115a2b8c19081ef03f60ee42da8e350cf20e7c18b83230636273c4fa89c90bf227cc25e86bb06be1ca435186bd13e215ec395886d0ec6315c63cc68d0e451ca60fc81fb02ee1aec1af81ff115a12f41ac85bb03de075c50a8c5713ee1bf433a8c790e22218c4328f710ec61ca45b246bb8b5a0ec435d87348cf31c240bb81f910f607ec33c837f1d7f0d7c75f8c678b5a0ec46334ebf877216d438e8ebd93461c8a633c7350e6619c463346798e1205dc0ff81f9115a16fc1e18679055a31da33cc70902ee38d40ff81f9115a0d6457181ef0752014475d89e70cf217f44fa46958e2227da33cc70902ee07e475e89c915c607fc45681ef1c6a0d641d480511d76279c2fd89f30c8e219c1dc85b50cf21c8c34a811b13dd3af6384811915c519e6384835902ee0c840fc81fb18ae27dc0e187110cf2186433a89c90e720d8a75dc04309763ace0d881049c6b07e43a1874113e617e44fa4c778cd627ca634c68d0d1626964b6811d13351c260fd870918d22692635c6a50e5531a60fd85b507721c74391866f10ee268c381c6110e05268e2d683b10dde064439a470983f207ec4a2837d03fe228457185bf06b631a44d183230a221c2463587050dfa1444191873f0b5a07bc1d88647109a1b4c35187348e1307ec0fc83210b5a0ec46368c770e620d7c0fc81fb128a15fc39f81ff114207bc67489a1055a12f43238655109a1c2436a4ce98b7e0f0c3354c778e7e07ec0ff88a103de16fc35186d3109a191c635c2a5055a256c54e89a098d31c145718c690dfa31aa638c68f133531ae1908c6d03f607fc45081f918d6268430b8619095a256c6378b13008601044c885fd12a931be0ff85bf0b6a07f463785fd08463b4c02e4c6f83fe0ee41e181fd00ca017c12a8ebe98d707ec0ff88a103fa17e42fb895500ca01045894c698b5a0ec439a870503f207ec4a28ae3064207f435986bb0d7225e40ac812d172a319e3088700864316b41d886df0e660c82632c1ff03f2229c15689de98c307e40fd89e102f2262a074c1f903f603a2469c1f903f607f4469817911c1013e0d8804e98bb268c0bb89f498af05dc2af89f695c707e40fd81fd11ce05dc46c472d8e820c8c2888f24864316d41dc86df0e3a07fc0fc81fb0b7e0d7c6298c4b117e2b8c39682a5055a0c8454e8a908e5b07ec4c385b507721b7c38e8a950abe0d940fc89dd0afe0e1c0fe891503fe22fc39e81ef18ae191c437872d18ba2a443528a930bee2a1c25d850f0ca931760f78647106e07fc5b288be98af07e44ee857f03fa24540ff88bf0e7a07bc18f832314122a4c2fc8a91097a17f410a8a87106a143c3b14ae383f207ec1af85b507721b7c38e8c53189616fc1e1866b0c9a2a4217ecae305f921ae096831710d6077a629c1f903f61b9c37183ba989707e40fd86e101d303a44f14c458b5a)) (q (ReplayFast.packedGroup 6 0xc5c437831f14120e9c44180b10b760ee42da85f9125a2a4438d81d50775081e33a81b683ab157c39f817503fe22fc0fe891503f2277437280b10c2a07bc0fd81d5097a23541c18775106a20dc7b880510c8e272c18b8a0910de17f435d8a8706be143c2bf8796836f07f448a81b70232296a0dbc3bf07720b8a0bac6e503f227740ba81ff117e07f448a80b1074a0d840db835d06ca286c52d8a950c6a2a443428041040e282433a87388d0b07fc45f84bd01621854082805115ad081e50d80b10c5a296c0ff88bf03fa24544418041008600dc5048a870eaa083c3d882070f321a145ea42178e2a12dc10b4311855a12f418847db83f607fc45089870dca02c415282ad12b618d4461468383fa07ec46c86830d0a2692386c63318950ece25e87db0ee906ce37281b311a602c460a86750c2a07e40fd868906be0ecc0fc81fb12720e1c2bc81ff113a234c0fe80e91896154c386885b10c621a47b8872b0d461dd44c485f90bee26344a841b38162305433a86e50c2a07fc0fc81fb03fa05ec0c0889b119e1a241af86e70aee0dfc0d9894b06b61c3c42d886310d23dc439586a30eea251c2fc85f7131a24c20d9c1f903fa07ec467868b0d1a06ca4c2c1f903f61b940588c150d120d7c5718c6918a5230e0fc81fb134205dc4f9473183f207ec37285ad07621cc41af8ae303fe07f42fc85f700ca275c4c28041008e230a4ebc1f903f625540bb89b293471b5c4d149cb80820c7c08281b70c8d268e0ff88bf03fa24542fc85f7141226360328041130b2c4c58787271611235637288d515250eee37281f903f60eea4b9c37f0e5524de2dd83bf077216d408d811905c6139452c49139d821e0c00148d583f207ec62e486f8dca07e40fd8a73139605e44b9475f8ce23bea396c07b088918e6304863910411c2e38086fd0ce22aaa384c6ed109d1b960fc81fb034e0c82367c0291d691afe305807b08e21112349c1ff03fa095402e469183fe07f4211805e845b2e842dd85bf11de109c11646898b5a0ec439946638ba21b5c2ff46518ba21b5c30046198c2210e22cfc26b04cd02c60fc81fb034e02c4190c3c3077e0ee41d88aac842b2e9c5d781ff03f61124620844f018e1d4c6218ba0836b1ccc05cc0b90dca1b8c4fc40b993ca2772058c1b503f602c405c818103fe07e40bd889b19d2251c25e82ad0e8621c40fe88cf064216ec1df83b90b7e16d410a87231296154c1ad859f06be1bf41bf8c6d18ea185c328893d127e186428585050a1e14444a08943127625241ed86dd0be21ad477a84788c3307e40fe81fb119e16ec0f7877f0caa21a418b83230e5624dc4a486a31429167e2da83b90e46319a2cec1fb03f207f446785050a22250c33c8948842b06d40fd80b1017206040ff81f902f6226c6748947097a0ab43a181fd119e0c840f78675042a252c2a9835b0e2221943b1850b0a0a14444a0894312921a3c33c893506be0c6c2cf42158b6a0ee438e81b503f602c405c818103f205ec6748947042a18445bb421583f607e42da83b90e3a19bc0ff889b097a21c40fe88cf0b5a07bc1d887350dde1a8c2e682ef0d1225044a4854f0e5906d605880b9030207ec0fc817b10e207f446785ad077216d41d885750aee14bc4a1835f0e6a1ccc35f8c3d0c1e173438087230d221a4c0d9c941023a24d205cc1ff03f216fc1e181b3114e02e425e866b13bd02e62df83c30cd602c446980b918c214440f781f903f606cc49c8555042a06d41af85770ec620d40ff88a713be19345b241b58162234c05c8c6103f207ec0d989390aaa16b40f783b1036a1cd4351872c87df076475941b5816207e40d988d30aea14bc4ed81f903f624e443c85ad077216d41d887350e661afc61e860f0e02173439186930b7902e610a81f9036602c40fd859d017206d42ba857713b619e41af421583f206cc43c832103f60ee42da873d0e7e2b9c1af8ebd13c502e60fc81b303f602c446983210a16141428789d913b6274c33c835f07de17dc63281f913be19e42ce81ff114e16b41dc85bf0b6a0f0c0fe85fd1362010418f81050ef601443318835047a0854100865113ae0fe462284a30c26283c5bb8445051e2c4c05c805c87df07e40ff88a703f624e42df85b50112025c1f789d48b3b07e40ff88a70ab312f425d89df0bee274a0dac0b103f207ec0d989390aaa07fc45388d303de1d8c2d1886503b206d44ef85f90bee26c44e982a91d7506d605881f903f606cc49c855503fe229c4698321077216d432e82ad036a19d439180e90386185c30c89d506c615644ec859d0b7b04644e0459d83f207fc45383bf07721674044810500820ba410789b08b3b0ee42df85b507860a3c24185d5041e0f6c301455983f207ec08d8938836b07e40fd8939077216d446a89e30e461a2c08d89d8836702c446981fb077216d40bc81b30e4606d463083b38d161a344c1811d12cd06d60fd80b102f233a42bc81f9036a0d7c39e85b5077206cc39186750e3a2ddc30788d3064614442e186cf03fe07ec44e8989097a07bc2df85b50bfe1b5442587630aa2153c4bf8eab130506ce0ff81fb016205e444e8ce9131212f415681f9036a0d7c39e81b30af2234c19081ef01d21bf42a98c6d0c32185c4ac897f0766318419185110caa1d8c385884b0da90ece0ff81fb113a31bc58980430082) (ReplayFast.packedGroup 6 0x26442fe88d50e820c8c3258a8d10d23c240eb860903aa0c5c1af41d583f60f0c1d8872b0d5207520e7c1fb009e07e44a286e5036e261c1be81fd11b207bc1dc85b5039d05f60db81fb009e261c37281f9128a0df40fe88d903de0ee42da817d039f1b7c19d871b0cea1a241af873d130a2354288832315362a320bec1b703f6013c4c386e503f225140be81fd11b207fc45080b1039e00d4020803712aa1d543d881df06ae0d544ad820912da18b43ae820f00b22d2a0efc1fd03f6013c46c81b703fe22840e7804112aa010c4c885fd11aa0c8c3a0898703f225141be8877016207bc1d48a8d0f523c240eb860903be0c5e376879883bf02c40fd804f130e07e44a2837d03fa236437283bf03de0ec41af8c190afe077c4358129062d075e0fe81fb009e23644aa89910bfa23541918511077216d438d86750da9073e0db817503f6013c4c381f9128a0df40ff88a1016216ec1df81ef020601440e7831b11aa1b7410381d7182a25b4573835507510c6e0fd81ff009e22840ba81f9128a07f446c83bf07621e54094812d062f0c344bc41cf83f607fc02788a102ea040c3bb886900a2261c0fc894506fa07f446c86e50d460c5c46a8795025a04bc0e78979133a1cac362835e862f06dc0fd804f130e07e44a2837d10ee02c40f78207062e0ea41ab835512b625b4316863b036a1acc2e6431783f6013c4c388770dca02c40fc87430e7a2b9c461835f0c121bb431885cc840f07f40fd804f11b20c5c18d897912da1aec0da41b782ea07ec02789870dca07e44a2817d06fa07fc45083bb036e16542ad8557095a266c0808c6706be1bf4103835d02061ddc1a0886914950d760fe81fb11b207fc4508043006e26444cf835987b630b21a0c10103f6013c4c383bb06b61cfc0fc894506fa07f446c80b10c2a16ec1df81ef0ef201447aa83a90e1e0c8c33a86dd11a9081e0fc81fb0dca06dc02783bb0aae266c2ad84ad128a07fc45080b10b7616b42df85b5019203544cc84a908d2138a0eacf2312f106de1dd81b702031b7c2d683b103f207ec37283bb009e04044c341b783f6013c4c3835b0e7e05d40fc894506fa07f446c86e5016218542dd83bf03de1c4c42d886510ce21a4323831706460c6c4bc88d512da1aec1af857f0e561d8c351850b18e21b720bac1fb009e261c0fc894506fa07f446c81ff11421b94058861503de16842cd84b7097a12b446186370c660eec4ae81750e26219c323831f064625540bbc5f911a905d637285ad03f207ec1d886df02031b8c07fc73306bd013e37280b10c2a07fc0fc804f15c605dc45681b703aa05d41cf834106f60de446a851102020eec62b81c310c2218c43387910ec2081c1f78165036212c418c80fe840f1b94027817703f207fc4568ae3036e07540ba80b10c2a0d040808c570776070c432886d13ce218c7b88041136617ec3ba88c282031b940278ae302ee06dc0ea817506f2235428881f903f60dfc1af81ff115a0d6405886150b5a07bc2df8207118612f41ae83630c7e27a404b855d06c220d4028880d0ec6040422e848d019210a425489ec86c307fc0fc88ad097a19921aec4bd012a09cc3e1882d0cc9081e0fc887b0b5a0ec431887330b561cd20eac1ff03f21b940278177115a02c40fd87430e7e230c4fb86330c6a27a4063809715c106de0ff81f90dca013c0bb88ad016216b40fd83b1054a0ab41b188c30c5218d40db87330e6a06e63388700836f07fc0fc86e5009e05dc45682ad118602c40fd82a506c618dc4f480970c6a0eec37e80b90a062d0a0bac1f90dca013c0bb835915c607bc0fd83b90b6a05d42cb85990a0a142c288850f13e227bc46a89e70cf21ae41af86470d2a1b7c629868b0e3505d60fc86e5009e05dc57180b10c2a07ec0ba831706460c6c4e788d513921aec1af81b50776315c37e8c530386219442d8869036e15ec4f886bd0e621ca446141b783fe07e4372804f02ee22b40f78763097a1cac46186a30e6106d605885bb077216d40eb868d18321c6a0bac1ff03f21b940278177115a0d6457180b10c2a07bc0fd874d1e320ea43df8f7110da05d463b81b5036e195462b855d095a18cc18888c2836f1b94027817703f226cc4f380b10c2a06dc33085fb118506de2ca80c903f21b94027817710f607fc45680b10c2a16b40fd85bf0762124c4f684a9095610a430583f913e215ec1af87330e6a19c4380863913d2025c22e41b583de013c1ac8f1902ea191c433874d0ec207fc0fc86e502ee22b405886150b5a07ec1d881b90202165404a809706c612b431f83bb0e261b7c0da417583fe07e4372804f02ee22b41ac80b10c2a07ec25b84bd095a230c31b8363012a23a2027c6e5016207fc0fc81ef03f607f44ee8915117e05d410381d506ba23543a08511036e3054344835f070e013c1b08a9083731d3432a8761037204021b0c7410c2a1f6436a8a95109a18d432382a514350d760ea820702ea07fc45f81fd122a1b94058861503de0e0c1ae8ae506222a442fc85f7141201940208b0a86bb1b941c181d5040e05d40ff88bf03fa24540fc89dd016218540f781fb182a1a241af873d06ba2a44156804f0c8e16642858867151e1c543458a9486bb07e40fd86e50162305434489a306bd07560fe891506460c6c46a8a5b03aa1a3c08d8a8e83ab07f448a832311aa))) (q (q (ReplayFast.packedGroup 6 0x2c40288c150d120d7c1c385790cea02e419185110e8207bc0818177109621343b18647096e12f44bf89890c6e18cc4ae41778a22041635286d0820707ec0ff889d0dca013c46980ff008625f40208951055a17ec4c440ff83f207ec37280b100a23054344835f009e24e42bc81ff113a19d405c88d3064614443a0861503de03fc0818989020a0e9415289590c6e18d44bf821701d104160fd81ef11a607fc44e81f9127215e40818989070e06cc25b817d0e1a25fa081c2ad097a06ca07fc1fb0dca02c40288c15009e154c2a885290a5603a44bf8c4d0c7e283a028c1fb009e1b940bb817902fe234c08285510a9e260c08180b10dca013c082855301d205dc0bc81fb03fe227407f8989097a0ab443980b911a60c8c288861503f2014406481cb01aa05944c0879303ae3dc41af864d0cc1040e0fd897f03fe2274021803712fa267c1ed8c1c80a307fc0fd889d097a0ab4081805115b104160ff81fb009e1b940bb8179113a03fc4c485790172234c2888741016218540f783b281ff07ec02786e502ee05e42bc80b911a614443a080b10b5a07e40f783b1036e06d44a881cf0b461d8c0ec8865039a2564082897f0c66074407f80e8839b06dc0fd8615077e0ee431a80e90fae3d6c4b3410583fe07ec44e82a50132041402181cc83a306dc30a81fb0c6e18cc4ae871301d1073e02786e502ee05e40fd81b512a207fc44e84bb039b17ec4be41b581621b940278179036e07fc0fd889d0af202e446983230a221d042d681f903de0ec40da84b712fe18cc07481cd01ff1b7c37080fe839b05e40fd81ff113a07bc4698579036e06d425b897f0c6603a431b895d00820aa430a817d0e260734430879102c906de0fd85530aa203a4319897e836b010415481b3836a168c0ec810282fb07fc0fd889d0c2a07bc2cd84b712fe18dc319895d01d2191c433871282ef1b9402781f903f624e449b88d2819f07e40ff88a703de17ec0674175808612ec080c3ef0b45033e1d989de8173013c37280b10c2a07fc0fc81fd019e05e40bd88a711c2278405c85fd0bf2274c4ef8c650eea21b441a40b9809e1b94067817903f205ec4f081fd11c226c405c811b13b21a3c2de40b98dca013c067817b03fa07e40bc88e103fe229c02082a913c221e405886150b760efc0fd86dd0ab204040828089012a025c1b189d50c7e18bc21580e90d661adc35a867101722cac0ac8b94820307e40ff88a70b7615640fe88e100820aa42da877b00a21ef441a811b0cca27644ef85f713a6143c45e40cf809e1b94058861503fe07ec0bb81b302ea033c08088d3113a06dc0be84bd097626242fb897c82fb07fc0fd889d12a20104154817d020506de0ff81fb113a254402082a9063e07e449c83bf0c2a07bc1dc80c9039603540e88981036e26243a18775062220dc284823d04020b541748966836f16b40ff85bf03fa17dc03284ab15de060e27c83fe82fb07fc0fd889d12a2010415481f9127215e42dd81ef0b6a07f43bd805103b21ef441a8665131217dc032897d15be143c20585a307a2153c275898282030efc02781b302ea1a8c37281ff03f207ec1dc81fd0302226c467817d12620c7c15480410202251c2fb806512762c2458581830f7208f410082d705d224d20c1c1fb03fe07e444d84bb03fa233c28785ad0b7e01443e88103081203241f98491095624fa080c1f903fa07ec372804f0302233c0ff889b00820aa418f8183016218540f78743097a1dd44158835106e21a402885090206041411e823b005614043a887850eda04042ce835f0dce25ca080c7630aa2153c76082030145033e372804f02ee02c430a81010bfa06dc0ff81f903de07ec469889d127226244be817f0af21d0c15684bd0eea143c021883500a21f443b18103081615442a780cf108d06de02786e5016218540ff81f903de07ec0fe81830302226c467894712761d0c15684bd0eea143c02188351ee201443e881030812102c01687590fe605f43cb8551144105f602786e503f207ec2bb857506be19e44a1417783f207ec6308181129105d602785bb077e06cc36e410183f604042fc898a8203013c37281f903f606042fc8948809f1b940ff81fb009e261c450817505520ab44aa88c302ee013c0ba86e503f6261c0ff88a1055a230c0be82a912aa0a8c4b183a703f225140fe88d9076214440808165025204b43e989788203013c0ba87db077607ec0ff88a1054a256c05886e5130e0ab44618637132a156c1d286150f1e3d540808712836b072c0e9877d02c905f60fd81ff11420aa44aa81fd11b2010c2fd899082eb07e40fd804f128a07f446c81ff1142261c43b86e501620efc1dc81b702fa03240e580d51332075c0e783a306ae0d544ad896d0c5a06d446a851102ea0594020804312aa264410782e90d061e620bac0b103f6013c0db8987039e1b941ab895b0c6a230c0ba86150f263dc433241cf83f207ec37280b1009e21dc0db817d019225140ff88a101aa26640eb835f0e7a073c0e981cb130e0df40fe88d90b760efc0f781d503be2354103864b151a21a43c8872b02ca1a8c28586dd0d16266a0efc51106461f7a0ebc5ad0b7e0ec439984a90c721824622844483ab073c0fd804f03f225140ff88a102fa034c4b186e503a603240db898706fa07f446c8877016207bc020804312aa) (ReplayFast.packedGroup 6 0x271c09689028aeb04dc09988de8ab705ac4804555872e07b22a5c3f90a9615522acc2b30221155e16b82cf1a6915561fc894d0c0d154e5b785e316cd0da61b480c686f701e41bd4551841618843d7454f87321cca2a5c2b50c0d14ae2b286b08a1f06bc062450d852a0b92285c58301861314255450994063ada0e6c5c3039a09941188235049a2dfc15b44e996de17a45ab43f78fda0fdc3f444bd87b612f42748d248a0b09ac19c8a0e89d335441e8838305ae13a46a585cf05ae353451c844f0fe61fbc52e87650eb61e9c11b8f370cfe08c413580d7052a257a274cd4f0bc6354c22d857d0b9e12346888c8502d2057c48044e78eb61f0424843eb9472113c3f983eb0ec91306168849087d71f041f544bd9a8a12de2f28d4e89631e8433f44ad8f62124e3e7849184160fae11b8abf058d0d7603d85c3088e305c1f5835c891b0e7420e8bdf049e12541188233159e075c303445b83060c1c495440b849e018a1f7c02f07510fae2c784aa87c7106427983fe87b734a41ddc5e71a9d0ece2b0856908890ea60398758874f136c5b543a58b8e281a1d1c26b16610e862428bde873f100c0c1439d883a0ffa1c3c2d107c50e0e27485af09cd0dfe20a82e686fb0ce4148826886bb1afc03d85c50b860d74222437b850605da1bcc503050e0bba1b1c46f05cd0d862a2803686bf136c6a8435d88de288a1adc44306b32d4c2234357824e3cdc0d7826b01890866201899e816b09fc10c40ab815602d21aac3910e910d062ae8818867701dc22d431f80f614320eec24303b9096e130825a863b021c58e40c380f2030a18dc38b16050c5e2068a5e8333066411a4105897e0412188c46917f50bbe0058c0c85d30a6411842ad949208d2154c29510390a96009831c809f144402742a38c163092139c081116108fe03d8c0a847b1844541423b80fe265a10bc07f12dd08462ea89b88387157c0e1420f8c262cd2103c3930b1907be040890c83bf176c5f541d987962e1a0ebc51712110756268885683a3020c10841cf866a20520e6c6131631016e291805a8373178456941b7879e3baa0dac233046a090411f8bb48367087400282668303004402f811502fb0cc40b641798bbe0b7410d41778c2229920bac2cf041504162d885b709820fb41f585dd09c9040e03b846b014a065422241018a9616942a440ff860e08d2074c5650e35033e1b686f30e3502e61de83b705bd02c62c2873280a31c8c77d871a809f0c8c36940378b5a07e40fd83b101621b94067835f006e1ccc39a8609037100de0fc81fb0dca033c1af804f006e06040bd80b10172014429781ff113621c434486090dda18e42e6893d0c760d8c0638099141e2cba05cc6df0d1101460fc81fb0dca033c1af80b9009e00dc0bd81fd0302233c28881ff11361d0405886150b5a07bc1d880e9073a040c028894b0e2621943b184b7097a12c449e8947127e189c385873280a302c405c87410dca013c01b817b030207e40fe81fb119e1444074839d019e0d7c08181010f8a0e840ff889b0c2a07bc02887971ee203fc49e810506c618d43ba8946820b026413940ff8c2a07e40fd863301fe251a081c1f903f621c41dc85b50aa615442a7894b127a2504315863905de1c6a07fc1fb03fe07e43ba889a81d307e40fd86e5019e0d7c05c804f006e05ec0fe8181119e14444388741016216b41d880e901fe0d8c1ab81010aa615444a5893d0c721cca080c8670c2a07e40f781fb0b461c4c028894a81ff07ec0ff81f9113607bc07f85a3096e12f449e8637128d03fe0fc81fb020103a605c86e5009e00dc0bd81f903fa07ec0c088cf064607fc44d8741016207bc07f836301d204062a98551129618fc49e40e98dca07ec0fc804f006e06040f780b90e8205ec0ff889b03fa233c19180ff06c6033c1af8871016216b41d880e9129618b431d88210e6503fe1ab82a50c8d03a605c86e5009e00dc0bd81f903fa07ec0c088cf064614440ff889b0e8202c430a81ef06b61c4c3238865055a0a943b1894706c612dc31b893c819f02e4372804f006e05ec0fc81fd03f6060446783230a2207fc44d8741016218540f786e70aee0dfc067894b0aa60d6c389886510ce1d8c32384b7097a0a9449e89470c6e0d8a067c03706fe013c05c86e502f607e40fe81fb0302233c19181ff11361d04058861503de033c2a8893d0c6618fc4a3836306ae0c42067c0b10dca013c01b817b030201441bf85770dce02e40fc81fd03f6233c288874103de1dfc4348c6a80a307ec0ff81f9113612dc25e893d0c66251a01bc0b90e82013c37280b10c2a07fc0fc81ef03f6234c28880510cea305401b81790aaa229c344835f0aee033c02184bb02ea03fc3b183a5054a219438a83630c6a03a2067c04f03f207ec37280b100a2305401b81790d120d7c2bb81ff114e155433a80b911a614443a081ef019e12dc3b1884b0209033e02786e5006e05e40fc81fb016201442eb8c1510f21a241af85770aaa02e446985110e8218544ea80cf01fe189c08c89c10236173434389d881ff07e40ff88a703de277c63284bd0201033e0fc89d303fe229c28887410082033c4d840378162014460a86e5009e234c0ff81f903f6227449c817f01fe010c01b897d020615442a7852b12fe267c1ac89828207013c37281f903f624e40ff889d11a6)) (q (ReplayFast.packedGroup 6 0x205621286750d4a00b401988150979219e2e88dbe884b045421281cd0d49109608a8867005a00cc018842487eb1d643f98807089e10bc1fa83d4839b00c40e6487b9baa1cc469240918baa0244354487990f237ec2f08e6090f3177c2ee8de290ef17442ea8dfa90e704546d0487191ee028a432cd8d022a3712416cd89022a37023cfc865022a20823b1c5cf0ba23922352c7550eed10962e8879e82170b3c2124091812221a40858763012221bc03586a5105a1d543d88e2d0fa2176471f486f9aee04546d44869805a00cc40cce070e6234c2352c80d012321a4168810b0eee1e1c048806b0eba3b043aa84db00661a9439885d31c15024675c878702161d8c0488755005a00cc0e681151031073601681cc8123024442541cd9a221cc40e6486990d200b4436c03310d7174440e486982161d8c4328115104201ac433c2cf0eaa1092432c5d11b19042e08588638bca33fa430ce1b0e62353242dc59103d1215e035884d84e23a923b1c763109717942e98e5e906f174c67748358ba2174c73048278ba23a2a410c5d11b891d8e01887631042209c416c8350f6220b241ac7871d721d54048c2d701211f5e26d87d6905b1f44415c5cf1c7d209e41087630eee0b443c38eb90c66024626d812701220f62410c821021633aa410c76302161f643b1810b0eee336c3ae810b199e1cc42f68ce28fb30b4410086e10b9e20f467e87d91652341240ecd510e62387a40ccd1b102b1cc46d047638ec620362e88e428ec717443b147e98e6236923b1c5cf0fd23a2c22c87628fd3042c3efc5d11a011f6e2f28e2e8fb317142e181d1069e0aac29f8c2f06ee1c023ebc06b05ae244a3e9c06b0eb11f461388f368f8b1e0c3e347c3836225aa3dfc1c106d61ee61ba82668f53364c3988d148f4b1164035899e8f430b44256479f9a261cc46ba43d387a61dda3cac0690ea91e4e034899e8217174c08540df8ee6037a3bfc18b0f3e1f3a0cac4db03291df63aa874c8ef70a4424283188ca717946e4410b8d66175408540b58ea60acc13f800700160a8432380b50ca618bc171410b82161aa22c6c44914810656169858c8217042c2e8820107e61c543be819508921dfc75c877a8eff136c1ec477d8e2a1de43ae877b8eee1dd23bcc5e51b851dde16884248e73211c28087b108921e141ab410b8ba2045410083f3021603240ca810308921d8c7218d770e72328a085c3f30b86042c22487630eeb179472047638ace1fcc1ec84db0e290d7629f835c8e1f14fc22341cd80660732085c00b0e5a110c059870f0a76042c255462b8e0a18aa3b0c2cf1d4910963d887cf08490df61be82ca8acf0b3c37040c5800e002c237872d0ace0312398c00b0e611d7601686588e9b0b3c2564749820e01723a1c24f0a451cf618082348e6308ec395c5c30e270a6c51f84d88dc31d6c3e084248d0f0a6c07f41958ba206520e6c0311add06560ca81030d0e174c0e687128d0f17942f68df90e561cc42f485e50bda002c2e184430182039c3708e410d0e387407f8e928d0f3a446b982cf09b61a1c11846e18bca1cf474882d10dc11cf6725873985ae1b860af86e08e63073464f472b8bca101c65e472989b61ac2389c5ed0bca3832386c05f00ba100c11b8f78832b174408185c3016611ac37640b3800e002c39684430182131408885b9076e06540594523860e08ca212c00b0b862ffa060c00700161c3c06080bf06ea148a0a0c24f157d040e003800b0b86050408a870d020e040c38784490dce05740fe819b088e127c1b1842500c208dc12787131bd639c43628e508e271aa438987158bca3a42389c6c5147638b47058d7d0f5e1f341c3419b801610d40cd80f08e1f001c005872d032a02fa0a0c70d0282045a386c5d30ddb12f469d46b18e0e29a20a0c00b0b86041c35886e703fa05040b380f1093e0d8a373c00715f51ac6083800700161cb435880748dc73a043718cb48dcb101c50046d5820e001c36a46e39b0e0b5c0af86e10ba6395a370c407179d1b56152817d82fa0182368c5d11ce11b1616b84db024a1aee5e583d88d73173c73646b38bca397a358c567017d0d5e003800b05ae0d5a356cf43009d073611d800b03991aa62f28df8839b0a6c0e646a58ba634ea34aca850fd9148e79680bb0a4502ce79680b30a47159c396416d82d205b429180608d1b144c2714571817a03042b88f2c8d1309e41334687846e1d122a5cbdf049e08c411981d70a951a1603d836305ce125422146838bd6179c6ad4679804a1996227880a8cc3042c25446558a6a0b9a325c49b06c5191e05e8827018918ee003841d00c512f60ed84bc8a1711c42858aea8c7307ec0ff80bc8c6b1f3c75b459b86e20dbc2cd83b706e20dbc08880bc8c6700c43aa46298c520832318c24905c9142e2c1850b0b6212aa317c36f06ce283a316c707124918ae10686250f4a1eb2314c26b141d189e35680c4897b0d7c25e4621944e0b222fbc407133d16f640383f5085d16861d783bd0492287a286c0790b8615f42d0826704ca17041a3850c8b470e6436445a184d60a0c13c87fb05ca0bac2cec2990469166e06284cb017911961c482e486c711941b14599849e08ca2cbc41b07fd165637a836d0e35163650182c88aff0bfc55482328af70b941808579849608ca2bbca55137e04bc47e45758aea) (q (ReplayFast.packedGroup 6 0x1d5439c445782be24ac4b844258cea22c425e4417916222821b2c4510d750d5e2e7848c80eb01d441080751c0e0d5c0278e370a1a19d42e188190e6201a40388ceb1c76173c1b2848d02be02cc22486c486af01d4286867506ae008c2e7836486fb041c36a80bf082e23821b2c04f1c6e0d76703889d19450d5e26d82d70eaa000c75288470f621e0c224812706ae026c67540758a1a19d410083d106ba0d9422b8075005e1a9403985e706f901d603a850d06ca115c212436580ea0d942f385cf1d111f6645883da86cb0d74286807506ca01d4212c5cf10c10d9601486a500e201a446987f306ca36f473e8cf909b6140c14383d908920bba1b2c7770f0e0b4433a85cf1c36123426d87a319750d7603a804f0d71040e0038e1709b604941eb815d02be100c2058cb480eb143408183d10c2a0b440948425005e0bcc1c386a5100a1f1c13887ab041608e42f3835d06ca05cc03987d9116232e467d841d00e91f6610088be86fb1bb44588e7e86bb1434212810306fa0d72212c50d0eee040c1b2845708491e8e0af8124884b143433a820107a21e8c03986ed116210923d1c61510261e8c69488b1124a385a3d1c731113a321222bc02900de1a921b2c50d06bb1ddc3c388d3107a1fcc168804f07a6136c1ec8127024a19fc259845908ae0d943d1410386ba0b4433a8201009e234c41e892d044600bc17983870d4a20143e3826b04e21eac3ec820b0472179c42580731cd632cc0818cf4925b013c49687311a8924b60278e1086bb00a4064804f0d4a01bc034807106ba39a23ecc1d1165239d21aec04f1b6a234c41e8675009e1f64594835d1ce924ae3c28124924b113c4fe49158c5e244e5f782de8a1f1124287490984e23a8c371820c858b0b140ba450d8a1a2032410c5e71c811436286882105e600bc02787a90da2242440a890d80e61992484c04f0da200bc45888a100de072c3a785b305262072250c4a109320b9a481c4f509423b5a47bc48f1cdd2086286804f0f5218543688821102a113c039880b0046174470f889d197d208602786d111622084450c5d11aa1208602786d10b86002c2e88e1f18b2228228cc5190da9143628685e7103b174474847638a7e1afa286c7df0a1a17440278e71103a00a403887550f7a1d343b147bd889e1ef2286c50d0fbf174470f450d902a203441085d1009e39c462c874d059e22c46a88e9100521d5403485e30fbe143474b48e988a20f623bfc77f059523860de82e68303060403046958d2a0f6246ac53f088915ee14a857a8a970e742e8854a91a70b4437048cf80d63332461c5e71ba521c613888709107220c697457b853215ea438c06b08b206c443883d8917f19d425e48bd88b201a442348b18b8622b600580d680eb01d436a48a790ce14e4299868491432d543bd8198913b152c1ce489b8bce373a441c7311c0a21b62f38e3c90d7179c71c48698f3a062a3dec071156d1e8e0dd815f02c61e8c3de840890cf111c3258444816b002c13f8a470b8202d4132484b809e36dc2f38d9e816b064c05a40d783de035a422c49d03de2d52413c64b01651e460148c2686fb0bcc01785c3001601bc0e587550e9e1f3c1be85b28f1f1b2c39fc395156917be20c854d89e20ffa1fac27110110d6627885968387170c00583b317b6138a06bcbd9093a0d62027c5d5009d01d62d785b708f201d2027c04f038620aa027c04f0386377a048c4db108d013e2e981c3009e38b43c7873f089e024403981c309b621a44234091838621ba027c04f038638b2027c73f009e00c403983f4809f1e3c39f844f0c2a19d401881c30122001c00582d709b61b140ed8a39108e05743f9806d0f121d6c67581271e6e0d5c0d7826b04de02f426584790a9a15a42b781bb01f61e8c06b8f090bde17a40278a668f1f070c406473f8bca070c0488e3c8dcb366c08a8d648d5b358408a8d948abf04546be42c5908a0b120e1c1c31095121e2458318889b1754202c5cf1bed0fde2e7882c83eb36f408a8d8683e707cc0fa8120839b2ac42b841c38b9e07340e185d51bed070e1fb81cd0f52136c16787770ace1e1c75c8eb1107a049c09286e507ae0f6433f867d03e6157c1b2840508a21cfc19186ad02ca1e3c3c88f551dc611340e181bb090e0f1a356c63300e606ec2f486ac87a7136c1e943f7839a02441fb882709b60b4c2b387770fe61e1c37283d7024a100c0ae85cf0122001c65b840b0bda3862413c5cf0baa37c23d4c5cf104d16f62e78e7c87ef173c2e88e86839b07343d4844f10ce01cc2de886d09b60fdc51c4867805a309c24588071e791fbe22c86bb8d763b023d4c5d50fde07343d480910bda385a3d4c67501221cc425e875d0bca1ddc6f946e38ede1ec2212c7311c2d07362ea80910dc610940e68d9919aa113c03687a90b7b267c3ac85bc8f5300b401987a8839b024408a8def089e21dc67081cd09b601b442347ef812220523f4c5e51b391b8e212808901221b8c26d82d31bde28e43f987ef0f121e9c09281270cfe19f42f4855f06ca1ab40dd46e390ee109621286e30fd21b8c04887771d722a046de47e98122219c03885ed0ba21fa468e46e3884a21ac3bb82d1022a1e1c75c8a810cea024400386e309b60f5c09285ed080605742058e1690d717b4048881500e221aa40ac5d11d01109640a84251041) (ReplayFast.packedGroup 6 0x4542de8d6e8da7001c01e80750cf3178c1abce2118be1572071c0ab0dca37bc03a86d0815702ac071867901c602ac1ab802f0c2a00f4003800b0c26211462a8e41057632f46a78b9705e633fc22c8069133e29e441f435786ae19e60948615007a001c2de8e1c86af39040948117005e0bcc33c803d000e002c73f8c5506ae01c40368e911a9e1b4c67f4679807a001c3aa87cf058e0b3410f82551cfe19e465e40e38156179c071462d8bc63882071c615000e0aec01e81290b7a32740118be71c0e18b41f9800f0016184c4228b971a52338c03480e31c3e178c0c88e208ddb1164404462d807a001c2f3862d01811aee5d5855d1b4118b630a80070576113c094803d00160f4408b85bd17ce3274011815f101601c40368d2919c62b6c13f8ac104a208840e881691c461aec16e83730706387c26d862c8dc3105433546d395b609fc560825104420b7435dc2e518220d8e1a58262838b2c042ae8c9c818330f42ae8e16815737e41f9803d000e377c0558def0d76326c2f38dd5038a2f243098845055a2d546928295092a126c03485e3022233846fe80c10bde0d8a368c5e31bf90716007802301c637ec2f181c51bf91aee09486650d73179c6ea40ab9856366c5e48129007a001c005844f0bce37543328c9b0046057c405807100da3494670845b05360b6426c8611049a09246ff81690d560b9451e834b03ca0c1413180ab1bfa1c9c48e46ab868e0a0c131467d8c22063a1fbc39d083a0fda332c41d187d18760e786048b7b09142ae8233043e087455c83b10b7e0efc1718a9d0ca20c322bcc1070ea5159e227807313f5062e0c581350595157653a8245043e2f1c10e45198c221f8a288c6cb0d8e1cfc76b450f8df20e3c39a44b38ade120a246cb9704fe18e222ecd1b022a344222dc00b04761c4a22ac48f1e79113608a8dc687ef1464152435d86ba0fda212c60f114d105e0108c2687ef11543a543d39aca00bc6ea40ff9c2e3a0c02dc05b01fe0d743a5859115990586227807311b501d6227817300e6236c27c8116807b013c03a803d02c20bf66c081151b69058601e804f1c6e00f402786b902c200f402786d105fa0cf62f38e6e82c3013c01e8deb0bbe39c426d82d30fde0cf4679405784d6074201ec05700ea21bc01e806f02c2080420b8057007a01cc037888286bb1d2c02d80ed01fd00f661481610402015c1e8880d105619d426d82d70c2a0f8c0ed83830fde33ac1e983f71c0e0d744c7889d007e05c43d88901007a28ea1fbc02b004a1bb43328ca287a7136c246416180ae17546ef405780ae01d41fb84250cea0f442268383022a058416784db0402076c02b83d30ace100c41e83ff030619f40a88dc70d56294a226c42509b6058402b80750eee159c75c883d14720f6459481f50892083c6ae853f1b21109602b80750f3d0c8e224820e83a7171427c86ca82cb0e6455a416180ae01d42ea86e4829f362c08a8dc280af173c02b410b800e002c281828703a5015e0a7807300ea013c0b082cf0216136c1e986e10eee1fcc41e8787007e0f6433e812508961444191840900ae0592085c7a902c2053c0398925021505860a7887709b60b4c1b281611bee33f419ec5c3000e002c13f8a4703a70ce416487cf0f0e3ae4093850f07b1058616984db00e6113c0b08a390d2a1fcc0bd8ad483870bfc2bc414f867a16f40b983d108b619d426d82d3089a0804469877707a6076c3f9883d0f0e100c1ec867d03e63b04092812707fe070c08b84b30aba11743a08511084a053c3dd89c503a61e0222dc33d0f51115630e80fe80b70c1c27c805b03050cf622a833d08b6175426d82d30fde19d430a817305fa045c1f18dd5113a22c42e18bc919c2209c5aa445b82e6045c22a87df08b6178c40e445b8ba2116c74b461d860e13e40c1849b159a016e119805b02b10cf62ea881508aa37bc17ec2d309b601d446987770fe620f43c383d90cfa19fc09285110646187479b880f0f5e1aac3e686d31d6e210419e82fc88ab175422a46a58f8208a4417450d8056309a22ac4550056143420bc425082d143622a8025005605cc08b881509b60b4c3f7850c8ccb041c1ce81450dcd14366a58cb519f20e7420e8145054911560b9811708aa143426d82d30fde0f8c332806f084919962e1800b0eaa1a943e78ce117920b2445383431bfd143622a82230a1a01bc3ec450d8eaa042c43b445582e6045c40a8def07a6100c2f581831d0502d6179883280eb01d42ea80b5080b179c6fc435789b620bc3d98a3882c70bcc514416189b60b4c51a8a3881c70b4c26d88470a021d6422a87850f9a1e9c3f98125058e19f41eb816102c6057c17b86d314ae1022065c0230cc902d603a80e3016a01c439c40b581c6143403a85c30196375470b85df116234a4034806f19c602d46d040cb81c6143403a812910ee1ce42ea86750e620f442e1800b1bbe2f246f781db06ae2d540cc80350936125414c829502220e0c26d82d303da22e406589c481c7038c28680750e72175401480750cca10121abcdef06ae326a071c07501c617546ea40e38d76143403a80e30e73175443d40e38baa00a400187830ea23ba43aa87cf00ea170c0058ddf179237bc5aa8199090a0a4407184db05a60b1c09681248d7701d443b450d809e01d42ea8dea897b0b5c26d8364891b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa741fb84d70306100c22e8e1b1c460d0c3068a19032a387a22ec3f708b9135e1fb8d6e889b125424d835d05cd0fde20d8c2907ed11061d885b507720d861a883608837045402d43f7807a001c3728b850ab90d762368535041d0a7603a803d001e19c42e68609053a05cc70d8075007a016c0038d671712157214ec075007a0a7408a805b1b450a760038d670b7a35c20b6c51d09c501d603a816d1042381a0b6c16d02e6045c02d8075039f09bc72040ff8bce35ba062c58b0e6501d60b68173022e01d4167803d018a03fc0db829d0fe620f40e781f3061f17ac177c5e71d2507ce3168e1c839f01d401e800f03062f5c336840308820f5c2f381c589b6387a07fc0c501fe01d4167816d038a1d6c3e081bb02ea0b2416386110686089471141c5837e3a0c2f58e16837f1fcc40385668377002c3ad87c117fd03fe0b68173022e1a8c27c816101fe065e2f38e7e818b05b40b9811700ea0b3c02d8197108a184c03a8615007a001c0dd85e318be354c5aa806f07c6071424a849b05ce33040108ea504d609c40628d028377211430980750c2a00f40038d4f18aa01bc5aa849509360f8c0e282e7197a0084752826b04e2031467f419780ea1fbc16784e7100e065c0e7844f08aa20320cbc16d0c2a00f40038d4f1cfe243401081c5197905b60b68e4103ea05b4720826f02da06ec03a82010c2a00f4007800b07a22f5c30981b70cda391c48a8e4307061c1c16b84db14d214ac3d9416d837601d4100800f000e002c1678613108a06fc14e87f306ba0bbc09481f3022e0c3c40782c704d609c43e38a0f04ca1eac0d0819706960d1c0ba820f054208dc22483bd05660f5416f816d116a3c3c20188fd00ca010463f435d80ea06ec167829d107a06fc01e81b7001e16ac33682ef06ba179c7118b291c3d0a763ad87c105390e1e28282c886bb01d470e84411d2220f43e0838685df06fc3ef414f8bce053a0dfc1bb007a06dc4228075059e080430a8007122a06fc1bf8129022e0bbc2f18c5f038a16841568b551982253414c8b7b0936057c0f683350ce61e9c0b5890b0c9a241a19ac613069e14fc2b9870a85df04a408b8201122a211430982cf0c2a003c003800b18aa3a4c1568b5505ee0a5414c8495101e0b1c13582710f8e283c0e88cff0f5606840cb82ef068e19cc0ba88670c8e3c3c42c82e5046e2f6c20d8a1d066a1a6a0dfc075059e139c41e81bb007a06dc422835d0eee19b41fb8b2918b206fa1fbc075059e139c41e803d001e16ac0dd81b70cda18541ae83f707a20e0c3bb87f3000e002c6318e99038a15f418a82ad09b619fc6618169092a2b3c1ec861702be248a220ce9116523a521fbcd91165221921bfc14f0bc611346c7431587fa3b5c201851509ea0f5422484410a6a0dfa14ec2c90a0a08320f9c2f305ee38820ddc1bb1c8207cc0fac5e71c0d07ce0dd81f51c761ef469882d9046e116c30885c91c8207cc137c5e31c8907ce2278075007a0f440f982cd05ae390c2f7826d8dae1a7434c856b09c507ce03a8615007a003c10587650f62136c75c8e4307aa1e3c4d341bb837639fc3dd81cf80ea0b3c1008615007a003c003800b09ce1fbc3f9883d0bc63a0c0e2857d0b563a145948e810cda1e3c1fe840307ae0f5426984590d3a33e42cd82de837707d430a803d089e1ef440683f703761fcc51c83d50bce178c26d84031c421e9470f41bb83ea1ef44068129022e01d4167800b0f121d6c3e081f302ea083416382c9046e0c54135826f04e209b417582f305ee0bc419c81d119c62fa46948e211e32099c13189031dc6172414e87330d92073c3a48c9d02be049409084d703751d26003874887ef1ef4406844f00ea0b3c0948e1d1a9e00bc179880b058e01b43e38cff0f560fdc0ba8239197920362278075059e139c1f587f307aa100c1fe83ff0b121fbc6a784a906be178c26186631aa51fbe16787e385b2136411b82eb0aa11e3e3c7819083eb07d43efc14f0bce11764398d6e83eb07d4227807510de0b3c30a803d09ce0fac40387f309b60f54432840307fa0ffc2428f3d08ba116c26c814f0c2205442f1878f1b1d1f662f18d368f77179c70b478180de00a40e587810a011ece42c84448f4f106436d85fe8f4b1e341fe479f80de00a40e588690a011e3e2e4878d0dae0fe4363c78f0d8d18ae166862a8f1b1b5c3318605057e25321aec11506b91e063c6813e8647149c19141bf855a2d5414a8299092a126c0f6857d0bde0b941738347037e14d40d345b98ada16e23bbc35d022d1d0601e80070b791cfe336869c8e730d0c16547318bc637d234ec6d70d391b4e00785aa86fb240c003800b06b20df235dc27f0441187633686d70d8d0e7e308826886af19b40db42bb890a12020e2c41d049e08c4301806109a22b3a071c41d0c3a18ea059c531086101d601e8007016601d405540c182a208ca055cdf918aa157470e4075816602ac03a8df9029e05cc08b8615000e0aec65e802518aa00f40058613172e17ac67f8e93073e1e9203ac0b30156053c05985eb1cfe01d474940b38bce03040558615007a001c07186bb0c2a00f40038173022e0aec0e285e306ae1d2c0c1835d093a100c1ed806f00421e944cf8ce30892184c05940e38dca35946ea817306ba1b42060c5e70156185401e800701c6030436986bb8d76) (ReplayFast.packedGroup 6 0xe5c15046858d0a14ec433478d84721e1e16785508f0b149c0d6468590ce14d4342477780fe00442e5869c8ecb0f3474f469d89b20b6402c869d071220c217dc3cf05f51c4e33786090bae10ea11dc23b00fe1c4a39ec291073d1be638b86f88d3b0a6c11d873d0d391d2620e86048e8b133454e463185b208ec14f824d0c611a7e11d869e8b3f0ce42cf8ea48e831d042e887448abb17542ae4745913a173c3a0cbdf073a107412785890c0a145c27f472b879e183c0c742b78c220ada387c079172d1bae75388c68dd31b5c2e8824f0462194430284cd159d0ea612282d88317062c1d440b5805e02d2372c255002a087a361cbdf083a1e32357c2cf058d1a7e03f872a8d3b0b6414d829f14611a6e30783cf1dfd035e04080d68d3319b4476467f8e2e3c020efc0070016077a246c611091905b6307816c8cf30a0438b864282db19bc0b645b38f9e301a15bc23b0536016416c8265069a093415b44b9957a26d412184b904ee16ca332c60f11a91956307870e8c9b39ec2f18e76853f0c1414f82348c4f17a42f28e4c8b670ba4172459b8c0a0afc33545978cda1b5c34b450b8a161afa287c88907ca385222dc50f05950f962f385eb1cf10d0673585e71c1d0a363068285068e099a0efc6bf08e20a3431381de832b162c38f41038cda0652071c45b0157040c03a80e3015607cc094811700161d343f783e50c1a165c13381a10b360d04014875500e201a42f18cff0d7e39fa1a0c5e30681166e6a980290eaa01c40348e830d7e340a2cbc26b050e203c17b8d531a0600a43ca452d805214460388754820702ac071810303e50dfe26d87c282071fbc3a680e306fe05cc08b85110bc6354c081806f10723302288c173022e1d341a0810300de20e465e450f8d5e1baa0b6c71702d9116e071830e889723c450b439b873637f2055c0e3007a001c05585e31bfa001c33c43e59d12178c74643d38cae3a3a1cdc5e31bf10de62f5837886fb0e6c39a43798bce38020b6c69f0d320ecc0b6431589e6165a081c24f02060e720b5c66f1df5053e38b850f1829049638b869e8243072c2d94103828a18ea07fc2450439038e08180e301fe04a408b81210c1617bc0dd87f918a904862cd8103829e038c07f8129022e00f41e8800f000e040c3058a190706076c2f78665037605ac5808bc918b2057c167810b89b62402081c0ff01c6053c007803d17ae04a408b8075000e002c6278df7059e1d343c38eb90cca0c5465d878f02be3a2c26d812481c703fc094803d07ca042c6f782cf0206385c17982c70f8e1eac0ba82370472038c65a4103821601d473e80ff07ca37bc3a68787059e139c3f98223001e183450c81031d01042e1f280ff0252045c007812106f20f4c167844b06fa01b43068a1908b6179c67f810b1d21116e6718e1f0217136c085444b8c1a112a1bec1290eaa27f4409802f005211242288c9d17ce338c1be8d288897002c3d887cf17fd0f4e094800f1baa0f4c30682f3143237ec16984db105e042c3e78ce100da1d521bcc12107ca003c1bc807100da112c167860d0fde0644667835f021509b6336826c86f303fc0908007007a04a433285110eaa0f9408b880b0e9a1124228837919c1112e22d8d2486831fbc6a7412180ea0a7403a83e51bee0b3c62880ff0252045c0b9803d001e001c2d58e8f1d12139c3f788071a9a19940148071091e32ec7528501101610cc0af8785089614b4092812109aa0d021f2c03d029e166c1f2800f0b7b183450c43e5800e0f922cdc0750539053e07f803d000e053c12282810439156e094803502be156a1f2c51d05020ee41df83e48af301cc0378d4a8ae710146ea452b8bce32f228ec60d0a3914460148023190a116e306845a8a1311444054163805e058a153c59b05c506ee00581bb07fa3b5c223844309ea0a9a0ddc49509360b9c23685350889053e094874081ff06ec07f81830806106c0a7803d001e14442e686710cda14ac1a18509059e0b243e787c71d721eac1eb817509b608e420e8cbe8a13387c26d85088a57100c7118e99059e136c3a28239083a330a288c1bb01fe1d2c242841b029e01d401e85c90a2214ac2b981b706860b3c16487cf1d620f1c0cb45738686386c30582cf1c2e0b243ee83c68a5716f471145118c120a7674485e71c3506ee07f841b0fbd03fe0a78075007a003c6c4845d1b2218342e68a191b1a0b4407f83431d6e1f3c3e387cb0f9a1eac429820d041609ac11b81bb1b0e22b4688806f0a0200ac0108d6f191608cc361839c837714c403989fd0dd21124382864881ff053c03a8d89001e183450c8d8d170a35740dd8d871b1603fc26d82d10016139c1ad87f3092a126c1ec8449088a17bc32a41bb80ea3624007814f0c1a28646c684db05a206ec08587f311d2334a0cac6d70a21053e03a803d001e14ac08a81830806053c2e686710cda0a742b983430af200f40ca8c590a3a37ea2bcc1951d1515ce01e8dff18c61474747429d807a1b944168bab0a39053e01e85c9036e01d414e852b0e9612142b9814f0c1a15e22dec5e71d2915e66fb8e8f1cfa0d0c0398531078e200c403879d0a1a2a2c76681891a9a32ec67e81af0af115ce14e80750c12159e2f38e888a57135c14e451d800e002c1408b1089af179c6c5445d801e19c477b43f78ada138a14ec075001e)) (q (ReplayFast.packedGroup 6 0x10e06c83bf03fe07e41d881fd05e60c2447589af115e04bc0218a0507f222ea3f0c06d0fc124fe4ab893e8a870f3c00788170a8524fe0ff81f9042e28aa49dc1ff03f2085c50545438b5a16d41e78542927307fc0fd8013017d24de0418816926b16b42da81730a85036606c8c0491db07e40fd88ec8d23005c3484931974a06c459648b383fe07e445949178bce17ac63948c18b7616fc1f9842712a50986224899e81ff175407f415984c2097c0ac418d88d206321e2c2cf16950c2e2f285e918e505660ff81fb0b7e16d47878f1104c903661e2815915d2036418584408c3708e475444fb8b561102185c1f903fa186c1838155009e16aa0acc3c507e60c2c0ac83f30b5a07fc0fc85bf042e12aa0acc8c10b760f141f981fd03f216b427d8159122e045400582eb03fe03c45d58b5d18b220bc3ae87ce91830f141f988c1022a245c46083c501b22ba2460c441078a0fcc498891708822304498c3c5009e24c2185c5bb0b5a0efc0fc83b103fa13ec18581589263003c32b49178b7616b40fc81fd154d240625486fe8e77104439d43c598660f1448b8c5f0bc63152270cc1d0b760efc0ff81fb077216d40fe8c5909c20b8c41782d309b61f3c4b588b912023ae41ec83d7012e100c0218b3316fa2c02220c5ad088123f60fd81fd11f90f161e28b1718bd23f652988fd023625921e2c3c501c63074496c411030523060fc81fd02aa055c18384f9118124ae00380050b5a07e40fd85b5006e068c2a1492388a2024248ec5ad03f207ec2da800d001e15040d2491783f207f420d84f902ad23fe60182d3188d23b603e81a491d317a458744ef89de317a46ec7690e9d04ce099813711b922ce51988b301aa26ea469c1ff03f6002c5fb48178b5a07e40fd85b5034a068c1a785408e1b0efc1e18a4c8c3716ec2d681f903fa0f34007815502ae0c1c27d433f877e0ee41e183b111d102ae1dc83c30c3500ee135844903fe07e42df85b507a22e4401d80fd015604545808bc917563014071833f1866085c203802716422d72055c26b01fa02ac5e48b01067f2f9c60280e313fd02ae5e48b85044630141e885bb077e0ee42df81fd05be2c040558c3302be0b3c213840711fd0976014806f0ec103f6003870d179100ee4768087079e0f442df85b5172209ac22485ad03fe07e40fd803b04ba0cfc01b867b034a096407e80ef078a12aa07ec33903fe07e4008801301de2fc407e8545102e2d3c0178b44902f00ac0148b7881fb2fc41df83b907860ec45dc8b4b17322dd458f802b039606c407e46eb96d618f679b84db1e8e0f622a2c1ff03fa267c00184030f56205c032433f867e23b421a825d04d6021c5db83df17ce2d74015876118090cfe1e885bf0b6a2e4412e8bb911da10d401d8bdf11a509761e885bf0b6a2e445e483d10b7e16d45c883b9078600ec47683cf010e0044009828f0c6e18f40ff81f9042e09ac22481fb04ba10d401b81a5067209645f88231046a08dc17582090f621ebc3b787cd05962c9c7508b9e84bb021c1dc83c3079e0044009828f077e0b7c12e808703f207ec5d581a304b22a9212ec613010e111c1e783d10b7616b41df85b502e615142d5816d0dba0cfa023c0250dd500ee13583d10b7e16d45c888ed04ba0f7c21a804707720f0c147863d0c6e2c042248917123a00ec3d88209046e180c201899f00422d7248ec087176d245e04383bf07720f0c1d88b1f10122d2c0f78957178500ee3b78eb90eaa0f54010803b01422c52023c8ed010e0f3c61b404583fe07e40fe899f00061eac4638209169e2de4022804703962232486cb570f3e2e0a476c3d111b716fc2da88da84bb00dc12e83cf186e23b2485c5e71719241e4ab8be091e32be457e48ed87a216fc2da8b9107a2007c17d48e996ba202455948e196ba245c4048b0091b728dc23c44a38b5a07fc0fc85bf094603c246ac527067200da2fbc0270bed234e2f68bc28e1b07fc0fe870c917f15a427248b58ba61812458c58909fd1a562288694915b2e4c03248a784660ac411a434580de0d12089c2bd022522062ea88808ad7144c2b582e69143138c4d584e4911339d42988db49107176c10e487b8bc2087243bc23106111346159826485831344160437586ea098a439c143002121be03c827f04c51b962b684e48aef17543724465864a11922bac5750aed21a62e9841f0c05219e68d8d4b0a623552432cdb110c339942988e5690b7366c42ccdff0a6237ba429ca2f0b222b3411a484b898608ec30682d9049219aa420cc39095520c67118da10a62385a416c60d169920ae043861304c9209e2ed8642903b18dc54e47b981061ee40d14819838a382a079c0ef10b603ca40ac28f0c1a09a2160c2c1021d13ce279817102a91a362b0868c901b1584289858105cd1fe6036845108611f7e1b382de8f97162425447c39e2e0fb42898aba8f7b105454b85fe8f6711ac1f64397855e0e5a070cee901c11a2634482a082db175c0b647a59aae01a46834335866a19520ddc60b03751a1603b86848d87174436140ad800e02b215bc07f056d123603c848c8abf157c6d841dd877a077234cc5d10d311e562f683e48b2f17442cb46ab80ee1aaa28ec5db0a391a2603c86888623182c1884147802e051a332c0850cc919560428654851b020c146478f88e2030c35f4397835a) (ReplayFast.packedGroup 6 0x1cc57f433b81fa307410a804508920cfc04840fd8b6a16fc022847b067601dc23c80fd03090cee0228c1d007616d42df847b128611e419d8efb0b6a16fc022847b08f2140c1dc83b106a10cfe45d81ff03f200bc011822d042e2bd219dc5bf0b6a011423c847b0a060ee41d883510cde3162116c91d117508562df85b5008a11ec60e807911f9061602285bb0b5a07fc0fc81fb0b7e16d423d88db0676001c78740fd902e068428140d3937a04b447d409b8136223a04cc1ff03f607f402e88d10132222a063c1b1017d01160228c1c817f22ec01485010f3a0612051c1ff03f601e405f404581a60114332820f0902010c293848516ba22ec04383210f3e0c6419c873c808b034c45d81ff03f6011405180fd16362e9c063804300f20a1c5a38917127208540148071101608b207ec0a3077e0ee41e183b101fa24da0c3c6f51275028e0c380a308a230f20c3c3df00da18d2051c0d30086028a02ec1fb03fa017446b40a381a601145ae83bf07720f0c1d88aad117600a404481d1069e09ac495880916021a4c19f405d83fe07f447980951129011606981fb00ba011403587510f36010c0c3845101460e9c0d8809110ea14645b543a788a20f020c3c06b11762d640d881858396061446a8186814701ac001876b0fa61fcc1e08b4b16b23a8c1ec81b116c60e9c051826b04b90f0645d81f903f6072c0d8893c867f2f2419f8545160109762eb867e808b07fc0fd80450ea62cca022cb3301a6010c308888100ba07fc0fd80c700f20a1c48b826b0012011412e8b5916962d8c227818f0dd5097603c8917001207fc0fd80c704d6017445d80d301b20efc1d8806f0f3e000c29387ab006e1c3412c830d05d621dc2d58237041217442708bbc808b01e40ff81fb018e0a1c49c826b008622ec0fc81fd114a01bc0e580030f560f040228bc515e6113c0af88e2808b01bc45d804504ba2bda022c0d9118e01142278be2914b03645ac8b4b16c62bb4039844f0089220619c8935006d0f065828bcd118e2fb202ec0d300860172095c0151101017645d8029004600c401780d3169e2d5c5768b59136a2d2c095805d16c61c4c5b58079097a2c5202ec8bb0052008c57681fd03fe001402e8237005e2d3c4da8b4b00622d5c5ac83c100f22c52095c8bb005200bc5a7802315da26d45a5803116ae034c1dc83c303fa24e458a845112661c4c1478b6304e223cc09588a4926726d45a584bd16d50f0613883c1037d2476011802915d92466298879e9153096407748a583fe07e40fd89b71266025c452471b96962bcc0f788c11785150e59c87fc830f00a40e5818681a716b40fc81fb0b7e11040418c1d01a60ce40d1871b128d034e22080831152205c069863511763014309854307be07fc0fc816317ce085c5ae80290eaa243e3e788f986260b2462f88b785a60b3c62c8b9b179122a660e80d30c6a16b42df85b50a821c6e60280e3090222dc2554635841e30f2069c44101060efc0fc81fb07720f0c1d880d307be01b40d280fd91a62aca069c44101a610a460e88bb03fe07e407e844f0c6a1c6c593816305962c8c3e782170eaa00a458a471b83fe07ec06388eb050e09ac5e6880f181118d62208083128e247460e88bb03fe07ec1758635018e0a1c3868c0905e62fb231ac8bb077e07fc0fc83b90b6a0f0c1d88b27166e0bcc17b8b231682085c2de8b150e362cf4014893f0eaa18d458f40fd810610a44a381ff03f2252c10b8c0501fa0bac4a487550f9e0b243868b15085222ec0fc81fb115204b408c893c8e1b07fc0fd80c711d623f412c870c81fb22ec4a881ff03f2252c10b81fb162a031c13580fc915307f40ff889503f2238c10b85ad0b7e0354254891881a711042148947183a07fc0fc81fb03fa11444a5890f05d622a446b88e3112a0254479825901fa034c47c48a9917622a4095894e915307fc0fc8451129622ec0fd88a9127a025407e89518052253e5148c0481fb07fc0fc8217010622ec0fd8b5105961f3c758881308622bb429389b501fa0692487c1ff03f23074228894b0852251c45d81fb121e254409688a9127a02544a789b692a307fc0fd81fd11ae225404a88f3129f096411a4949917607e40fe89489297252c602490f921e30124a5c8bb02c62f9a4a4c131026a238a487c8bb03f207f416589cd121e1f3c0958754928f16b42da8541006d241e2428eb481c303843a848b783de22dc04381ff03f2085c0f78906928b00b43aa491783fe07ec48b48fd802623f449c4943801a002431c49418c120f2c778493f83fe07ec2df85b50ea611ec416493b8b9e192248bc0bf11fb00ec31c48eb83f607fc3a948bb81b22e12457c351008701fc02148838ce21b2a170c28111050a961a7853f006d010e02181ff03f2085c48388b7008707fc0fc8043042e184406c85bb077e0ee42da83b103fa0f340a381ef083a2ea402f82a5031e001c18482e109d622ec3388efb1256205c19c88af11d6316447e8c3c92170b442a848fd81b20b4c47e82c905e61f045c08b73037e2e22475cc03181e2ff45de8b27097a2e7a45dc5bb00860e7406c85ad09fd22be5f18bf317ba2ee459184bd1739010e0ff81f9042e036449d893f01e22f9c48583bf079a2f9c1e1894f122e2e8c12b80430472179c5e8412f879a184406c85bb0b5a174c42f8eff09fd))) (q (q (ReplayFast.packedGroup 6 0xb4c02e8c5910f2097c0ce405d83fe07f402e809b0131022e01d88bb03fe07f401880da808b07e40fd806701460f7c0d2804511a604fc10784a317e9011609f80a303f207ec03383df034a001c0d3833900760f2c06c85ad077e07fc1dc85bf0b6a0ec4022808b017a029423b826b04be04bc252834f180a09fc12c871d05be0234175830d10ee0b2c4278191046e1f1c36087ab01a6081451680cd1695034e1e2807111fd02360fc83bf07720b7c06c85ad0b7604fc27e88bb03fa15d41e280cd01a622ca045c119008b00ec0fc806703fe03c40bf846b086e07e40fd80a307be069c03381ff01de00ec12c8691027e0a6c096804511e22b2c45d815f0115011601d86910796064402280fd011703642d681f90b7604fc27e88bb03fe07f40458897112204dc446408b83f607f4046808b11a1011606c85ad0b7604fc27e804482ff04fc03384a2827f028c0fc81fb00ce0f7c0d28007034e00ec1e580d90b7616b40ff85bf0b6a04fc07880ef093a096405e817b08fe217c39d84ff0b7a13920bdc007007616ec2da841111421cea09fc1f903f6019c05183df034a04fc469820f17e904fe01d85ad0b7e24042df817b103a0f7c05181f903f6069c01d83cb01b216ec2d6846b015604cc12f841110be04fc215417b87be028c0fc81fb00ce0694003803b079603642dd85ad03fe16fc1e180bd17ea184c151820f0cd6104442f842b0ba604fe2ff86b509fd04ce2f0803a825f028c1a78067189a01c403680a303fe07e40fd834f16862dc44548f0e812b02546198887007504b606c83bf03fe07e41d882170611025604a803b03fe22ec0fe80bf1866051c0968b01180a04bc0af883b117504be1758095186607bc05f812d16ba07f401d81ff028e2c040fd80a511760bcc5998be701f208cc11b815f11ba0122096c1ef007607ec0ff80a502332d740348b32817f00ec0ff81fd067e051c05f40db805208b40a38b56812b025401d812f1865035620883e8812b028c2d683bf03fe07e40fd83b90b6a0f0c1d881fd0a8200dc06d88d91132035403e88ed01de001c12c8f0f11ea025455940d581b616b42da854116ba07fc0fe889903f2239c2d685bf01aa12a448f40db83fa00ec0ff80d90b5a16ec06d84fd028e03f645d815f1601036e2d685b50a8222ec06c83bf03f207ec1dc83b103fa249c4f8899d025a29fc184815f023229ac58089b505bd028e2d683b90b6a0ec40518360817f02fc01d40c78bb211a4442800507d9028e07e81331126010c05140bf8d22036a051c0a3007607ec0ff80a5027e02fc2f4817e817f00ec0fd81ff0146029409f80fd018d028e07e81330076061400d80a30892010c27488bb064204cc07e8791100e02fc6248c3b09163cf205fc8bb005204cc190806f0eaa1f3c05f8791100e17a4618843102f60c4c6004185826603f4449813f01fa061402185e9018f2d040638b6e830b04fc021817f82662e9449880bf16ad04ce220812f0075034e45d81f903fa034c45d81f903fa04ca09fc04317e1046e234860b0c8103f601d85d300760f2c27d40db917600c40118afc811f1ffc09f4045967a22ec06c83bf03f20ee41d881fd164e0c2417182d30ae900ee01d861301f900ee0c280d90b5a16ec0bf84fd11760efc0fd85b5076207f46028c3309c600ec18684ef18be0bdc4bb8911023629ea01dc8bb01fa05fc06d8c1d186600c40428007122e2ccc2da85bb09c630141e78045007611241df81fb0772064445b82e318b2112c04884db011e25aa0c2c17f01fa036c04283cf117607e40fd81a503460f7c19c8c05186618cc487417f81fa036c042804503f207ec0bf81a5086a0ff420180fd03de01140fc81fb01b602140d2843517be08b41ef8261183905fe60e80e31809036e0bf818501b603642dd85ad078213fc1ff417f81fa011406d81ef02fe30742248403083a08b44cf41859756307407e85b50b7e0114241807b11fa036c0f7822d02fe11244cf874f0f16061445d815f0676072c10a433b880622ec53b813a842b03f40f78b5c830b011407e8c1d0b7e16d4241807b11fa2c0206dc0fd008a307401d85bf0b6a036c241808900f623f431c8c3311822c0206dc21501b60f0407e860b187622ac07e8045183a00ec06c85ad03fe07e42df8087141e085c19c890d095630d206dc8bb02fe07fc0fe80310eb21fcc0c283c10676100c032824f01b50cee60e87370089061607e817f0c160f3c0c28191067630720c2c3a7117600c460e817f0eaa1f3c1e08185080e2c3c5858af312522bda1e0c0fd0b9e0f3c27d43a782fe03f42e7860b079e0e9c27d85bf0b76109c60e83bf0dba0614108840712d10e9e60e80fd079e064419dc185080e23a210acc1d008a22ec5d2803102fe11240ff81fd042a270c127821900c9085660e8ba502fe23bc0c2c8bb00623074130804482ff0ee41d883df006e05fc0c283df006e019c07e8045183a112445d88fd11d62bc45cc815f0d8a2ecc1dc83b10e560d420c2c06701fa0f3c0228c1d0076112445d806b00de061447e863911d61c6c10a8aed0c26057c3628b6b0322154a10ac3df006e0ee41d888ae830b0f7c01b83b9076205fe4578bf081fb085419d83df030a0e9c60e85b50b7e011423d88eb0b7603f433a84eb089222ec0fc81fd09b6057c362892111ca05fc5cc43a795e2) (ReplayFast.packedGroup 6 0x92a12fc00f04bd046e2ec811a8947006c3d9448d80321232250c5d10e7d122e2b2859486fb164c1be43738dae19b42e8869706e61cfa241c6cb0b161b22057c295015d06160c280108883005417d41b9803a11040dc447f800e085223dc5e51b55109e3098b0c86df09c446342b38566170415043678b3617fa1a6c2d706cd09ee26184a883f713c404d414f89b638b2092c39907161bea026c7170bae19bc34b804d024a07ec0a7425d8e02161437d41fb86de0cbc23d404d8cde1c5c09285d70d2e0cbc0a7800d06de182413d8099069a1bec1cf83990099053e12e86090bae1c5c32184c90cde1a5c0fd85970db6053c2b1809a83f705ac00486090bae1c5c321866f0d2e049419785f90cd208740fd85850fbe1bea0fdc427182a1cbc0fd447b960e0b7a23cc5830a66125404d44778b2e1fc4331430589620b22180c30506020262239c0130ec9119623485d9031a146c1f844618dde1c22116c007045a0ffa090c06f024106d64228087071e0a8c1888885011a15840da41df80f600640ef801081e3176c28180f1095d11366b6844b8bca35ca220c60d05c217ec5d64437879a038c0084435876a0a0c1b4407784aa108c03b44338822174c2ff87a70db20c7a218c2670dfa15bc408421588220852216cdfb05a6377a130c261043510ae230809a824b19bc2eb8124857f1b5c2e186630c0a0afc12b44278cde182437c438f892a232a02ec05d010204fc24b8884818b1b2c364838f0189062e2198803100e1e743e6818a817302e40dd42158ba60ffc10a83fc884b0ffc45883fc883f16440768554814b006c052440b85a220ca060c0c107fd0ee626283b8822304442d88f2c87bf0f3c4e84061849e018211fced7119608fa06fc069004203e406f874e87933b5c61185830ac22f6c04d4367859e390a057c60d015d051e03d814683770d9c0dd43c58a421b7219fc6050dc21802116c589006103962e98017073a228c13a8bdf0a2615a42c4822d0135029e307843881170b1c3e287a280c308c41e58423002e228c0d4808b00c2132c00880e5014e0cfa1e1c45111990f060d681a506d62b721dfc459155d0ee60738558855b123c2288f3c833f018c54f819e81eb172c2e3826704ca088456482b105c903be07782ad01e90c260d2830903550da6041826704ca0d2c1a383688763021429f8b24874f3a441688df8871b37ac1688e7086d30a5404c436180d614021adc2b3099d0d462db851707fe12aa19fc2b3021d0cee20886ff10be0f8c2c48495027e026c23383e886670d441c582648653123c03886ce86431bdc1bb8b68863f174c7648bf90666214442f431d8a2a026a18dc2d709b621fa18bc34d01310c4e2e983e886171b6c04d4309871a07b20a4c12302910b9e1b5836880a3014437880e885cb0d9c1c5809885c722142ec82a301460632161c6130caa14fc1a7870a847f3b3c0f7823e855b131408942a589ea3b5a144cde309b637ea13cce030bce38ba139c6690c8509861db83bd05c5097e02785cc82cb0c1c27c816484b718443994259868e1ee20b2ced707fe08d411985fd11060594366424b84f20a541314247848e092c04c422d897e107c1f642158b120fb425f8030814b174c1f684730149081620e806083ff37f42f58dd483fb183c06b41fb86ce0262018c0310f8507e6018856a83df00c440641bb806211920dac0311081069e0188684833b00c42ae419b806211320ccc03103750616018851c82ff00c4387417b80620d6a0acc0310af5055e01884a0828f00c421241438062192a09fc03109bd04de01881b4826b00c418f413380620a22098c031177504be0188c10825b00c455141198062096a07ec031063903c6018831a81b700c45b640d980622d82069c031062d03360188b54817f00c415640bd80620662055c0310fcd0136018804c814b00c42a340a380620f2204dc03105cd026601882e4812b00c404083fb101a111a046c4690bb20352045c5990816050c1948a9e80ef007443d85d5037218dc301405d81020c42022c0131e3d010e08782c309a100ee0f0838102ae0ca40b84031807607ec0ff8031014601dc00d80bd077e09fc610826b008a22ec0fc81fd17923014167880f1d4a04d409888de8063028c0418030806f1b8c40d40318b6a01742df808d08fe022c22488bb006201143ac88070c1a00dc19c88bb006201143aa87cf00760f2c47c8c04806f011401b89470a4e010c61e8b5d091610b2046c08b00ba1124051803b03fe07e40fd808d067200dc0d1819b141e09ac05588e10bda26d45f3408d80760174234808b0892184c04a808d0615025605182a5117600c4022875510461f3c01d8c05189e318c62c87071d6e0b243128bc9059a09ac09987e4811b0f2c2ee819c811702fc04a805d0116011429387550f9e00ec05181f903f6069400381a706720f2c45d8c050626317c0ac88b70591022e05181f903f6025429381a5000e2ccc02e8449008a00ec0ff81fd08d230cc627814704e62c0407e8b5d01f21d3c40483f50ed209ac5e48049046e21ea02ecb330146017404680950a4e23b40bd808a811b07fc0fc805d042e2ba2045c0a30106083c251405d96ba022c02287550f9e227c05181f903f6025429381a7067200ec1e883cb117607fc0fe8c33180a051c1898b0101fa0b2462f80f9059e)) (q (ReplayFast.packedGroup 6 0x9430d44838ba60f2c2d540638846018a15fc0e508220afa23ac6d70cda1d2c27c86c688c30bcc3c64337844e08a42a842259d520894419432d8bce370a193c7eb103e0e5213cc44f066e134c13c8f490e0a0b3434c430b800a0852124c02b0a21059e3068266827f1b5c33685d310be0c2c3de857d09ea09240b3813f06e50c2e37f885f0b1210442ee823117f2181452184c3061604fc23a83e882cf0c0404c85a3046904161e685bc80c7005c031816705ed00c600383ff020a13d401842bf879619b436b8191057e22d41d68327065a120c364869908c21cca252c7b1167512861b982df0941125e00e8214892708e4179855088ef1b0c44e417d888a305c259405f82fa017a236c51f0a36017a233c2cf0c410c762c0831c88cb2f940d6446397ca3cea221c58f0e3d10fe2988da880eb01d40718e3e86ef0edc15040c789861334063411b86860b22074c5d90c16046c151864506ee03a221ec007005e0fb2215c5870aa90f7e6a78d550e4e354a02ac05500360f7a213c01907bd029620880a4881b16c42db84e5081a0fa425f88ca83f713d40fd441b8822174c1b3440f871e145c04d85890dfd0fe6003802f1e2d0fc6617839e8767119c21543a3890211e410741ef8b9e199c42a418d8c160234234838f03de0a8c21f800507f206320abc6ff07c6055a1a2cc23068a0ffa1c4c5eb1c890d6e236846301350d4e2f58e62868b106404d426387220e241d783ab102a098a16ec2dd01310206306823a80bb0204234846505460fc43b3805d09c90cde250862b0b2d0cc6227862485f30be438842f79e2e22fc1f642f180e601c466442ed85da17ac2f38d0c85db339c2f18ce4851f173c67e4289805e171c4bd42799472113c3fb427580260f7a11fc3770c7e30ba115c789036200043e941cd884e125c0e6420b9aca366c3cf8d2480ab00bc003800b08d63b3c251820b00aa09d45ed840d093a126c2dc809a841700bc09a843d047d0736017800b1d9e128c58683b30a36127c04d402f8ba600ba0b4c15d02d1064e29a809a82ef103c2a6415d86622f020a8ce470a6238ea0a2c02102890426038804f80421df201ec2f70f0100be2ea815d021200bc01e811502a100f601e804f1b650576027803d1bc9054601e804f1afd051600187550f56124a027c03d009e04f62f38e0a8273173c2a541218bce397a07dc5e71afd00be017803d009e09e206ece630bc6397a027c03d0baa03746f2812101ba05cc2e8803d009e394c7338e2f05ae03ea090c0dd007a04840178e2e8243037401e8121022a36ca090c0dd007a35fa06ec03d01ba157c06e8121005e17442e785d5007a013c71881db1c520b5c0a7889d0706178c6508e330bde156a090c5d5007a1ab40178ddc821305cc01e812081bb03740b9803d0212048671682cf032603ec41a41098baa00f40278de11ac2106c22140dd8baa00f40178ddd01ba0a441188237005e174401e8e310d3e28ec3d8813d1a55037601780dd007a1a7c69540dd807a013c01481cb00de0c64242874f00061dcc3c587ab01ba03dc084823305d60a2409c815d02be1b9c65241098ba200f402785c50b86003c11b879914760ff472a40fb822e0f8c2e7803d0b8a170c00780070016042407d814510e60ffc76b839d0be21e640b881d304660ed47318e0b05ea0482084c03d1cb903ee2e1811707c617442ea81db007a002c07d87b10f5e1f34164882f06720d0c175826704d20abc732810906f6051c72b80730eaa08a4705898f025b0a6404c41098016170c1348267055e17441c185cf0baa00f42e2800f051e1efc1bb81090f3208cc3a38e0b047226b2084c03d0b8a170c1fe818316f61bec73240fb807a170c005820b041a1f4411b826b0c76099c13280fb07fa0ee40e68cee81f718ec2e88383007a17c467785c300160994133838b007a07341dc835b02123b5c0968151066e02640bb836b06da219408080fb14da19dc53141cd800e002c0e64193807a013c728413d80521962090c03d0b9e0b442a8823919520b4401e85c3000e002c402855104d609c411c8c7b0ae20ee4132408b83b60e0c2ad402f805e0bdc17982f105da0bac2e885cf0baa00f402785c51ca2397460d8c1f1cc2378c7058e6305a222741198235114e15f465382370be617d414886c909060ff410584e70e4a0e6424287b10f5e20a472f854f01321f3432d86df06a60b2432f8f1910261edc1a2869f1a7500be09485d10b9e00f402785c3000e002c0458e511cba398416888490f921f1c3d5802f194e2014105826b04e208e441b8e0b04ca099c2528295052234ec3238121032636c2017c5d1007a398442487c70f561f243da878b0b9e013c72885c3001622741ce8e0b09da00bc09e815d0c7608dc26383a304550a260378476811717442ea803d09a2325c6f3828905a6022a268c03d0ba217540278de10b9e22746e8803d0bce379223bc1210e9d111e18081368887178c6f4412d87fa170c0058ed7088e04b422143d58666099a1cac44f14720f54269840308ed02c636b861d0d960e5405844cf88b21e4a264c4f302b5041608288ca833f005c0cf40518aca0142136c5d104d90d462908350878701b41e1403b822a00ea04ac49d012912c63048678894b01fc34e40b380e602ca07ac00d01e90cee2e9833a83bf0f3c0ef424b80f2) (ReplayFast.packedGroup 6 0x1441cc803702aa17ac17a84110ba60f2c15585ab0cae0c7c1fe83ff0b12290c33384a885eb120c6a442298452089c3c341d3804a3212028c39f073201440ea803702aa0fc430881d104d6074c2f68d3883a70f340c78d3f100a0bac17982f51a1e35040c18eff0be2074a1f8c05103aa00dc0aa85ed07f618440e8875704d635146a682cf079a113c0c783f0881316ac6a943fb8c2207441358ccf1a8a11441e6863d031e35421f8c35f1e910e7e1cc81d51a950e66028839700e200ac24e439783aa065a12bc24904ad0abe0e4878484af1ec41678057041907de1e583f080a317b4207840903aa00dc0aa82230c22020c1a782ab03a20e7c1cb82af0506149c15083ad0732014469684890056137a028c3cd03ee063c02882570df61714338833f078a21443018a4307f5103e2f6840e872f020c1a782ab072e074221dc3cb1001049638b866f0c120d3c155825d0df6049439a440f8b9e18241c48671087621aa092c6090cde1c5c092440983aa21b21f4c02f0da500de2f6803687cb00bc00785ab1d250be64838bde806f00dc0ea82f907ca179c1a6847f1cbd0d36017800f0c220d321f2c3e51a8a038c69843e5805e003c00583e501c601d422e838887cb00ac0398e370c22102c0c78e7085f30dbc00385e705f20854735436f9cd2038c71d434d9dfe0f92198c07903ed0be62f38e58806f17b401b40478bb20fa201bc04703aa00dc6a283cd0af2184403c818f03ee354469883e11909011e0ea8037008e00ac2bc8079040a0be430883cd031e00ac2f38611065b39042058e9085f318440158e6d1c6e143420587f3104a39c433785eb1ce60e5417c42058c2239a471d83cd031e102c740401380262f7c1ce82050b121982023c0370c12088c2e7833d008e10ea17cc84f1ca10b56012840a84e7006c10a41f7879a281a023c5cf0c120a1c28184af0b821bcc13982a0806f07541d881f705aa00dc6a28d4d008e03946424047808e333a01bc2d503ee075419e80e50ace0cb40cb8453006e14aa16ac1f7061e19c44a041f783aa0ec40fb82d519de395c69d8e5d0056000c3b58ea285ab07dc0ea83b10c12394469d83cd00561c4c7308e2d05a220cc17a840f1cc50a3e1e6818e83ef0dbc1e681d503ee00ac6678d4b097a3544147887102d63532147c4bd1aa2134c147804d1a9a3a8c56187f8851f14a429784bd1aa211445ad8b5f0dbe134c26a804d1a9a3a8c138876d0ede1dac3d688230ffa083431183310fc20b5417c41f786de0f340ea83b10eb207dc6758cf9059e186c63f841d073a2f7c0df858919fa0a3c304816b1dfe07bc25441f783aa0ec40ea84eb0eb2201c3fc81d509d61144423899f00061dac1e6852f0a5206c425e809f03ee12ec33e850718b60d343cb86a1081113ae1e687d70cfa3a02204c61b081112fe1568e6e86df0dbc0ea83b11c6e12761678224876301cc03788ce86df00ac6a241d583aa1012196c5e719fd07561d8865503aa1274161c5ed067907560ea84bf04460b0c196403784e200dc1b744c39dfe0e2225fc23f0761128e2f68e368763075419642c38cca11bc29f87630c1e0d3c1558b8b0d1102ee33283b101760742051c01b0146128a11fc53f0cca0d3c15581d1047e0b0c1cc86fc87e3045440043ed87da12fa116c02f04590e7e1cf8267055e0a841d583f0897f07f41d983a2896739840c88e6288ef32fc0c88cc0881f173c77f440b8eaa1f3c168859f1d6d07562f681d487db16dc2d781b50836103c42f43e185a212ca0c3c60f0d7e11c42818287030d0e9600d846b161a1cb42e980a307d90c1e3d885b283fb126c29c867a83ab179c30783cf031e39bc0fe8e911a9e01bc01581d50d363a4c72082f50815075604385cf1d123904168861b10ae32f41d28cfe82ab13c46d484bf08ee0554271830700c236f426182d909b208dc17584eb03aa0f842a882d10ca50f864858db883ab01fc14d829f01e618c40308373022e1ddc0f883e103a9138e2e98061027e217c10a86ff081a006c0fd84f505150c1e23b84bf00c205542788dbd060e016c26c84c38ef2130a26fc0711d69130e6488db71112304c68c415582aa137c271815588ee174c25f806109f613c442f841108fe085437f801b0b1213d425488530b6e1ef42618869084a149411b815505d61e1c6de885b191a36746098d1489f712fc23b84f109f601846de885f042a1bfc2c4801b032a36bc6d68c8f19ae36ac39384f5051612a468b8549098a03e421f88c889eb0b6426c84990226081c10b44f189e2120c23b44f189ea366c23b84bf1b7a13ec3088439056e018427882d109c6347c64a84fd80e20512278c4f11b9913ee6d385e91b5913d623b848309e9091e14c8246874b00bc1d244f5897e11dc3088439047613ce18f885f0dfe130c3e5445785ae115a278c5e91b7107560ea866289df0b440a244e5849e2a9444e841d17be174452244d184d6202223bc4d11b6212fc6cd8dbd09de05946ae8da909ca370422784771926008c40580710fde346a272c3cd0b7a02046e284e51a3500363388efb001a08f4057857d01320c042ce44ef8ef236d2275c7e91b2d13a603c8a0689cb0b4429684ac858b1ec43e782c489c7178c2f48db689c3093c3a444df9b7617946e544d19b8e178c6e144c7804620ca25fc32d1b41011e13880468967)))) (q (q (q (ReplayFast.packedGroup 6 0xb3c27381bf0fde353400681459a9e178c6a9400d80260f342f7805b0afa00342de81711a22040443381db02be241208fc343073e06fa072cc85059e020427381bf1975024e039804f197a123c16784e70bc6201c0df8cc1078e32ec0068cc2808b05540398e0b1bc6004c65382cf028a1f8c69d4013808a208402280131c0d01165d4803581ca014c01a8dbd023e0f3472b8def01c6011467c85eb1d060e7420e84f91b0e0bcc049878709b608dc4ba8e80823f00d40298dbd1c2e047c0b1ce830bc639fa096c12d01790496236818080bf005c20984dd00be132c1a8405381ca2ea41e6816301c6014c0228125080a179c2f58e9319fe10740c182cf00da02d46c541639752014c092816706b20f346f1839d083a0b3c27c8d7d016a01c40368d3b02c633ba0b3c353024b05d40098125079a038c0228ce3010601b42288011002a37544fe82cf0f621f3c10682c904d609c419c81671c35049601a8da080a30d3c15581d10c22049461782590e320142029c03500a505d60098e0a82c71b54022408f8476023a009c01302a30e742cc86bd0781047e2728083051a18340ac80bc811f020c05e816502b209642aa841f0549014e5d481548027014c0094035883a00d473f87bb006a39fc04783fe81db026414c8bd2811f178c2cc83c10d7a3a0a01bcdd51c3e386c67182d104e2150c3f0403581ca00d401b8e4100a607d201acba9011e00dc08f805300e62f7c24280e308e600d40768451101610bc3fe87ab1d5a0f6409e85e7044e05d46fc413d9c3a07142f181051c4103b607685e719c5014e1ce841d17be014c2cc411f811e00dc72f80810279023e5d484e5023e023c1ce8bdf0d8613e42428073053a113c0df842f0ffa3ab41ec881907de135a08fc4e5006e023c5ef848501c611cc03981ff05da114421787fd0ed63a8c14e408f8242382a01ec4f91add00de5d48037007a05440478e071a6200ac03982f8811f00dc01e815102e634c4009805b1aee0ca4720403d807a00dc04780730316072c298834302c61d2c0c1848508060f9c3fe88031d5a1e743e683d70312047c08d4163868601cc0f78d2902c634420f7c53100e624646b7802b05f1072e0718073079a3554711802b0a1a06fc2748e8f1a0a16f422880911d31062e0c581cb0d0634a20e5c3430a6201cc5ef848507ce3ad4401802b0f9a12d422d8e208317388c2f58e9a811f00f401b808e82d7100c199408f82e6023c6aa88670686004c02d8d110742062a047c173011e216c6ff83430026016c105408f82e6004c02d80e300e60f340478343123213a4669845113fa0b12047c0e300e60f346c88029101611442748d0480270e7420e8bdf0e8216641278aa50296004c456403d806e218401e80731cca34ec7168e0b005617ac731808f1afa241c3a5408f80e60bcc1a0403d806e21840b98e651a7638b41a1803d00b61e7c6be403d9cca398c72f848f070900de01e867100e60f341ce8bdf1df613b427c848509ca0fc401b8ddf1a4a37dc6b28dd5089e072c01482f3011e10ba01bc3f1006e386c6b78d290f2206fa01ec39b006e2f7c01e839d09ee12a40b584e503e505ae1e6816b03dd00f63a0839d09da07fc01b8d6f1c4234a401e8e0687e3382c0238de281cf13d41fe4053849e2a9402980e687cb01b4405426380fe0a6c26c89a904c60c321e2c0190d750d161678344832b06542218ed6878304e4270437789b6115a199c4511d5e1fe2073c0e700c905be04386131056283c1c58377066503ee07d8d6a82bb05740b743bd892a284a1cbc39701990e7e3e082ca87330f1430043978ef602fa1c0c34312c10b1616782c486fb39642f18e5a86a3043c1de82bd153e117a1a2c2d31bb10d060e583430a621dfa196c06d1245053e1e8814e806300bc01841ef882a07ba074c46901d101762ec805c857f04fc15f431d8b4e0d42178c5d709610b1e14484b881eb01b41784009801203d2023c201008d0a5e3088430831701cc0c5427b84f61bfa0f3c31f083625341de86dc831f14443a64157925e32220a4c499119503b665e847319fd011e02385eb0bce0f9203ec47f065901461be86fa808f063c0e8805105560a5c308807d0796174c77f86190f2a104437f8149063e10944a68ee517b6011a03ec157031e07441558051069e0b0c03e80ec82af063c0288611069e0aac0ab82c2829f053c72140ed879a004400f80b703ce06ac0d1853701da0d141fe84150639055e03e8bdf08e603b412c846281270bcc16780b5101e0b1c0498a2482931fd420883cb00fa07840ab8537078205242b68312865b088c2f6834085ab009412bc06d0a11081627c838083cf01f429e81e70349063e2f6805105aa07540aa820500e6063c02882d500fe10ec012852a831f0f2c308807f031e179c196420580fe10ec12b81f104090dbe2058caa85ab17b416a434d9d120e5474942d580a20cf41e6834d03aa05541cb80730c2201fc0c7836f194e38b416a8e6086df14ac01283cd00e61d640df85eb0bce3a243af8e92869b04840ea8155072e0144308833d079a11cc0c785e719fe12f47484257804a32d2102c20500d633e2028c25700a200bc007839884af075401b815500a20e7c1a682571cae17b41b7439f805e003c30884c2869b001c10a85ed069901462f68050873317ac204405183aa) (ReplayFast.packedGroup 6 0xf40d640e181c2017c42288c281c303846f7405f8d5237aa02ac085079e0e3c00b81f70826015400883f9087a00bc092805f021e0bdc15e851f08bd039e1c7885f01ce1bfa04dc085011a0e3c208847f10be1bfc20d849b01d20c7427f809b076604fc29a83130dca0c22046c18d05460f2404640e9871e217c073c33b125a0f8c0c681e680a71834029401b80363c12072c6130d7e0a1c23884af0566030a070c613047503764c780ec81a30a5c3378702819301fc14d8631068e0dd40d540c7910a0c4407480c709550316309808707560edc1508a88817701a407040b9817608fa052c84f014a19ca05ac4810cf614ec1d940a98afa1282052c5dd0b6e108436d836681431b5c062405d800e002c02e82e280a7014c281409388e20a1c49d405388e21afc143848b12750116641802902ad00de01d8306801b003401b8404801b00342148053006e326c6ea847f10be1bfc10a84ed0b1202946fc800519c201b404984e3125a01146b28d25149e20fa049c037001a375437f885f0b1202946708215000a12146fc8429011637fc23f8053193637f41c28155008a349402dc2d905361364131815301dd011624284290192304c06f805b0516149c0e4803d868e1002006c0371bf2179c01b8de30852014c64d8dd5001a37e401e8d25053602046fb844f0bc637f40b286311aca1aac01183e519c100f60388021091e1d6440382ad085e33842278df70c1a0a1c1b4857d0da100ee0108510806f00dc01d8093057e24b4022803d08fe028403683bb03e2118466940a187c2179c7484093806e0bbc2f58036807b11fc2148053197a32140f88c7f059e01b405a8c8b125a00f2022c037007610a402980710a560f842f38e910bd60afc749403f879a12ca01dc037007610a401f8239061e011472f8d4f012601cc0aa82cf0f0e124c17582051b15024e012880b07c2113c74881051d1101162f38036807f00dc21480530a5500ee21480530a5601c4124830f0d46208c01585e707c21d6472f8e910fe604141a64037807600fc02286ff042a1214002801b01263874671806d0c5a24b415f8d6f1c3e008c205860d006d024e10a801b10be1bfc208842900a6022c04980a105b2020426c81491096044c20d8433042e075c36b81e10849028642f86ff0b12174c20883cd14a209ec25482cf062602a420686810d1e1b5c345864f032a0f7c5388d4d14c2185c53740938852022c242805302aa138c27a8d531a9e0e146aa408b8ba60f3430882b70b560a3c279404581263874247803f004201c401d847f082210a43ac80031d6a201c3c185271e7a11245088313000a006c2698ce3059e037c0938ec1039206bc0d28154807710a40228e0b01c6003405c8d2900fe00fc02983cd03e617bc068803b1ade02840368ce3059e03742de81c5011503760af80230852386c22786c51c3e174436b810304f20c9c3de836709da09ac3b4878b03f6100c09d81bd009607240d280f70d4d028621480530bde00ec6b7802300fe0f3406e80a0807713e401d40dd81c6113c492880b0f9e008c6b7847509f2078470f80eb02b503461e686110b560a3c06885cf1c3e1ec470d8eb91501034630881d1051e09ac42e8e1e808b02e4214805301a215f406e800d01060114057860d051a04b206ecd3b04760b6426c869f120618c414f823705d6096c2a882cd05a2398436b861d06e61a643de81f881a3037405c842900a600340228081028902e601f80210852024c7058e1d001a020c03883cd0eb2178c4038e2108aa113c050ce1b0c1a16f42058e1e8127042401fc42900a6327401f87ef197a217c37f85890ba612a4206813f007900fe2148053193a329c01f800c80b701b401080df055e3ad2024c05b0da101160228049059e1fbc1f584e71a9e0d7c2f187f3104a0e546a940498fde3532022c109007f00fc3f78c84807f32f4038803f1976113c2f18cc102ca2adc645403f997a020c306828d015e02f414c80990afa00f62f18cc0807317bc2be866d02061b5c13686c90f7a0b7c1b880b903f60dcc2b081aa801b004c0228155001a00e464e8ce31c3a1144039880b004635bc1e6803d1c36178c2e78e210b56060c418816a8073004c01c8c9b19c200fc692823b010218446fb885902c20ccc20180e6807f105c40382ad1bf100e6039803f009200e40498081199e11446a780811016008c2f18d1100b6354a01cc07302c206fc227880b0ee21d6c0688271167600e405040d1999e0b6414d84d900fe081c077409380e6353467e823b09b2114430882eb13fa3a3c3e787388093321463f82d90102114411b8cbb13fa129201fc073007e13bc41c8021082e1ec43e7874f0006201c0df84910ed21dac04980d119fe114407c881b108e080c08e804881a30ab42f18d01020a340a049c3cd19fa3a2c22880b30f520f4a01fcc7f197a00fc65d860d079a0ab440385e309ce0b4423b403f88a201cc0df892504e2202c3b8875b09ce208c050862304120b44068865d046e32fc1e185d1158d0036009815500e600346ea8c9d059e387401f803d1c3500fe281833905921f3c09e803e807b01cc0b081bf0eb2178c011803d1c41003600680931a4a08ec04084d90c2237dc175811f1bfd024e6fc80131936008420b8c130a2206fc42c87cf1bee1c4c281842d177d0036009809301ca)) (q (ReplayFast.packedGroup 6 0x37a022c0cd090a02fc14880870c2601a401e85e3079a32b4022819106dd01160228165195902260448037057e00340b14089871e174c185841110be1bfc073808d06ce126c28b84ff0d6a06da024c36b0c8d00de2e9885f0dfe10343e5400f806e003c1f481ce806f003c71b800f011634c401b8013009238ec72080710c220a3c7218ca31c5a09bc0b283771aed00de17d80371a6602243ec403785f6033405f80b901122dec01b8da9072e35da044c08f0bde051c00f4037817e0a54066808701a1006e017800b161a11ac0518444801f006c01b800f005e16ac05840578042042201bc00f005e16ac003800b086e003423f837d001e00bc2d58611001602f414c81fd0e6a033414a80d1022e07b419a401b803602b400b8d270116012400b8087017207f405f82fb1b3a2b3414c8295072e35a40b2857f0e6a02641bd823d0112007a00dc01b0116006c01b808f00ad022605f82950532021c0668611062a070c23c809902fa0d2437e4057817e0a5414c82fb019a007c1bd8147030e026418e894d01a501466498397191500de00d808b003600dc026c00d1a9500de00d8035006e013c01dc00d196900de1e6861100ce01bc05e801102aa0a5400f81d1069e0dec05b80dd034610ac0d5401b806e006c6a2803b014e0e3201dc3cb010e200405c86110076043c03783a50e5631f42778cf680770f2c0438801017210a4077872b1962008407c883909de1d443e78db90eda0b240d885050139006e01b83cb00a2013403083cb0ba616ac01d801b19e100ee308843900e200ec277864c80a300dc03080f700d2013c658404d8036332a01dc3cb003631f201bc037017201443088d451b6a01bc07580ec806f014430880371a72393c652803b009a015c676404d80761f3c35782eb1ca608d42478291007900de734804d00a218446a28cf300f200dc658405780f20c1a026c051009a350c65780ef009d0136167806d009a05540e8826b1d4a03a46a2404d88a20b3c25e83651ce2134c0268d4519620fd4736405180a2015c13a8cf280af0144679837b09d2244c73482cf094e21f447b8d4480a3015c07680571ce2394433780890c22044c0aa82ab03a20d3c14a826b00a2056412c87190e0209742938355046608dc10487b11d621fe473441139cd20b3c1b284d3009a242473640578c2219d40ed8057010e02e413a87bf19e636d433a83831ca219d40ed82d106fd015e33a8383022634e46a1831b09d2332c25e845102aa015c31e411385a219d41c18113023a393c678831b09d10476253811d09d233ca08ec8f710f9044e73482d109ce201c089815503a209ac0a088048227044c1568e50822712f4729410f8c220e9466c410980de102a077c06900d603bc6a140f79a8e178c17a40d187c603741d18479069208f406840ef81723462076c72b1ce103ae043840b01d3008465840cb8bca35e2040ce57001a38b2018c2b7053600c40768081017e01d423f8e2d001a038c72b405b802e37e2024c05b1bbd00c607680ef009200c407b829b017e055411a82eb002608c411b8081002e03a4006807301d638fc65180cb1c5903560f4814c8193003473f404981da01fc77980ef0092240c14d80bf00261a7c31880c90d56150400f85630ac20352024c29b135208d4131830d06960122077c0ed053608d417580bf046208dc34380ef01ef39043f78df881df005c137800d01d100c6076829b017e004c0f8803081db017c07687ef0bca38da076c7ef1c8100e62e8803881d71e1c6bb40e98f0e38ea070c5e91d0502ee2f28e7e816339cc2f18e6e815b005c6f6409f8bca027a052c3990c05026e336809a813f17a4749409b8d1a02c204ac5d3014a01562db86d908420d9a00bc01700aa017c00981d51baa004c047c3c1073a1cac0eb859880ab377c02f800d011e017c00b809500aa016c3088087077a02fc0bd829105320a54242809b028e0dec0c38419063a026456780ba812b017c00b808b07da230a045c3ed0115023e00b86110476226c00b805f0c2208ec02ac05b03aa3752024c29b0d5602b412581e51352026200bc6b9012a015402f808f0026005c05f80cd0522121469283190092359202ac05f00aa023a04ac0171b35023e6ef805f00b6023c02f80171bfe326c6928d9b004201bc1a185010ea21e743e6876d0c26046c165842d05d60254670809f1bc61ae40718613010e366c69280bf02f60a6424d839703d635942bf84c8813f177409a409580de06c407c8ecd0646027a047cddf00be211402dc00d1bdd00c6422807f10be138c02d40179bbe00c402f80830026184c00b8de301c61ae4309808f0da101564228012802f0f3400b805508260e3c008809507f100c66ef805f001a017c0188def0d72184c041823b017e05ec14883b9090a038404d8dde81c3020c309817b017e0a5414c823b01bf069c21a85af063a02643c78a4301a7106405dc24d0c0d026e00f84371a42325c66e803d804202ea018c0e100be00c4461803d0097184c1d2403d81ce0314025838f019a05dc24d81930079012e2f183791bb500f624d838f0106083c0698add045a0c22018c09b1932037c6b1815f0bc637d41398d230042337c03480f90e9e1da4025840307fa00c401e40df9a4604543fa8cdf007a1d2c398403d890a0a2c06f81c9007a160c2a0403d8106) (ReplayFast.packedGroup 6 0x644f585df0266013c110825105b900e609582550aee228c2118a9d0071012e13e817880731a3c303402b84aa15dc211804b065e22d2012c02b004a184c0bf802f084d00ae0128223058600ac2ed8281108a0152015c0250586184c111802b0baa018406b8ba900aa0214135805301163a746848d5900723312045c08d011500e61498039101102367308d510dda32fa045c5e71a1501564158a0f07160a8415882608057009416186130446175403080d71752021401580530bce0f6c7448e5f011633fa029c5d500aa0c7a022c0db04fa03643098053008a0ecc12981d90842181a045c4db117900c626d82d3013500960cb802500f203c400c808b058600c404685d5078a2b041534025811617b40128d011ce20b5404940258bce02740188024813b136c2f68cf31c6e11441ec832d0d4a1fca04dc30505921c143e7858d1059025600a806e812739c40188cbe811f17242e2817e80ab007402a841105ed023603a8764809f0064027408b8bda179c73784971cbd00ce0198ac4804b32f4012832d19fd02263058469015502164a6895f090101ee041836280e30ec407a8dbc808b01fc0978269008a0992037c28105c200240c2402b8056074a027c1330439012e025804e80c702cc3ee811a80c309dc128826080a7169c24f80b480a301fc779404f84aa108c0cf404d8bda39d2025c5e104aa018a022c2770696026201ec06d0d29006e0e6801a8077182c049400383ba000a01bc02d1ba900c62148012805b00c4001401f800615ca00bc0171bad003e2c381ec8007003c3548045006e003c016801f0006020c146803a805b00dc0078003005a055455282910c4e1d0c71d8487019500b601b801f001e012c001847b0c160f3c016806f007a0a14507836d0fb6189c12785990b9e193c32486b708920864302403d810e00ee057803d0c4d00de01b801f001e00b4001874d0a2225143ae806702aa02bc146803b0602038201ec301007708cc1238234806f007c00783f30a16218c01680690075007e026801f0006003c01b8071017500de4a287b10f9e179404f80510921007e0258003001e00dc00f85e5013e3a2472f8e950dd200f4748401f803e00fa01bc003001e00b402780370bca027c028c6e9074d013e037877880970184001c04d001e000c25b401f8cde012a001c00f003e003c05d8003001e184c1e78191013d012e307825f0171007e016818e8007003c25b804f001e00b400f80030176003a00fc5110f41000e00784b7009e012c00f8085001e014400180530bca3a2401e8e948007003c00186b280a3184c016840b00d2218a027c715001d012e00f803f807e1d8c11f403f847e199423786550a7e183c1bd834f17161c8c3854003801e12dc00783f3003e02140018051018e009c01f807b001e007c001805107e60214063803f004e012c168804f10c500fe745804b007e340203dc2d1009600dc2f287a4807f009c03482710ec1000e01f804b005a179403d80030a021eac3e684c1198d01ee0348c8080cb01a420540518cca11ac11f404f80d22132026c775001d007e0078775003e011625b800e807f1794643401f803e1de4007401f859e003c3ae84ac801f016c00f8e37003e3514007801f007e0b3c73480711cde16642f182eb1ce620cc3a1804e807f0b3c00f803f09fa32c201fc00f003e39a2007c00f003e00fa01ec70705a2136c5948305107a0ce43ad8628801f003c00f803d1cea007c007804b00f6184c28583211ce20e3473687071ca239c40ed838309b629a201ec01f19e6007c01e803f879e184c01f403d80d200f400f8613010e01143a1804d0816013e0148d80809b3614014838d006d01162cc82eb079e007c007864d100a09c4339864f1cd900f601e801f19e500f600f83cf0c2600f401fc191016100f60348cb109de39c201dc2cf006d00e622482bb007900de3aa8ea50f9e0e1a00fc01f1a6200e4009803f003e38ec651803704e60204720802100e2304c40585e3087e113c722803b1c7d00de009801f1946008471d807119d600dc2848080806f00dc72082bf04dd00e600f83cd001e01946518e410c2600e471685e31c8a05942f781911aee2454721814f07060b5c2ad40398c260ef42e9841110be00e40da884f0d6a0d9a01fc01f001e391a01dc57d0c1a0a1c1b44039877a0c2c20880e7011a1684212866b15a2025200fc00f003e01346a7803900ca0f441e68613190a178c6a981650bde064468889150aae0e0c1af855a807300e469e8613036a0e3c208885f01ce213c20d80950d6a109201ccd3b0c2606d41c785e31aa600d642f884f0d6a106a00fc01f01920034007801f007e022401d80e3006a178c74181650bde361c0ae804f00ce01bc0aa82cf02be011405480390206026c1fb858b0611011674081db0706042a01dc035007500fe00f80890101007e0448065003e32f405f80cd05220ee4242803d19fe022c0288dc2803f00fc0718065017e033414a82fb05320ee402285e3003e022c04e85ef0afa050c0478098813b371c028c06f009d011603280cd017e0ee42f18cc102ca0144045801e807f01946538613017e03341dc804519de022c6d8806f09de178c01f4045808a01960a8839d0272093c2cc841d0e8203040a580650c0609d4160408f85060b9c507408b817e0a5414c80cd0c26))) (q (q (ReplayFast.packedGroup 6 0xaac0188061001e02d42aa400780020aa403380a3048a175456d800704fa2ec40098099053208bc1c9803080271754031832b0e8a0842003c001048a0b642ea80a30552019c006861f000e29f407f884303760c9404c817906e200ac007801b03c6148c0528acf0b621502003c29900f5000670e85e5002e38441e6800d1c2e387401c8ce3007e011470580ad002634a403f802f000e008c6b780010a3211d43164001804635bc40c803d07b2149c3f687f30eda1e240198001016e3682022c00d003a00bc69480138042004c64e403f8072338c0068e1700da387401f801d005e34a43ac848f100e11543f084490372386a01fc03919c6003470b82571c1500e61e6807900320042006c05d001a338c309803702fe013a01bc5d5009d001e00380a8801f001c0074031800e1192017c00700a100ae00381a28023001c008401b800e06aa006c05d010e184c01f8037001a006c6d0802f1c1602ac06d808f04d63b940228d291012327401c802a805f017401f8037001a387404386130062001c054802f00d2035c694402f8c5a035c0238d291c3e0084048401b800e017401f8037001a3874309817300d600bc2ea8e0b088232742fb8e110c5a1a6c06b8d2909a205ba006c05d001a386c224845901b2382a006c05d1c0e017400d800d006d013e01f80368037017414086130c2a015400d40318bca017a00dc05d010e184c1408267067201bc0448e0b1c0e00c470f8095193a077c671801b1c4609941c582011b42026c1ea87bf0362084c1b68699104e014c71087211c3a17ec02f87271325006e04386130502099c19c808900ba381c705804f0035018e12080b280c30ed417f813680bb0214016402f800e021c017405580aa386c1e7808304ce07441ae864f00ba033c336806101ae014c050405d8b9e020c133834b04ca190c33482a1108a384202ac3cf0106099c19c85e90bca382402a8e271c4a2e6c06d8e1f00623832017c3cf005d01560168064807301dc01c400b84ee002a026c1310059011e1e68b9a80671dc4115402f803a004200dc0311c3d001e04f80070036381c0128dde8037001c04f804d0065001e026809f000e381c02e8e10800f080402a804d00c638dc017801b00ea04140ed83831c86053c16b85ef00aa001c09481170332156c009804680c7006c07182c280bb038c00d405580aa013404f805d006700cc071805f9bd600947084033813e00cc05c8e1080bb006c04f8055009a038c2874055813e0e24703404d8bda027c05740479946038c653403380360094202401b803638b4017c201005a0154703401b840200b400d8e0b040200b4019401b8bda080400d802f08fe0b0a017c0811ca1006e00382f3059e04a408b85e709261fec3c3826b046e283c41581a10cf6397c017805d08fe290c65884230c05001e003801b0242006c41080e30586006e04f80071c0e382c071808c800f011c23f801b000e013200dc47f004a017c1148054800f11fc003802500be015400d80570bda39d467983810f9a0d8202ac47f094501362f682fc800f11fc0038055000e027c0588036800f001c023c09f006711fc046400788fe128c00381150402055403e847f0066011c23f804c80670b3c039834300c6119c22481a90065006e309801a80870aa4308804281770aa4223400b84fa111a003c0bb017a02fc005800708fe067422640bf805a357a05ec03f017717b42f38d8308fe002e05d800b013e03ea005c00b000e35dc21b8d80817717b404f844a817311fc705409f813e00b2014c0210052322a04dc5d5010e184c1ea862f0435021615485d5010e184c04e8245010a02e453e809b141d02e6122860117620cac0984017807e005a05bc1af024502d62d281c681670cac30040b1815e125c70840ad9c2e114405680f119c502be2f28e1c80c31e54030400f8356003c0d140ad9c2e113c70d40a9879a00944bd8c9c814f1b7410840a38bb60272050c03f003d027e003819c813b091415482810c1a06cc53e809b8376086a04bc24117de086a049c29b07b9023e2db85a9076602aa001c24305120b1c00a821f00060c9414d822e811733fc0348d4e80cb00fc6eb4057804a0752021c13106920c5a01fc201005a381c006c201011a0034100808d011600fc082860d010e211401d80c5068a076c02b8105036a20641c18845010e18341ac80cd092a126c0cd804306b6070445c8a5d12d6025c67140579a52327470f8ce30042019201fc08d007e0804006403f807e022c0468035871e184c01a403f811a080401f800d801a385a01fc08b011a0f343098845032208040ed8819068a0e0c30980871c16386c071808f007e368402b88710662338a047ce1f1c360c843588e2280af34a470f8da100ae3272046ce1d0bca3842045c201005a07ca030c0611c2617a471340618bca143a01dc4af007611c435f8aeb0aca030c072810707710156012805e80a70a044158a0f0716182c2ef80d700a603340b780c5054203f40cd86690832180a027c28101b6283c415808705e205b415a82db05c900962f380250bd63a4a012c04f004a177c1ab404f8bce013c73f40538bbe0b6c129821a809f00942f585e700a6013c74940538586004c24b85e7197a397c16a8cfe809f177c1e2848d011e013c1d786d700a621bc1c885a280a719b40dd80a0809f) (ReplayFast.packedGroup 4 0x10c05d800b021a05a430f82cd06e2003c08088650036008471584c71af5008672e84531542131c668401b941a2314020891a802f00440278015003a329a008c0090022000402780150006002c1228a7d0c3e0b6429182eb059a3214014883319450046000804f0752013c00c8003001a00443ac88070fe6006c0088009009e000400580030eb21fcc01b82a9048a29f400b861f067e0bac16681d710660ffc0a787d48013000401b804f048a004c1748001009e002453e401b8036333c6a283bf1a99006e00d84070bca3a242678cfe803739a425f8cf280230004027802100460044688806102ca006c18180088037013c53e8000802300840138d448013013c0008245014600dc154830d00220294004866a8027004c04b40178002013c15480a3048a25d432884cd0cd50046000804f0552091402580dc801316dc26680a6800f06740004003800200b40338001001a0aa400380030012170c34f8289002e0134038827f003201241ea400980ce006c13f801915b60024008401b8002001c00683a900e1000e0038067000200343088043075a090400b8adb000601c4049829b045e0bfc07982b90b52131406a401780020ed400382a900ce003434f828900e209fc00c8647022215c2003c0670002001c308834f00b22d2402183b5075a)) (q (ReplayFast.packedGroup 2 0x7c043861300ae0f3c2f38005032200d419081db07063a2400085e7059e015c72f8e910e523a52002c30f0001000e001861301ae0cf400040038bda00060008007009d0006000804f006e027400b8011009e007400c800d08fa00040028015006e0aa4001824514ea29f4009800905b20ba4291811905d6) (q (ReplayFast.packedGroup 1 0x32472040038002009402d8003000a2084000400580020014111803b059e0cdc2f3808b04490016002800785860002002c0010bce390400080250006) (ReplayFast.packedGroup 0 0x6000400380250bce)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30818 : (runProg 6 (evenMask 217) (s30818,get4 s30818 0) p30818).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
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
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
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
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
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
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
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
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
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
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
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
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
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
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [15, 63] 0 1 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6141 := (m.poolC false [6, 40] [15] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 40] [63] 0 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6423 := (m.poolC false [18, 40] [63] 0 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6635 := (m.poolC false [40, 53] [63] 0 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6643 := (m.poolC false [40, 57] [63] 0 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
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
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  intro h2 h9 h10 h41 h50 h51 h57 h67 h74 h85 h89 h105 h116 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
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
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u115 := (R u51 Z2575 51)
  have u52 := (R u116 Z2628 116)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s30818 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3665,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z883,Z5345,Z883,Z883⟩,⟨(R (R Z1817 u67 67) u115 115),(R Z6498 u89 89),(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u116 (R Z2676 u115 115) 116),(R Z7562 u119 119),(R u116 (R Z2676 u115 115) 116),(R u116 (R Z2676 u115 115) 116)⟩⟩,⟨⟨(R u65 Z233 65),Z4512,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u85 Z1128 85),Z5704,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨Z1975,(R Z6727 u119 119),Z1975,Z1975⟩,⟨Z2975,(R (R Z7800 u41 41) u105 105),Z2975,Z2975⟩⟩,⟨⟨Z377,Z4984,Z377,Z377⟩,⟨Z1395,(R (R Z6002 u41 41) u105 105),Z1395,Z1395⟩,⟨Z2240,(R (R Z7019 u41 41) u105 105),Z2240,Z2240⟩,Z3156⟩,⟨⟨Z634,Z5140,Z634,Z634⟩,⟨(R u32 Z1577 32),Z6254,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2428 112),(R (R Z7363 u41 41) u105 105),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3399⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3813,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z934 u81 81),Z5498,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u116 Z1858 116),(R (R Z6544 u41 41) u105 105),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R (R Z2756 u50 50) u53 53),(R (R Z7616 u41 41) u105 105),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨(R Z270 u2 2),Z4763,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨(R Z1199 u119 119),Z5788,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z2021,(R Z6829 u89 89),Z2021,Z2021⟩,Z2998⟩,⟨⟨(R u10 (R (R Z480 u2 2) u9 9) 10),Z5037,(R u10 (R (R Z480 u2 2) u9 9) 10),(R u10 (R (R Z480 u2 2) u9 9) 10)⟩,⟨(R u32 Z1431 32),Z6048,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2285 112),Z7085,(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3208⟩,⟨⟨Z663,Z5183,Z663,Z663⟩,⟨(R u32 Z1629 32),Z6310,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2468 48),(R (R Z7416 u41 41) u105 105),(R u48 Z2468 48),(R u48 Z2468 48)⟩,Z3452⟩⟩,⟨⟨⟨Z158,Z3858,Z158,Z158⟩,⟨Z1017,Z5571,Z1017,Z1017⟩,⟨Z1919,Z6612,Z1919,Z1919⟩,⟨Z2781,(R (R (R (R Z7714 u41 41) u89 89) u105 105) u119 119),Z2781,Z2781⟩⟩,⟨⟨Z296,Z4861,Z296,Z296⟩,⟨(R u96 Z1247 96),Z5837,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2061 112),(R (R Z6867 u41 41) u105 105),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3038⟩,⟨⟨Z539,Z5066,Z539,Z539⟩,⟨Z1482,Z6094,Z1482,Z1482⟩,⟨(R Z2342 u105 105),Z7135,(R Z2342 u105 105),(R Z2342 u105 105)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨(R Z718 u74 74),Z5236,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u96 Z1654 96),Z6364,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2487 112),(R (R Z7469 u41 41) u105 105),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3531⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3876,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨(R u85 Z1083 85),Z5624,(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨Z1951,(R (R Z6648 u41 41) u105 105),Z1951,Z1951⟩,⟨Z2864,(R (R Z7751 u41 41) u105 105),Z2864,Z2864⟩⟩,⟨⟨Z323,Z4926,Z323,Z323⟩,⟨(R Z1355 u89 89),Z5879,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R Z2183 u105 105),(R (R Z6952 u41 41) u105 105),(R Z2183 u105 105),(R Z2183 u105 105)⟩,Z3108⟩,⟨⟨(R u10 Z568 10),Z5105,(R u10 Z568 10),(R u10 Z568 10)⟩,⟨(R u32 Z1533 32),(R (R Z6144 u41 41) u105 105),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2375 112),Z7310,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3335⟩,⟨⟨Z761,Z5265,Z761,Z761⟩,⟨Z1753,Z6414,Z1753,Z1753⟩,⟨(R u113 Z2558 113),Z7522,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3672,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5368,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R Z1843 u52 52),(R Z6514 u89 89),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u113 Z2712 113),(R (R Z7584 u89 89) u119 119),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z247,Z4732,Z247,Z247⟩,⟨Z1133,Z5720,Z1133,Z1133⟩,⟨Z1989,Z6769,Z1989,Z1989⟩,⟨Z2983,(R (R (R Z7823 u41 41) u105 105) u119 119),Z2983,Z2983⟩⟩,⟨⟨Z382,Z4989,Z382,Z382⟩,⟨(R Z1407 u89 89),(R Z6014 u119 119),(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨(R u48 Z2254 48),Z7028,(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3175⟩,⟨⟨(R Z643 u9 9),Z5144,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u96 Z1599 96),Z6274,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2432 112),(R (R Z7378 u41 41) u105 105),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3420⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3825,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u51 Z956 51),Z5508,(R u51 Z956 51),(R u51 Z956 51)⟩,⟨Z1871,Z6560,Z1871,Z1871⟩,⟨Z2764,(R Z7688 u89 89),Z2764,Z2764⟩⟩,⟨⟨Z282,Z4775,Z282,Z282⟩,⟨(R u32 Z1218 32),Z5807,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R Z2027 u119 119),Z6843,(R Z2027 u119 119),(R Z2027 u119 119)⟩,Z3006⟩,⟨⟨Z512,Z5046,Z512,Z512⟩,⟨(R u96 Z1445 96),Z6062,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2304,(R (R Z7100 u41 41) u105 105),Z2304,Z2304⟩,Z3228⟩,⟨⟨Z668,Z5189,Z668,Z668⟩,⟨(R u32 Z1642 32),Z6320,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2474 112),(R (R (R Z7437 u41 41) u89 89) u105 105),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3465⟩⟩,⟨⟨⟨(R Z162 u2 2),Z3862,(R Z162 u2 2),(R Z162 u2 2)⟩,⟨(R u116 Z1022 116),Z5579,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1924,Z6622,Z1924,Z1924⟩,⟨Z2785,(R Z7724 u89 89),Z2785,Z2785⟩⟩,⟨⟨Z300,Z4897,Z300,Z300⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5858,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2070 112),Z6886,(R u112 Z2070 112),(R u112 Z2070 112)⟩,(R Z3047 u115 115)⟩,⟨⟨Z545,Z5070,Z545,Z545⟩,⟨(R u85 Z1501 85),Z6112,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R Z2346 u105 105),Z7143,(R Z2346 u105 105),(R Z2346 u105 105)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z724,Z5242,Z724,Z724⟩,⟨(R u96 Z1658 96),(R (R Z6374 u41 41) u105 105),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u113 Z2515 113),(R Z7483 u119 119),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3555⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3880,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u85 (R Z1094 u81 81) 85),Z5636,(R u85 (R Z1094 u81 81) 85),(R u85 (R Z1094 u81 81) 85)⟩,⟨Z1956,Z6680,Z1956,Z1956⟩,⟨(R u116 Z2879 116),(R (R Z7769 u41 41) u105 105),(R u116 Z2879 116),(R u116 Z2879 116)⟩⟩,⟨⟨Z340,Z4939,Z340,Z340⟩,⟨(R Z1359 u74 74),Z5954,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R (R Z2187 u74 74) u105 105),(R Z6982 u89 89),(R (R Z2187 u74 74) u105 105),(R (R Z2187 u74 74) u105 105)⟩,(R (R Z3130 u53 53) u57 57)⟩,⟨⟨(R Z612 u74 74),Z5117,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u96 Z1547 96),(R Z6156 u119 119),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2385 112),(R Z7316 u119 119),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3352⟩,⟨⟨Z773,Z5280,Z773,Z773⟩,⟨Z1759,(R (R Z6423 u41 41) u105 105),Z1759,Z1759⟩,⟨(R u51 (R u49 Z2589 49) 51),Z7529,(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u81 81),Z3758,(R (R (R u65 Z34 65) u67 67) u81 81),(R (R (R u65 Z34 65) u67 67) u81 81)⟩,⟨Z922,Z5389,Z922,Z922⟩,⟨(R u116 Z1847 116),(R Z6524 u89 89),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u113 (R u85 Z2725 85) 113),(R (R Z7598 u41 41) u105 105),(R u113 (R u85 Z2725 85) 113),(R u113 (R u85 Z2725 85) 113)⟩⟩,⟨⟨Z256,Z4739,Z256,Z256⟩,⟨Z1148,Z5743,Z1148,Z1148⟩,⟨Z1996,Z6784,Z1996,Z1996⟩,⟨Z2989,(R (R (R Z7827 u41 41) u105 105) u119 119),Z2989,Z2989⟩⟩,⟨⟨Z404,Z4996,Z404,Z404⟩,⟨Z1411,Z6024,Z1411,Z1411⟩,⟨(R u48 Z2261 48),(R (R Z7061 u41 41) u105 105),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3181⟩,⟨⟨Z648,Z5152,Z648,Z648⟩,⟨(R u96 Z1603 96),Z6284,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2436 112),(R (R Z7382 u41 41) u105 105),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3434⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3829,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5520,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R (R Z1896 u33 33) u53 53),Z6570,(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨Z2771,(R Z7694 u89 89),Z2771,Z2771⟩⟩,⟨⟨Z287,Z4790,Z287,Z287⟩,⟨(R u96 Z1232 96),Z5812,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2039 48),(R (R Z6849 u41 41) u105 105),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3018⟩,⟨⟨Z520,Z5057,Z520,Z520⟩,⟨(R u96 Z1456 96),Z6072,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2315,(R (R (R Z7121 u41 41) u89 89) u105 105),Z2315,Z2315⟩,(R Z3258 u119 119)⟩,⟨⟨(R u10 Z676 10),Z5197,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u96 Z1646 96),Z6332,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2478 112),(R (R Z7446 u41 41) u105 105),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3495⟩⟩,⟨⟨⟨Z181,Z3868,Z181,Z181⟩,⟨(R u116 Z1028 116),Z5586,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1931,(R (R Z6635 u41 41) u105 105),Z1931,Z1931⟩,⟨Z2795,(R (R Z7734 u41 41) u105 105),Z2795,Z2795⟩⟩,⟨⟨Z307,Z4906,Z307,Z307⟩,⟨Z1316,Z5865,Z1316,Z1316⟩,⟨(R u112 Z2076 112),Z6922,(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3075⟩,⟨⟨Z554,Z5077,Z554,Z554⟩,⟨(R Z1515 u89 89),(R Z6126 u89 89),(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u48 Z2350 48),(R (R Z7155 u41 41) u105 105),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3321⟩,⟨⟨Z738,Z5257,Z738,Z738⟩,⟨Z1712,(R Z6386 u119 119),Z1712,Z1712⟩,⟨(R u116 (R u113 Z2550 113) 116),Z7491,(R u116 (R u113 Z2550 113) 116),(R u116 (R u113 Z2550 113) 116)⟩,Z3561⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4124,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1114,Z5652,Z1114,Z1114⟩,⟨Z1960,(R Z6692 u119 119),Z1960,Z1960⟩,⟨(R u113 Z2930 113),(R (R Z7779 u41 41) u105 105),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R Z348 u67 67),Z4953,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨Z1372,Z5970,Z1372,Z1372⟩,⟨Z2223,Z7001,Z2223,Z2223⟩,Z3137⟩,⟨⟨(R Z617 u74 74),Z5126,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1557 96),Z6166,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2389 112),Z7327,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3380⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5298,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1763,(R Z6434 u119 119),Z1763,Z1763⟩,⟨(R u116 Z2668 116),Z7541,(R u116 Z2668 116),(R u116 Z2668 116)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3762,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z930 u81 81),Z5453,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u116 Z1852 116),Z6536,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨Z2749,Z7607,Z2749,Z2749⟩⟩,⟨⟨Z263,Z4746,Z263,Z263⟩,⟨(R u85 Z1185 85),Z5749,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨Z2010,Z6798,Z2010,Z2010⟩,⟨Z2994,(R (R Z7831 u41 41) u105 105),Z2994,Z2994⟩⟩,⟨⟨(R u10 Z471 10),Z5021,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R u32 Z1420 32),Z6040,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u112 Z2275 112),Z7073,(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3191⟩,⟨⟨Z654,Z5167,Z654,Z654⟩,⟨(R u96 Z1607 96),Z6294,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2461 48),Z7403,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3443⟩⟩,⟨⟨⟨Z147,Z3842,Z147,Z147⟩,⟨Z992,Z5529,Z992,Z992⟩,⟨Z1901,(R Z6586 u119 119),Z1901,Z1901⟩,⟨Z2777,(R (R Z7701 u89 89) u119 119),Z2777,Z2777⟩⟩,⟨⟨Z292,Z4831,Z292,Z292⟩,⟨(R u96 Z1241 96),Z5819,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2047 48),(R Z6859 u119 119),(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3031⟩,⟨⟨(R Z533 u9 9),Z5062,(R Z533 u9 9),(R Z533 u9 9)⟩,⟨Z1466,Z6084,Z1466,Z1466⟩,⟨Z2335,Z7128,Z2335,Z2335⟩,(R Z3262 u119 119)⟩,⟨⟨Z680,Z5217,Z680,Z680⟩,⟨(R u96 Z1650 96),Z6350,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2482 112),Z7458,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3514⟩⟩,⟨⟨⟨Z186,Z3872,Z186,Z186⟩,⟨(R u85 Z1070 85),Z5601,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1943,(R (R Z6642 u41 41) u105 105),Z1943,Z1943⟩,⟨(R u51 Z2805 51),(R Z7744 u119 119),(R u51 Z2805 51),(R u51 Z2805 51)⟩⟩,⟨⟨Z314,Z4916,Z314,Z314⟩,⟨Z1329,Z5871,Z1329,Z1329⟩,⟨(R u10 Z2155 10),Z6937,(R u10 Z2155 10),(R u10 Z2155 10)⟩,(R u116 Z3086 116)⟩,⟨⟨(R Z563 u67 67),Z5091,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u32 Z1522 32),Z6138,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2361 48),Z7164,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3327⟩,⟨⟨Z746,Z5261,Z746,Z746⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z6396,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u113 Z2554 113),Z7498,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3613⟩⟩,⟨⟨⟨(R u85 (R u65 Z226 65) 85),Z4212,(R u85 (R u65 Z226 65) 85),(R u85 (R u65 Z226 65) 85)⟩,⟨(R u85 Z1124 85),Z5686,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z1971,Z6710,Z1971,Z1971⟩,⟨Z2959,(R Z7792 u119 119),Z2959,Z2959⟩⟩,⟨⟨Z354,Z4970,Z354,Z354⟩,⟨Z1380,Z5990,Z1380,Z1380⟩,⟨Z2235,(R (R Z7009 u41 41) u105 105),Z2235,Z2235⟩,Z3152⟩,⟨⟨Z622,Z5133,Z622,Z622⟩,⟨(R u32 Z1573 32),Z6242,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2405 48),(R (R Z7349 u89 89) u119 119),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3393⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5306,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1796,Z6444,Z1796,Z1796⟩,⟨(R u116 Z2672 116),(R (R (R Z7548 u41 41) u105 105) u119 119),(R u116 Z2672 116),(R u116 Z2672 116)⟩,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33),Z3666,(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33)⟩,⟨Z894,Z5353,Z894,Z894⟩,⟨Z1818,(R Z6502 u89 89),Z1818,Z1818⟩,⟨(R u116 (R Z2677 u115 115) 116),(R Z7578 u89 89),(R u116 (R Z2677 u115 115) 116),(R u116 (R Z2677 u115 115) 116)⟩⟩,⟨⟨(R u85 (R u65 Z237 65) 85),Z4536,(R u85 (R u65 Z237 65) 85),(R u85 (R u65 Z237 65) 85)⟩,⟨(R u85 Z1129 85),Z5706,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z1976,Z6738,Z1976,Z1976⟩,⟨Z2978,(R (R Z7801 u41 41) u105 105),Z2978,Z2978⟩⟩,⟨⟨Z378,Z4985,Z378,Z378⟩,⟨Z1403,(R (R Z6004 u41 41) u105 105),Z1403,Z1403⟩,⟨(R u48 Z2248 48),(R (R Z7020 u41 41) u105 105),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3157⟩,⟨⟨Z638,Z5141,Z638,Z638⟩,⟨(R u32 Z1578 32),Z6258,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2429 112),(R Z7366 u119 119),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3412⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3816,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z936,Z5501,Z936,Z936⟩,⟨(R u116 Z1860 116),Z6552,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R (R Z2757 u50 50) u53 53),(R (R Z7617 u41 41) u105 105),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨(R Z272 u2 2),Z4767,(R Z272 u2 2),(R Z272 u2 2)⟩,⟨(R u32 Z1209 32),Z5792,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R Z2024 u119 119),(R (R (R Z6832 u41 41) u89 89) u105 105),(R Z2024 u119 119),(R Z2024 u119 119)⟩,Z2999⟩,⟨⟨(R u10 (R (R Z481 u2 2) u9 9) 10),Z5038,(R u10 (R (R Z481 u2 2) u9 9) 10),(R u10 (R (R Z481 u2 2) u9 9) 10)⟩,⟨(R u32 Z1432 32),Z6050,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2286 112),Z7087,(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3210⟩,⟨⟨Z665,Z5184,Z665,Z665⟩,⟨(R u32 Z1632 32),Z6312,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2471 48),Z7418,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3454⟩⟩,⟨⟨⟨Z159,Z3859,Z159,Z159⟩,⟨Z1018,Z5574,Z1018,Z1018⟩,⟨Z1920,(R Z6614 u119 119),Z1920,Z1920⟩,⟨Z2782,(R (R (R Z7715 u41 41) u89 89) u105 105),Z2782,Z2782⟩⟩,⟨⟨Z297,Z4863,Z297,Z297⟩,⟨Z1255,Z5849,Z1255,Z1255⟩,⟨(R u112 Z2064 112),(R (R Z6868 u41 41) u105 105),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3041⟩,⟨⟨Z541,Z5067,Z541,Z541⟩,⟨Z1485,Z6098,Z1485,Z1485⟩,⟨(R Z2343 u105 105),Z7137,(R Z2343 u105 105),(R Z2343 u105 105)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R Z720 u74 74),Z5237,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u96 Z1655 96),Z6366,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u113 Z2507 113),(R (R (R Z7470 u41 41) u105 105) u119 119),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3533⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3877,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R u85 (R Z1089 u81 81) 85),Z5633,(R u85 (R Z1089 u81 81) 85),(R u85 (R Z1089 u81 81) 85)⟩,⟨Z1953,(R (R Z6650 u41 41) u105 105),Z1953,Z1953⟩,⟨(R Z2865 u52 52),(R (R Z7752 u41 41) u105 105),(R Z2865 u52 52),(R Z2865 u52 52)⟩⟩,⟨⟨Z326,Z4928,Z326,Z326⟩,⟨(R (R Z1356 u74 74) u89 89),Z5934,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R (R Z2184 u74 74) u105 105),(R (R Z6964 u41 41) u105 105),(R (R Z2184 u74 74) u105 105),(R (R Z2184 u74 74) u105 105)⟩,Z3109⟩,⟨⟨(R u10 Z569 10),Z5110,(R u10 Z569 10),(R u10 Z569 10)⟩,⟨(R u32 Z1534 32),Z6150,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2376 112),Z7312,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3337⟩,⟨⟨Z763,Z5266,Z763,Z763⟩,⟨Z1755,Z6418,Z1755,Z1755⟩,⟨(R u51 (R u49 Z2586 49) 51),(R (R Z7524 u41 41) u105 105),(R u51 (R u49 Z2586 49) 51),(R u51 (R u49 Z2586 49) 51)⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3675,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5375,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R Z1844 u52 52),(R Z6516 u89 89),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u113 Z2713 113),(R (R Z7590 u41 41) u105 105),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z249,Z4733,Z249,Z249⟩,⟨Z1138,Z5723,Z1138,Z1138⟩,⟨Z1990,(R (R Z6772 u41 41) u105 105),Z1990,Z1990⟩,⟨Z2984,(R (R Z7824 u41 41) u105 105),Z2984,Z2984⟩⟩,⟨⟨Z392,Z4990,Z392,Z392⟩,⟨(R Z1408 u89 89),Z6018,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u48 Z2255 48),(R Z7031 u119 119),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3176⟩,⟨⟨(R Z644 u9 9),Z5145,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u96 Z1600 96),Z6276,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2433 112),(R (R (R Z7379 u41 41) u105 105) u119 119),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3424⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3826,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z957 u17 17),Z5511,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R (R Z1892 u33 33) u53 53),Z6564,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨Z2768,(R Z7689 u89 89),Z2768,Z2768⟩⟩,⟨⟨Z283,Z4776,Z283,Z283⟩,⟨(R u32 Z1219 32),Z5809,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R Z2028 u119 119),Z6845,(R Z2028 u119 119),(R Z2028 u119 119)⟩,(R u51 Z3008 51)⟩,⟨⟨Z517,Z5053,Z517,Z517⟩,⟨(R u96 Z1446 96),Z6064,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2305,(R Z7118 u89 89),Z2305,Z2305⟩,Z3234⟩,⟨⟨Z669,Z5191,Z669,Z669⟩,⟨(R u96 Z1643 96),(R (R Z6322 u41 41) u105 105),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2475 112),(R (R Z7440 u89 89) u119 119),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3488⟩⟩,⟨⟨⟨(R Z163 u2 2),Z3863,(R Z163 u2 2),(R Z163 u2 2)⟩,⟨Z1023,Z5582,Z1023,Z1023⟩,⟨Z1925,Z6624,Z1925,Z1925⟩,⟨Z2786,(R (R Z7727 u89 89) u119 119),Z2786,Z2786⟩⟩,⟨⟨Z302,Z4900,Z302,Z302⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5859,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2071 112),Z6892,(R u112 Z2071 112),(R u112 Z2071 112)⟩,(R Z3049 u115 115)⟩,⟨⟨Z548,Z5071,Z548,Z548⟩,⟨(R u85 Z1506 85),Z6114,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨(R Z2347 u105 105),(R (R Z7145 u41 41) u105 105),(R Z2347 u105 105),(R Z2347 u105 105)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z735,Z5247,Z735,Z735⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6376 u41 41) u105 105),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2516 113),(R Z7484 u119 119),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3557⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3881,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1095,Z5638,Z1095,Z1095⟩,⟨Z1957,Z6684,Z1957,Z1957⟩,⟨(R Z2890 u119 119),(R Z7772 u119 119),(R Z2890 u119 119),(R Z2890 u119 119)⟩⟩,⟨⟨Z342,Z4940,Z342,Z342⟩,⟨Z1360,Z5956,Z1360,Z1360⟩,⟨(R Z2188 u74 74),(R (R (R Z6985 u41 41) u89 89) u105 105),(R Z2188 u74 74),(R Z2188 u74 74)⟩,(R (R Z3131 u53 53) u57 57)⟩,⟨⟨(R Z613 u74 74),Z5120,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u96 Z1548 96),Z6158,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2386 112),Z7322,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3372⟩,⟨⟨Z774,Z5284,Z774,Z774⟩,⟨Z1760,(R (R Z6424 u41 41) u105 105),Z1760,Z1760⟩,⟨(R u51 (R u49 Z2590 49) 51),(R (R Z7532 u41 41) u105 105),(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3759,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z923,Z5414,Z923,Z923⟩,⟨Z1848,(R Z6528 u89 89),Z1848,Z1848⟩,⟨(R u113 (R u85 Z2726 85) 113),(R Z7601 u119 119),(R u113 (R u85 Z2726 85) 113),(R u113 (R u85 Z2726 85) 113)⟩⟩,⟨⟨Z257,Z4741,Z257,Z257⟩,⟨Z1167,Z5744,Z1167,Z1167⟩,⟨Z1997,(R (R Z6786 u41 41) u105 105),Z1997,Z1997⟩,⟨Z2990,(R (R (R Z7828 u41 41) u105 105) u119 119),Z2990,Z2990⟩⟩,⟨⟨Z405,Z5001,Z405,Z405⟩,⟨(R Z1412 u89 89),Z6026,(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨(R u112 Z2269 112),Z7065,(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3182⟩,⟨⟨Z650,Z5156,Z650,Z650⟩,⟨(R u96 Z1604 96),Z6288,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2437 112),Z7398,(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3436⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3830,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5524,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R (R Z1897 u33 33) u53 53),(R (R Z6574 u41 41) u105 105),(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨Z2774,(R Z7695 u89 89),Z2774,Z2774⟩⟩,⟨⟨Z288,Z4814,Z288,Z288⟩,⟨(R u96 Z1235 96),Z5813,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2041 48),(R Z6852 u119 119),(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3026⟩,⟨⟨Z522,Z5058,Z522,Z522⟩,⟨(R u96 Z1457 96),(R (R Z6074 u41 41) u105 105),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2329,(R (R Z7124 u89 89) u119 119),Z2329,Z2329⟩,(R Z3259 u119 119)⟩,⟨⟨(R u10 Z677 10),Z5203,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R u96 Z1647 96),Z6338,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2479 112),(R Z7449 u119 119),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3496⟩⟩,⟨⟨⟨Z182,Z3869,Z182,Z182⟩,⟨(R u116 Z1030 116),Z5591,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1934,(R (R Z6636 u41 41) u105 105),Z1934,Z1934⟩,⟨Z2796,(R Z7737 u119 119),Z2796,Z2796⟩⟩,⟨⟨Z308,Z4910,Z308,Z308⟩,⟨(R u10 Z1317 10),Z5868,(R u10 Z1317 10),(R u10 Z1317 10)⟩,⟨Z2136,(R (R Z6925 u41 41) u105 105),Z2136,Z2136⟩,(R Z3077 u52 52)⟩,⟨⟨Z557,Z5078,Z557,Z557⟩,⟨Z1519,Z6130,Z1519,Z1519⟩,⟨(R u48 Z2351 48),(R (R Z7156 u41 41) u105 105),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3323⟩,⟨⟨Z739,Z5258,Z739,Z739⟩,⟨Z1723,(R Z6388 u119 119),Z1723,Z1723⟩,⟨(R u116 (R u113 Z2551 113) 116),Z7493,(R u116 (R u113 Z2551 113) 116),(R u116 (R u113 Z2551 113) 116)⟩,Z3564⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4148,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R Z1119 u21 21),Z5658,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z1963,(R Z6694 u119 119),Z1963,Z1963⟩,⟨(R (R Z2942 u89 89) u105 105),(R (R Z7780 u41 41) u105 105),(R (R Z2942 u89 89) u105 105),(R (R Z2942 u89 89) u105 105)⟩⟩,⟨⟨(R Z349 u67 67),Z4957,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨Z1374,Z5974,Z1374,Z1374⟩,⟨Z2224,(R (R Z7002 u41 41) u105 105),Z2224,Z2224⟩,Z3138⟩,⟨⟨Z618,Z5127,Z618,Z618⟩,⟨(R u96 Z1558 96),Z6234,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2390 112),(R Z7328 u119 119),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3384⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5303,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1765,Z6438,Z1765,Z1765⟩,⟨(R u116 Z2669 116),(R Z7542 u119 119),(R u116 Z2669 116),(R u116 Z2669 116)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3763,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z931 u81 81),Z5459,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1853,(R (R Z6541 u41 41) u105 105),Z1853,Z1853⟩,⟨Z2750,(R (R Z7613 u41 41) u105 105),Z2750,Z2750⟩⟩,⟨⟨Z267,Z4751,Z267,Z267⟩,⟨(R u85 Z1186 85),Z5752,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z2014,(R (R Z6799 u41 41) u105 105),Z2014,Z2014⟩,⟨Z2995,(R (R Z7832 u41 41) u105 105),Z2995,Z2995⟩⟩,⟨⟨(R u10 Z472 10),Z5024,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R u32 Z1425 32),Z6042,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 Z2279 112),(R (R Z7075 u41 41) u105 105),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3205⟩,⟨⟨Z657,Z5173,Z657,Z657⟩,⟨(R u96 Z1608 96),Z6296,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2462 48),(R (R Z7404 u41 41) u105 105),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3445⟩⟩,⟨⟨⟨Z148,Z3847,Z148,Z148⟩,⟨(R Z1014 u52 52),Z5537,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1906,Z6594,Z1906,Z1906⟩,⟨Z2778,(R (R (R Z7705 u41 41) u89 89) u105 105),Z2778,Z2778⟩⟩,⟨⟨Z293,Z4839,Z293,Z293⟩,⟨(R u96 Z1242 96),Z5832,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2048 48),(R (R Z6864 u41 41) u105 105),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3032⟩,⟨⟨(R Z534 u9 9),Z5063,(R Z534 u9 9),(R Z534 u9 9)⟩,⟨Z1476,(R Z6086 u119 119),Z1476,Z1476⟩,⟨Z2336,(R (R Z7130 u41 41) u105 105),Z2336,Z2336⟩,Z3264⟩,⟨⟨Z695,Z5223,Z695,Z695⟩,⟨(R u96 Z1651 96),Z6352,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2483 112),Z7459,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3515⟩⟩,⟨⟨⟨Z187,Z3873,Z187,Z187⟩,⟨(R u85 Z1071 85),Z5603,(R u85 Z1071 85),(R u85 Z1071 85)⟩,⟨Z1946,(R (R Z6643 u41 41) u105 105),Z1946,Z1946⟩,⟨(R Z2811 u53 53),Z7746,(R Z2811 u53 53),(R Z2811 u53 53)⟩⟩,⟨⟨Z316,Z4920,Z316,Z316⟩,⟨Z1348,Z5872,Z1348,Z1348⟩,⟨(R u10 Z2156 10),(R (R Z6939 u41 41) u105 105),(R u10 Z2156 10),(R u10 Z2156 10)⟩,(R u116 Z3092 116)⟩,⟨⟨(R Z564 u67 67),Z5097,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u32 Z1523 32),(R (R Z6141 u41 41) u105 105),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2362 48),(R Z7168 u119 119),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3328⟩,⟨⟨Z747,Z5262,Z747,Z747⟩,⟨Z1749,(R Z6408 u89 89),Z1749,Z1749⟩,⟨(R u113 Z2555 113),Z7499,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4236,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u85 Z1125 85),Z5687,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨Z1972,Z6721,Z1972,Z1972⟩,⟨Z2962,Z7794,Z2962,Z2962⟩⟩,⟨⟨Z356,Z4973,Z356,Z356⟩,⟨Z1384,Z5992,Z1384,Z1384⟩,⟨(R Z2236 u105 105),(R Z7012 u119 119),(R Z2236 u105 105),(R Z2236 u105 105)⟩,Z3153⟩,⟨⟨Z628,Z5137,Z628,Z628⟩,⟨(R u32 Z1574 32),Z6244,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2407 48),Z7354,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3394⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5309,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R Z1812 u115 115),Z6448,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u116 Z2673 116),(R (R Z7549 u41 41) u105 105),(R u116 Z2673 116),(R u116 Z2673 116)⟩,Z3660⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3668,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z904 u2 2) u17 17),Z5357,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨Z1820,(R (R (R Z6506 u41 41) u89 89) u105 105),Z1820,Z1820⟩,⟨(R u116 (R Z2678 u115 115) 116),(R Z7580 u89 89),(R u116 (R Z2678 u115 115) 116),(R u116 (R Z2678 u115 115) 116)⟩⟩,⟨⟨(R u65 Z238 65),Z4620,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u85 Z1130 85),Z5707,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨Z1977,(R (R Z6741 u41 41) u105 105),Z1977,Z1977⟩,⟨Z2979,(R (R Z7802 u41 41) u105 105),Z2979,Z2979⟩⟩,⟨⟨Z379,Z4986,Z379,Z379⟩,⟨Z1404,Z6010,Z1404,Z1404⟩,⟨(R u48 Z2249 48),(R (R Z7021 u41 41) u105 105),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3158⟩,⟨⟨(R Z639 u9 9),Z5142,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u32 Z1580 32),(R (R Z6266 u41 41) u105 105),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2430 112),Z7367,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3417⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3817,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u51 Z945 51),Z5505,(R u51 Z945 51),(R u51 Z945 51)⟩,⟨(R u116 Z1864 116),(R Z6554 u119 119),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z7623 u119 119),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨Z276,Z4769,Z276,Z276⟩,⟨(R u32 Z1215 32),Z5803,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2025,Z6839,Z2025,Z2025⟩,(R u51 Z3004 51)⟩,⟨⟨(R u10 (R (R Z483 u2 2) u9 9) 10),Z5040,(R u10 (R (R Z483 u2 2) u9 9) 10),(R u10 (R (R Z483 u2 2) u9 9) 10)⟩,⟨(R u96 Z1440 96),Z6052,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2287 112),(R (R Z7088 u41 41) u105 105),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3211⟩,⟨⟨Z666,Z5185,Z666,Z666⟩,⟨(R u32 Z1633 32),Z6314,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2472 112),Z7420,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3460⟩⟩,⟨⟨⟨Z160,Z3860,Z160,Z160⟩,⟨(R u116 Z1019 116),Z5576,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1922,(R Z6616 u119 119),Z1922,Z1922⟩,⟨Z2783,(R (R (R Z7716 u41 41) u89 89) u105 105),Z2783,Z2783⟩⟩,⟨⟨Z298,Z4871,Z298,Z298⟩,⟨(R (R Z1275 u9 9) u17 17),Z5851,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R u112 Z2065 112),Z6875,(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3044⟩,⟨⟨Z542,Z5068,Z542,Z542⟩,⟨(R Z1490 u21 21),Z6106,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R Z2344 u105 105),(R (R Z7138 u41 41) u105 105),(R Z2344 u105 105),(R Z2344 u105 105)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z721,Z5240,Z721,Z721⟩,⟨(R u96 Z1656 96),Z6370,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u113 Z2508 113),(R (R Z7471 u41 41) u105 105),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3534⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3878,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u85 (R Z1091 u81 81) 85),Z5634,(R u85 (R Z1091 u81 81) 85),(R u85 (R Z1091 u81 81) 85)⟩,⟨Z1954,(R (R Z6652 u41 41) u105 105),Z1954,Z1954⟩,⟨(R Z2866 u52 52),(R (R Z7753 u41 41) u105 105),(R Z2866 u52 52),(R Z2866 u52 52)⟩⟩,⟨⟨Z329,Z4930,Z329,Z329⟩,⟨(R (R Z1357 u74 74) u89 89),Z5943,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨(R (R Z2185 u74 74) u105 105),(R Z6967 u119 119),(R (R Z2185 u74 74) u105 105),(R (R Z2185 u74 74) u105 105)⟩,Z3115⟩,⟨⟨Z590,Z5115,Z590,Z590⟩,⟨(R u32 Z1535 32),Z6152,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2377 112),(R (R Z7313 u41 41) u105 105),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3339⟩,⟨⟨Z764,Z5267,Z764,Z764⟩,⟨Z1756,Z6420,Z1756,Z1756⟩,⟨(R u51 (R u49 Z2587 49) 51),(R Z7527 u119 119),(R u51 (R u49 Z2587 49) 51),(R u51 (R u49 Z2587 49) 51)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3677,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5385,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1845,(R (R Z6518 u89 89) u119 119),Z1845,Z1845⟩,⟨(R u113 (R u85 Z2714 85) 113),(R Z7593 u119 119),(R u113 (R u85 Z2714 85) 113),(R u113 (R u85 Z2714 85) 113)⟩⟩,⟨⟨Z250,Z4734,Z250,Z250⟩,⟨Z1140,Z5724,Z1140,Z1140⟩,⟨Z1992,Z6779,Z1992,Z1992⟩,⟨Z2985,(R (R Z7825 u41 41) u105 105),Z2985,Z2985⟩⟩,⟨⟨Z400,Z4992,Z400,Z400⟩,⟨(R Z1409 u89 89),Z6020,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨(R u48 Z2259 48),(R Z7032 u119 119),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3179⟩,⟨⟨Z645,Z5146,Z645,Z645⟩,⟨(R u96 Z1601 96),(R Z6278 u119 119),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2434 112),(R (R Z7380 u41 41) u105 105),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3427⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3827,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z967,Z5516,Z967,Z967⟩,⟨(R Z1893 u33 33),Z6566,(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨Z2769,(R (R (R Z7690 u41 41) u89 89) u105 105),Z2769,Z2769⟩⟩,⟨⟨Z284,Z4779,Z284,Z284⟩,⟨(R u32 Z1221 32),Z5810,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R Z2029 u119 119),Z6846,(R Z2029 u119 119),(R Z2029 u119 119)⟩,Z3009⟩,⟨⟨Z518,Z5055,Z518,Z518⟩,⟨(R u96 Z1450 96),Z6066,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2309,(R Z7119 u89 89),Z2309,Z2309⟩,Z3236⟩,⟨⟨Z670,Z5192,Z670,Z670⟩,⟨(R u96 Z1644 96),(R (R Z6324 u41 41) u105 105),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2476 112),(R Z7442 u89 89),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3491⟩⟩,⟨⟨⟨Z179,Z3864,Z179,Z179⟩,⟨(R u116 Z1024 116),Z5583,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨Z1929,Z6626,Z1929,Z1929⟩,⟨(R u51 Z2792 51),(R (R Z7728 u89 89) u119 119),(R u51 Z2792 51),(R u51 Z2792 51)⟩⟩,⟨⟨Z303,Z4903,Z303,Z303⟩,⟨Z1307,Z5861,Z1307,Z1307⟩,⟨(R u112 Z2073 112),Z6893,(R u112 Z2073 112),(R u112 Z2073 112)⟩,(R Z3050 u115 115)⟩,⟨⟨Z550,Z5072,Z550,Z550⟩,⟨(R u85 Z1507 85),Z6116,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨Z2348,(R (R Z7153 u41 41) u105 105),Z2348,Z2348⟩,Z3317⟩,⟨⟨Z736,Z5249,Z736,Z736⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6382,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u115 115),Z7486,(R (R u113 (R Z2521 u81 81) 113) u115 115),(R (R u113 (R Z2521 u81 81) 113) u115 115)⟩,Z3559⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3885,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1108,Z5644,Z1108,Z1108⟩,⟨Z1958,Z6686,Z1958,Z1958⟩,⟨(R u113 Z2921 113),(R (R Z7777 u41 41) u105 105),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z346,Z4942,Z346,Z346⟩,⟨Z1363,Z5958,Z1363,Z1363⟩,⟨Z2189,Z6992,Z2189,Z2189⟩,Z3132⟩,⟨⟨(R Z614 u74 74),Z5122,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u96 Z1549 96),Z6160,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2387 112),Z7323,(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3375⟩,⟨⟨Z775,Z5287,Z775,Z775⟩,⟨Z1761,Z6430,Z1761,Z1761⟩,⟨(R u51 (R u49 Z2591 49) 51),(R Z7535 u119 119),(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3760,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z926,Z5417,Z926,Z926⟩,⟨(R u116 Z1850 116),(R Z6532 u89 89),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨Z2734,Z7603,Z2734,Z2734⟩⟩,⟨⟨Z261,Z4742,Z261,Z261⟩,⟨(R u85 Z1175 85),Z5745,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z2004,Z6791,Z2004,Z2004⟩,⟨Z2991,(R (R (R Z7829 u41 41) u105 105) u119 119),Z2991,Z2991⟩⟩,⟨⟨(R u65 Z443 65),Z5007,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u32 Z1418 32),Z6030,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u112 Z2273 112),Z7068,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3184⟩,⟨⟨Z651,Z5160,Z651,Z651⟩,⟨(R u96 Z1605 96),Z6290,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2456 48),Z7401,(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3437⟩⟩,⟨⟨⟨Z141,Z3831,Z141,Z141⟩,⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5526,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z1899,(R (R Z6576 u41 41) u105 105),Z1899,Z1899⟩,⟨Z2775,(R Z7697 u89 89),Z2775,Z2775⟩⟩,⟨⟨Z289,Z4826,Z289,Z289⟩,⟨(R u96 Z1236 96),Z5815,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2044 48),(R (R Z6856 u41 41) u105 105),(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3028⟩,⟨⟨Z529,Z5060,Z529,Z529⟩,⟨(R u96 Z1458 96),(R (R Z6076 u41 41) u105 105),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2330,(R Z7125 u89 89),Z2330,Z2330⟩,Z3260⟩,⟨⟨(R u10 Z678 10),Z5211,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R u96 Z1648 96),Z6340,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2480 112),(R (R Z7454 u41 41) u105 105),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3500⟩⟩,⟨⟨⟨Z184,Z3870,Z184,Z184⟩,⟨(R u116 Z1031 116),Z5592,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1936,(R (R (R Z6638 u41 41) u105 105) u119 119),Z1936,Z1936⟩,⟨Z2797,Z7738,Z2797,Z2797⟩⟩,⟨⟨Z309,Z4911,Z309,Z309⟩,⟨(R u10 Z1324 10),Z5869,(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨(R u10 Z2151 10),Z6932,(R u10 Z2151 10),(R u10 Z2151 10)⟩,(R Z3078 u52 52)⟩,⟨⟨(R Z559 u67 67),Z5083,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u32 Z1520 32),Z6132,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2352 48),(R (R Z7157 u41 41) u105 105),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3325⟩,⟨⟨Z740,Z5259,Z740,Z740⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z6390,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u116 (R u113 Z2552 113) 116),(R (R Z7494 u41 41) u105 105),(R u116 (R u113 Z2552 113) 116),(R u116 (R u113 Z2552 113) 116)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4156,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1121,Z5671,Z1121,Z1121⟩,⟨Z1967,(R Z6698 u119 119),Z1967,Z1967⟩,⟨Z2946,(R (R Z7781 u41 41) u105 105),Z2946,Z2946⟩⟩,⟨⟨(R Z352 u67 67),Z4961,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨Z1375,Z5978,Z1375,Z1375⟩,⟨Z2232,(R Z7005 u119 119),Z2232,Z2232⟩,Z3141⟩,⟨⟨Z620,Z5128,Z620,Z620⟩,⟨(R u96 Z1559 96),Z6238,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2402 48),Z7329,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3385⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5304,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u51 Z1771 51),Z6440,(R u51 Z1771 51),(R u51 Z1771 51)⟩,⟨(R u116 Z2670 116),Z7544,(R u116 Z2670 116),(R u116 Z2670 116)⟩,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3764,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z932 u81 81),Z5476,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u116 Z1854 116),(R (R Z6542 u41 41) u105 105),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2754,(R (R (R Z7614 u41 41) u105 105) u119 119),Z2754,Z2754⟩⟩,⟨⟨(R Z268 u2 2),Z4757,(R Z268 u2 2),(R Z268 u2 2)⟩,⟨(R u85 Z1188 85),Z5760,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z2016,(R (R Z6811 u41 41) u105 105),Z2016,Z2016⟩,⟨Z2996,(R Z7843 u119 119),Z2996,Z2996⟩⟩,⟨⟨(R u10 Z475 10),Z5028,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R u32 Z1426 32),Z6044,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2280 112),Z7079,(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3206⟩,⟨⟨Z658,Z5178,Z658,Z658⟩,⟨(R u32 Z1627 32),Z6298,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2466 48),(R Z7407 u119 119),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3446⟩⟩,⟨⟨⟨Z149,Z3849,Z149,Z149⟩,⟨(R Z1015 u52 52),Z5554,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z1911,(R (R Z6602 u41 41) u105 105),Z1911,Z1911⟩,⟨Z2779,(R (R Z7708 u89 89) u119 119),Z2779,Z2779⟩⟩,⟨⟨Z294,Z4848,Z294,Z294⟩,⟨(R u96 Z1244 96),Z5833,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2050 48),(R (R (R Z6865 u41 41) u105 105) u119 119),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3035⟩,⟨⟨(R Z536 u9 9),Z5064,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨Z1478,Z6090,Z1478,Z1478⟩,⟨Z2337,(R Z7133 u119 119),Z2337,Z2337⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z706,Z5229,Z706,Z706⟩,⟨(R u96 Z1652 96),(R Z6358 u89 89),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2484 112),(R (R Z7461 u41 41) u105 105),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3527⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3874,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R u85 Z1076 85),Z5618,(R u85 Z1076 85),(R u85 Z1076 85)⟩,⟨Z1948,(R (R Z6644 u41 41) u105 105),Z1948,Z1948⟩,⟨Z2840,(R (R Z7749 u41 41) u105 105),Z2840,Z2840⟩⟩,⟨⟨Z321,Z4923,Z321,Z321⟩,⟨Z1351,Z5874,Z1351,Z1351⟩,⟨Z2176,Z6949,Z2176,Z2176⟩,Z3101⟩,⟨⟨Z565,Z5100,Z565,Z565⟩,⟨(R u32 Z1531 32),(R (R Z6142 u41 41) u105 105),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2363 48),(R (R Z7300 u41 41) u105 105),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3331⟩,⟨⟨Z748,Z5263,Z748,Z748⟩,⟨Z1750,Z6410,Z1750,Z1750⟩,⟨(R u113 Z2556 113),(R Z7512 u89 89),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4440,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u85 Z1126 85),Z5692,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z1973,Z6722,Z1973,Z1973⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R Z7798 u41 41) u105 105),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z359,Z4979,Z359,Z359⟩,⟨Z1385,Z5994,Z1385,Z1385⟩,⟨(R Z2237 u105 105),(R (R Z7017 u41 41) u105 105),(R Z2237 u105 105),(R Z2237 u105 105)⟩,Z3154⟩,⟨⟨Z632,Z5138,Z632,Z632⟩,⟨(R u32 Z1575 32),(R Z6250 u89 89),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2408 48),(R (R Z7355 u41 41) u105 105),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3395⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5312,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R Z1814 u67 67) u115 115),(R Z6494 u89 89),(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u116 Z2674 116),(R (R Z7550 u41 41) u105 105),(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3670,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z905 u17 17) u50 50),Z5362,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1822,(R (R (R Z6508 u41 41) u89 89) u105 105),Z1822,Z1822⟩,⟨(R u116 (R Z2679 u115 115) 116),(R (R (R Z7581 u41 41) u89 89) u105 105),(R u116 (R Z2679 u115 115) 116),(R u116 (R Z2679 u115 115) 116)⟩⟩,⟨⟨(R u85 (R u65 Z239 65) 85),Z4720,(R u85 (R u65 Z239 65) 85),(R u85 (R u65 Z239 65) 85)⟩,⟨(R u85 Z1131 85),Z5712,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨Z1988,(R Z6744 u119 119),Z1988,Z1988⟩,⟨Z2982,Z7809,Z2982,Z2982⟩⟩,⟨⟨Z380,Z4987,Z380,Z380⟩,⟨Z1406,Z6012,Z1406,Z1406⟩,⟨(R u48 Z2253 48),(R Z7027 u119 119),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3163⟩,⟨⟨(R Z640 u9 9),Z5143,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u32 Z1582 32),(R (R Z6268 u41 41) u105 105),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2431 112),(R (R Z7370 u41 41) u105 105),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3418⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3823,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u51 Z946 51),Z5507,(R u51 Z946 51),(R u51 Z946 51)⟩,⟨Z1866,(R Z6556 u119 119),Z1866,Z1866⟩,⟨Z2763,(R Z7628 u119 119),Z2763,Z2763⟩⟩,⟨⟨Z277,Z4773,Z277,Z277⟩,⟨(R u32 Z1216 32),Z5806,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R Z2026 u119 119),(R (R Z6841 u41 41) u105 105),(R Z2026 u119 119),(R Z2026 u119 119)⟩,Z3005⟩,⟨⟨(R u10 (R (R Z484 u2 2) u9 9) 10),Z5042,(R u10 (R (R Z484 u2 2) u9 9) 10),(R u10 (R (R Z484 u2 2) u9 9) 10)⟩,⟨(R u96 Z1444 96),(R Z6058 u89 89),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2295,(R Z7091 u119 119),Z2295,Z2295⟩,Z3222⟩,⟨⟨Z667,Z5186,Z667,Z667⟩,⟨(R u32 Z1636 32),Z6318,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2473 112),(R Z7435 u89 89),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3462⟩⟩,⟨⟨⟨Z161,Z3861,Z161,Z161⟩,⟨Z1021,Z5577,Z1021,Z1021⟩,⟨Z1923,Z6618,Z1923,Z1923⟩,⟨Z2784,(R (R (R Z7717 u41 41) u89 89) u105 105),Z2784,Z2784⟩⟩,⟨⟨Z299,Z4875,Z299,Z299⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5852,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2067 112),(R Z6878 u119 119),(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R Z3046 u115 115)⟩,⟨⟨Z544,Z5069,Z544,Z544⟩,⟨(R u85 Z1500 85),Z6110,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨Z2345,(R Z7141 u119 119),Z2345,Z2345⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨(R Z723 u74 74),Z5241,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1657 96),Z6372,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u113 Z2509 113),(R (R Z7472 u41 41) u105 105),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3553⟩⟩,⟨⟨⟨Z194,Z3879,Z194,Z194⟩,⟨(R u85 (R Z1093 u81 81) 85),Z5635,(R u85 (R Z1093 u81 81) 85),(R u85 (R Z1093 u81 81) 85)⟩,⟨Z1955,(R Z6676 u119 119),Z1955,Z1955⟩,⟨(R u116 Z2878 116),(R Z7763 u119 119),(R u116 Z2878 116),(R u116 Z2878 116)⟩⟩,⟨⟨Z336,Z4932,Z336,Z336⟩,⟨(R (R Z1358 u74 74) u89 89),Z5951,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨(R (R Z2186 u74 74) u105 105),Z6969,(R (R Z2186 u74 74) u105 105),(R (R Z2186 u74 74) u105 105)⟩,Z3121⟩,⟨⟨Z600,Z5116,Z600,Z600⟩,⟨(R u96 Z1546 96),(R Z6154 u119 119),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2378 112),Z7315,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3341⟩,⟨⟨Z765,Z5272,Z765,Z765⟩,⟨Z1757,(R (R Z6422 u41 41) u105 105),Z1757,Z1757⟩,⟨(R u51 (R u49 Z2588 49) 51),Z7528,(R u51 (R u49 Z2588 49) 51),(R u51 (R u49 Z2588 49) 51)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3756,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z920,Z5386,Z920,Z920⟩,⟨Z1846,(R Z6522 u89 89),Z1846,Z1846⟩,⟨(R u113 Z2724 113),Z7597,(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z255,Z4736,Z255,Z255⟩,⟨Z1147,Z5733,Z1147,Z1147⟩,⟨Z1993,(R Z6782 u89 89),Z1993,Z1993⟩,⟨Z2988,(R (R Z7826 u41 41) u105 105),Z2988,Z2988⟩⟩,⟨⟨Z403,Z4993,Z403,Z403⟩,⟨(R Z1410 u89 89),Z6022,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨(R u48 Z2260 48),Z7058,(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3180⟩,⟨⟨Z647,Z5147,Z647,Z647⟩,⟨(R u96 Z1602 96),Z6282,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2435 112),(R (R Z7381 u41 41) u105 105),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3433⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3828,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R (R Z984 u81 81) u115 115),Z5519,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R (R Z1894 u33 33) u53 53),Z6568,(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨Z2770,(R (R Z7693 u89 89) u119 119),Z2770,Z2770⟩⟩,⟨⟨Z285,Z4787,Z285,Z285⟩,⟨(R u96 Z1229 96),Z5811,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2038 48),Z6848,(R u48 Z2038 48),(R u48 Z2038 48)⟩,(R u51 Z3017 51)⟩,⟨⟨Z519,Z5056,Z519,Z519⟩,⟨(R u96 Z1452 96),Z6070,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2310,(R Z7120 u89 89),Z2310,Z2310⟩,Z3253⟩,⟨⟨Z671,Z5196,Z671,Z671⟩,⟨(R u96 Z1645 96),Z6330,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2477 112),(R Z7443 u89 89),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3493⟩⟩,⟨⟨⟨Z180,Z3866,Z180,Z180⟩,⟨(R u116 Z1025 116),Z5585,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1930,(R (R Z6634 u41 41) u105 105),Z1930,Z1930⟩,⟨(R u51 Z2794 51),Z7733,(R u51 Z2794 51),(R u51 Z2794 51)⟩⟩,⟨⟨Z305,Z4904,Z305,Z305⟩,⟨(R u10 Z1315 10),Z5862,(R u10 Z1315 10),(R u10 Z1315 10)⟩,⟨(R u112 Z2074 112),(R (R Z6894 u41 41) u105 105),(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3052⟩,⟨⟨Z551,Z5075,Z551,Z551⟩,⟨(R u85 Z1512 85),Z6118,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨(R u48 Z2349 48),(R (R (R Z7154 u41 41) u105 105) u119 119),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3319⟩,⟨⟨Z737,Z5253,Z737,Z737⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6384,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u116 (R u113 Z2549 113) 116),(R Z7490 u89 89),(R u116 (R u113 Z2549 113) 116),(R u116 (R u113 Z2549 113) 116)⟩,Z3560⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3886,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z1113,Z5649,Z1113,Z1113⟩,⟨Z1959,Z6688,Z1959,Z1959⟩,⟨(R u113 Z2924 113),(R (R (R Z7778 u41 41) u105 105) u119 119),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z347 u67 67),Z4943,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨Z1371,Z5966,Z1371,Z1371⟩,⟨Z2209,(R (R Z6994 u41 41) u105 105),Z2209,Z2209⟩,Z3133⟩,⟨⟨Z616,Z5125,Z616,Z616⟩,⟨(R u96 Z1556 96),Z6162,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2388 112),(R (R Z7325 u41 41) u105 105),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3378⟩,⟨⟨Z777,Z5293,Z777,Z777⟩,⟨Z1762,Z6432,Z1762,Z1762⟩,⟨(R u116 Z2665 116),(R (R Z7539 u41 41) u105 105),(R u116 Z2665 116),(R u116 Z2665 116)⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3761,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z927,Z5436,Z927,Z927⟩,⟨Z1851,Z6534,Z1851,Z1851⟩,⟨Z2748,(R (R Z7605 u41 41) u105 105),Z2748,Z2748⟩⟩,⟨⟨Z262,Z4745,Z262,Z262⟩,⟨(R u85 Z1177 85),Z5746,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z2007,Z6796,Z2007,Z2007⟩,⟨Z2993,(R (R Z7830 u41 41) u105 105),Z2993,Z2993⟩⟩,⟨⟨(R (R (R Z455 u74 74) u89 89) u105 105),Z5014,(R (R (R Z455 u74 74) u89 89) u105 105),(R (R (R Z455 u74 74) u89 89) u105 105)⟩,⟨(R u32 Z1419 32),Z6038,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2274 112),(R Z7071 u89 89),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3189⟩,⟨⟨Z652,Z5164,Z652,Z652⟩,⟨(R u96 Z1606 96),Z6292,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2457 48),Z7402,(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3439⟩⟩,⟨⟨⟨Z146,Z3832,Z146,Z146⟩,⟨Z989,Z5528,Z989,Z989⟩,⟨Z1900,Z6584,Z1900,Z1900⟩,⟨Z2776,(R (R (R Z7698 u41 41) u89 89) u105 105),Z2776,Z2776⟩⟩,⟨⟨Z290,Z4828,Z290,Z290⟩,⟨(R u96 Z1238 96),Z5816,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2045 48),Z6858,(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3029⟩,⟨⟨Z531,Z5061,Z531,Z531⟩,⟨Z1463,Z6082,Z1463,Z1463⟩,⟨Z2331,(R Z7126 u89 89),Z2331,Z2331⟩,(R Z3261 u119 119)⟩,⟨⟨Z679,Z5213,Z679,Z679⟩,⟨(R u96 Z1649 96),Z6342,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2481 112),(R Z7457 u119 119),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3510⟩⟩,⟨⟨⟨Z185,Z3871,Z185,Z185⟩,⟨Z1036,Z5597,Z1036,Z1036⟩,⟨Z1941,(R (R (R Z6640 u41 41) u105 105) u119 119),Z1941,Z1941⟩,⟨(R u51 Z2804 51),(R (R Z7741 u41 41) u105 105),(R u51 Z2804 51),(R u51 Z2804 51)⟩⟩,⟨⟨Z310,Z4912,Z310,Z310⟩,⟨(R u10 Z1327 10),Z5870,(R u10 Z1327 10),(R u10 Z1327 10)⟩,⟨(R u10 Z2154 10),(R Z6935 u89 89),(R u10 Z2154 10),(R u10 Z2154 10)⟩,(R u116 Z3080 116)⟩,⟨⟨(R Z560 u67 67),Z5089,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u32 Z1521 32),Z6134,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2360 48),(R Z7163 u119 119),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3326⟩,⟨⟨Z742,Z5260,Z742,Z742⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z6392,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u113 Z2553 113),(R Z7497 u119 119),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4172,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u85 Z1122 85),Z5679,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z1969,(R Z6700 u119 119),Z1969,Z1969⟩,⟨Z2958,(R Z7791 u119 119),Z2958,Z2958⟩⟩,⟨⟨Z353,Z4965,Z353,Z353⟩,⟨Z1376,(R Z5986 u89 89),Z1376,Z1376⟩,⟨Z2233,Z7006,Z2233,Z2233⟩,Z3151⟩,⟨⟨Z621,Z5132,Z621,Z621⟩,⟨(R u96 Z1560 96),Z6240,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2404 48),(R (R (R Z7346 u41 41) u89 89) u105 105),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3392⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5305,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u51 Z1784 51),Z6442,(R u51 Z1784 51),(R u51 Z1784 51)⟩,⟨(R u116 Z2671 116),(R (R Z7547 u41 41) u105 105),(R u116 Z2671 116),(R u116 Z2671 116)⟩,Z3656⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z3811,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R Z933 u81 81),Z5480,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R u116 Z1856 116),(R (R Z6543 u41 41) u105 105),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R (R Z2755 u50 50) u53 53),(R (R Z7615 u41 41) u105 105),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨(R Z269 u2 2),Z4758,(R Z269 u2 2),(R Z269 u2 2)⟩,⟨Z1191,Z5785,Z1191,Z1191⟩,⟨Z2018,(R Z6814 u119 119),Z2018,Z2018⟩,Z2997⟩,⟨⟨(R u10 Z478 10),Z5031,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R u32 Z1430 32),Z6046,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2281 112),Z7080,(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3207⟩,⟨⟨Z659,Z5182,Z659,Z659⟩,⟨(R u32 Z1628 32),(R Z6306 u89 89),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2467 48),Z7414,(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3447⟩⟩,⟨⟨⟨Z150,Z3854,Z150,Z150⟩,⟨Z1016,Z5555,Z1016,Z1016⟩,⟨Z1918,(R (R Z6604 u41 41) u105 105),Z1918,Z1918⟩,⟨Z2780,(R (R (R Z7713 u41 41) u89 89) u105 105),Z2780,Z2780⟩⟩,⟨⟨Z295,Z4854,Z295,Z295⟩,⟨(R u96 Z1245 96),Z5834,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2058 112),(R (R Z6866 u41 41) u105 105),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3037⟩,⟨⟨(R Z538 u9 9),Z5065,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨Z1479,Z6092,Z1479,Z1479⟩,⟨Z2341,Z7134,Z2341,Z2341⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z707,Z5235,Z707,Z707⟩,⟨(R u96 Z1653 96),Z6362,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2485 112),Z7465,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3528⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3875,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u85 Z1077 85),Z5621,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨Z1950,(R (R Z6646 u41 41) u105 105),Z1950,Z1950⟩,⟨Z2844,(R (R (R Z7750 u41 41) u105 105) u119 119),Z2844,Z2844⟩⟩,⟨⟨Z322,Z4924,Z322,Z322⟩,⟨(R (R Z1354 u74 74) u89 89),Z5875,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨Z2179,Z6951,Z2179,Z2179⟩,Z3105⟩,⟨⟨(R u10 Z567 10),Z5101,(R u10 Z567 10),(R u10 Z567 10)⟩,⟨(R u32 Z1532 32),(R (R Z6143 u41 41) u105 105),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2364 48),Z7307,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3333⟩,⟨⟨Z749,Z5264,Z749,Z749⟩,⟨Z1751,Z6412,Z1751,Z1751⟩,⟨(R u113 Z2557 113),(R (R (R Z7515 u41 41) u89 89) u105 105),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3616⟩⟩,⟨⟨⟨(R u85 (R u65 Z232 65) 85),Z4444,(R u85 (R u65 Z232 65) 85),(R u85 (R u65 Z232 65) 85)⟩,⟨(R u85 Z1127 85),Z5693,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z1974,(R (R Z6724 u41 41) u105 105),Z1974,Z1974⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R (R Z7799 u41 41) u105 105) u119 119),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z374,Z4981,Z374,Z374⟩,⟨Z1394,Z5998,Z1394,Z1394⟩,⟨(R Z2238 u105 105),(R (R (R Z7018 u41 41) u105 105) u119 119),(R Z2238 u105 105),(R Z2238 u105 105)⟩,Z3155⟩,⟨⟨Z633,Z5139,Z633,Z633⟩,⟨(R u32 Z1576 32),(R Z6252 u89 89),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2411 48),(R Z7358 u119 119),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3397⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5342,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R Z1815 u67 67) u115 115),(R Z6496 u89 89),(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u116 (R Z2675 u115 115) 116),(R (R Z7551 u41 41) u105 105),(R u116 (R Z2675 u115 115) 116),(R u116 (R Z2675 u115 115) 116)⟩,Z3663⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30818 ok30818)
