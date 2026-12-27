import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s31429 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 1117002669690388552) (lf 1138821) (lf 1138821)) (node (lf 29140480991253) (lf 1107962482066243596) (lf 29140480991253) (lf 29140480991253)) (node (lf 135254360244374) (lf 7748524306153106620438) (lf 135254360244374) (lf 135254360244374)) (node (lf 3277107) (lf 8781560013969997512772) (lf 3277107) (lf 3277107))) (node (node (lf 96217938927759) (lf 9298113888429124780108) (lf 96217938927759) (lf 96217938927759)) (node (lf 8389107771) (lf 78068144439310) (lf 8389107771) (lf 8389107771)) (node (lf 892997) (lf 9224263834251578359834) (lf 892997) (lf 892997)) (lf 3211639)) (node (node (lf 32437673631771) (lf 7748308125674411048968) (lf 32437673631771) (lf 32437673631771)) (node (lf 954875284611965122) (lf 891795194289242132) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 139104664330421) (lf 1108000964973576228) (lf 139104664330421) (lf 139104664330421)) (lf 981874339165716504)) (node (node (lf 163830319906859) (lf 9002902895471056437256) (lf 163830319906859) (lf 163830319906859)) (node (lf 13893165199) (lf 130849266565140) (lf 13893165199) (lf 13893165199)) (node (lf 115457138711701987074490430) (lf 135247849472042) (lf 115457138711701987074490430) (lf 115457138711701987074490430)) (lf 1116987276527599660))) (node (node (node (lf 581641) (lf 1117005968225271886) (lf 581641) (lf 581641)) (node (lf 93696104730989123407855638) (lf 7748515293456293724172) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 51133398212635) (lf 9224443976037650251798) (lf 51133398212635) (lf 51133398212635)) (node (lf 3522881) (lf 909835983628353606) (lf 3522881) (lf 3522881))) (node (node (lf 9731956877) (lf 135247849357345) (lf 9731956877) (lf 9731956877)) (node (lf 16980091037) (lf 1098956382188912654) (lf 16980091037) (lf 16980091037)) (node (lf 137454927306954) (lf 7248068644) (lf 137454927306954) (lf 137454927306954)) (lf 3416479)) (node (node (lf 33537051025429) (lf 74769609555976) (lf 33537051025429) (lf 33537051025429)) (node (lf 12101460469257547055112) (lf 111055640756244) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 1144050661371822294) (lf 137447141097510) (lf 1144050661371822294) (lf 1144050661371822294)) (lf 963859940924637212)) (node (node (lf 12617883788) (lf 9224443968341068857352) (lf 12617883788) (lf 12617883788)) (node (lf 1974417) (lf 9076491721079005593622) (lf 1974417) (lf 1974417)) (node (lf 3514795) (lf 111057922768938) (lf 3514795) (lf 3514795)) (lf 1144009973803499566))) (node (node (node (lf 110512261243017) (lf 1144031966183538774) (lf 110512261243017) (lf 110512261243017)) (node (lf 8120639529) (lf 1125976880844734476) (lf 8120639529) (lf 8120639529)) (node (lf 1126020317460381850) (lf 945840589646381082) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3457359) (lf 1098989367538319434) (lf 3457359) (lf 3457359))) (node (node (lf 1243022086335823893) (lf 8781280757807751200776) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 12819292335) (lf 1071934784022134798) (lf 12819292335) (lf 12819292335)) (node (lf 140203907735759) (lf 108856349179940) (lf 140203907735759) (lf 140203907735759)) (lf 774708755769425936)) (node (node (lf 86441664369572614550798350) (lf 74774038757384) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 181425459019851) (lf 3355787284) (lf 181425459019851) (lf 181425459019851)) (node (lf 69827243499579) (lf 1107993268392067110) (lf 69827243499579) (lf 69827243499579)) (lf 954852741804097566)) (node (node (lf 130854635823246) (lf 76969169551372) (lf 130854635823246) (lf 130854635823246)) (node (lf 46734814781461) (lf 891795194289373206) (lf 46734814781461) (lf 46734814781461)) (node (lf 3424537) (lf 1098986069003108402) (lf 3424537) (lf 3424537)) (lf 900819991971561526))) (node (node (node (lf 1207006484530069517) (lf 6420178589958019465240) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 32439015923739) (lf 7748308128972945932302) (lf 32439015923739) (lf 32439015923739)) (node (lf 8523604055) (lf 909811792090644506) (lf 8523604055) (lf 8523604055)) (lf 3440993)) (node (node (lf 963870386419859607) (lf 74769340989448) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 1564857) (lf 7748542316153569624078) (lf 1564857) (lf 1564857)) (node (lf 16577896691) (lf 909835981346619428) (lf 16577896691) (lf 16577896691)) (lf 734172511369134104)) (node (node (lf 3557105701) (lf 74774038855688) (lf 3557105701) (lf 3557105701)) (node (lf 13758980293) (lf 945863679390810132) (lf 13758980293) (lf 13758980293)) (node (lf 114852675792889672658419772) (lf 1108000964973576230) (lf 114852675792889672658419772) (lf 114852675792889672658419772)) (lf 981877088682983464)) (node (node (lf 11879686313) (lf 76969169682444) (lf 11879686313) (lf 11879686313)) (node (lf 47834326425623) (lf 1107967979624415254) (lf 47834326425623) (lf 47834326425623)) (node (lf 3490079) (lf 1108000964973576242) (lf 3490079) (lf 3490079)) (lf 954865386523361338)))) (node (node (node (node (lf 1335435) (lf 954875282128011340) (lf 1335435) (lf 1335435)) (node (lf 93091568025198314593337380) (lf 891789696731267084) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8120901719) (lf 9224263832052555104278) (lf 8120901719) (lf 8120901719)) (node (lf 3424567) (lf 945863681135755332) (lf 3424567) (lf 3424567))) (node (node (lf 783713206245908618) (lf 78073982910478) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 4094009373) (lf 909805195020763150) (lf 4094009373) (lf 4094009373)) (node (lf 565285) (lf 945840591391571994) (lf 565285) (lf 565285)) (lf 3424633)) (node (node (lf 1270064576834273307) (lf 693629111821877256) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 954875284410613892) (lf 1098960780235292692) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1135041812513849524) (lf 135247849947172) (lf 1135041812513849524) (lf 1135041812513849524)) (lf 1144003925751349272)) (node (node (lf 26941055131685) (lf 8781559980984648679432) (lf 26941055131685) (lf 26941055131685)) (node (lf 131405532717199) (lf 1099009158747635732) (lf 131405532717199) (lf 131405532717199)) (node (lf 140204310388927) (lf 107759387836458) (lf 140204310388927) (lf 140204310388927)) (lf 819750800632234030))) (node (node (node (lf 319511) (lf 981901277938794580) (lf 319511) (lf 319511)) (node (lf 135252682408119) (lf 7748524300655548481548) (lf 135252682408119) (lf 135252682408119)) (node (lf 67626072694811) (lf 84665751076890) (lf 67626072694811) (lf 67626072694811)) (node (lf 3424585) (lf 945864780647383110) (lf 3424585) (lf 3424585))) (node (node (lf 9731940489) (lf 1071965570347876385) (lf 9731940489) (lf 9731940489)) (node (lf 4228341791) (lf 882783596853936142) (lf 4228341791) (lf 4228341791)) (node (lf 68727060930605) (lf 137447141064740) (lf 68727060930605) (lf 68727060930605)) (lf 3539325)) (node (node (lf 85837127663781805736280076) (lf 909801896485879816) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 110514274869385) (lf 134148203511828) (lf 110514274869385) (lf 110514274869385)) (node (lf 2039929) (lf 115454224252966) (lf 2039929) (lf 2039929)) (lf 1134996726765027356)) (node (node (lf 26941189316623) (lf 639588115450806284) (lf 26941189316623) (lf 26941189316623)) (node (lf 1522266157846528083) (lf 82466727821334) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 3293453) (lf 115455969345578) (lf 3293453) (lf 3293453)) (lf 918833290969448500))) (node (node (node (lf 900812294652502148) (lf 1144034163059310682) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 12416639129) (lf 78072573493262) (lf 12416639129) (lf 12416639129)) (node (lf 6241869853) (lf 1125984577425555482) (lf 6241869853) (lf 6241869853)) (node (lf 3293523) (lf 9076870056433054236754) (lf 3293523) (lf 3293523))) (node (node (lf 47830836387863) (lf 639585916427550728) (lf 47830836387863) (lf 47830836387863)) (node (lf 17114325167) (lf 882783599538503694) (lf 17114325167) (lf 17114325167)) (node (lf 140203773255855) (lf 130849266090020) (lf 140203773255855) (lf 140203773255855)) (lf 837759150552727568)) (node (node (lf 105014032031887) (lf 882780298319052808) (lf 105014032031887) (lf 105014032031887)) (node (lf 8634004080183119200394) (lf 115454224187412) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 140204713140459) (lf 108858899480614) (lf 140204713140459) (lf 140204713140459)) (lf 1116982328389730334)) (node (node (lf 3288719377) (lf 76973061865484) (lf 3288719377) (lf 3288719377)) (node (lf 134704470319301) (lf 1071939182068547606) (lf 134704470319301) (lf 134704470319301)) (node (lf 3277083) (lf 108858899480626) (lf 3277083) (lf 3277083)) (lf 954863187500105782))) (node (node (node (lf 112710479093893) (lf 6862963500321660567580) (lf 112710479093893) (lf 112710479093893)) (node (lf 94905178124558541550665770) (lf 9224047654872394416142) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 8523603999) (lf 1107970178647736346) (lf 8523603999) (lf 8523603999)) (lf 3539297)) (node (node (lf 31337759285257) (lf 74774038609928) (lf 31337759285257) (lf 31337759285257)) (node (lf 1515697) (lf 945833994321805326) (lf 1515697) (lf 1515697)) (node (lf 16577880275) (lf 1098987168514752548) (lf 16577880275) (lf 16577880275)) (lf 878296495538143256)) (node (node (lf 3154452519) (lf 7305793433487435923464) (lf 3154452519) (lf 3154452519)) (node (lf 112713499443340) (lf 909835981346619412) (lf 112713499443340) (lf 112713499443340)) (node (lf 139105067245757) (lf 135247849947174) (lf 139105067245757) (lf 139105067245757)) (lf 1144006675268616232)) (node (node (lf 16174686377) (lf 945832893064970252) (lf 16174686377) (lf 16174686377)) (node (lf 65427317907479) (lf 909809593067388950) (lf 65427317907479) (lf 65427317907479)) (node (lf 3522857) (lf 1099009158747635762) (lf 3522857) (lf 3522857)) (lf 981891933633462330)))) (node (node (node (node (lf 873787397950750852) (lf 1117004868713644108) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 16376103093) (lf 1071933684510441484) (lf 16376103093) (lf 16376103093)) (node (lf 5973385241) (lf 945838392368316438) (lf 5973385241) (lf 5973385241)) (node (lf 3506491) (lf 9224317900536851087428) (lf 3506491) (lf 3506491))) (node (node (lf 1187857) (lf 1098956383061966862) (lf 1187857) (lf 1187857)) (node (lf 12685107373) (lf 1098956382188896270) (lf 12685107373) (lf 12685107373)) (node (lf 16711753897) (lf 9076870025646728658970) (lf 16711753897) (lf 16711753897)) (lf 3539321)) (node (node (lf 120409073885339) (lf 7305604282303086018568) (lf 120409073885339) (lf 120409073885339)) (node (lf 1468220762757857351) (lf 891797393312530452) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 66528440148023) (lf 1108019656671526948) (lf 66528440148023) (lf 66528440148023)) (lf 783715955829489692)) (node (node (lf 59926403964965) (lf 9002956938666584981512) (lf 59926403964965) (lf 59926403964965)) (node (lf 1695945) (lf 693636809342795798) (lf 1695945) (lf 1695945)) (node (lf 140204243271870) (lf 909835981346619434) (lf 140204243271870) (lf 140204243271870)) (lf 927837191689322542))) (node (node (node (lf 2751668233) (lf 1144030864524427348) (lf 2751668233) (lf 2751668233)) (node (lf 3825655861) (lf 9224263826554996965388) (lf 3825655861) (lf 3825655861)) (node (lf 104576584825608357357895706) (lf 945840589646364698) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3244363) (lf 9224317901636362715206) (lf 3244363) (lf 3244363))) (node (node (lf 10403111059) (lf 630578717172793352) (lf 10403111059) (lf 10403111059)) (node (lf 8523341879) (lf 1071934784022069262) (lf 8523341879) (lf 8523341879)) (node (lf 1957999) (lf 111055640805412) (lf 1957999) (lf 1957999)) (lf 3441023)) (node (node (lf 12617752730) (lf 1098953083654012936) (lf 12617752730) (lf 12617752730)) (node (lf 1646789) (lf 108856349081620) (lf 1646789) (lf 1646789)) (node (lf 16712130805) (lf 135247849472038) (lf 16712130805) (lf 16712130805)) (lf 783715955963707422)) (node (node (lf 61026049810447) (lf 7305550241306580729868) (lf 61026049810447) (lf 61026049810447)) (node (lf 120410953392339) (lf 945838390623109142) (lf 120410953392339) (lf 120410953392339)) (node (lf 3440913) (lf 137447141638186) (lf 3440913) (lf 3440913)) (lf 963869287243235380))) (node (node (node (lf 10403045515) (lf 1144046257687216240) (lf 10403045515) (lf 10403045515)) (node (lf 16711622837) (lf 5682272792713718054926) (lf 16711622837) (lf 16711622837)) (node (lf 8389369933) (lf 909811792090578970) (lf 8389369933) (lf 8389369933)) (node (lf 3424599) (lf 9224480053213180903534) (lf 3424599) (lf 3424599))) (node (node (lf 47832447049751) (lf 7305550239107557474312) (lf 47832447049751) (lf 47832447049751)) (node (lf 516145) (lf 9224254820455253835790) (lf 516145) (lf 516145)) (node (lf 1144045712696787118) (lf 891820483057057828) (lf 1144045712696787118) (lf 1144045712696787118)) (lf 954852740864573456)) (node (node (lf 104464276209806) (lf 74774038790152) (lf 104464276209806) (lf 104464276209806)) (node (lf 59928551710789) (lf 137447141097492) (lf 59928551710789) (lf 59928551710789)) (node (lf 140204578660539) (lf 945866977925742630) (lf 140204578660539) (lf 140204578660539)) (lf 783718705078321192)) (node (node (lf 7583703085) (lf 675616917167456268) (lf 7583703085) (lf 7583703085)) (node (lf 134154714497220) (lf 82466727870486) (lf 134154714497220) (lf 134154714497220)) (node (lf 3391773) (lf 1126008766681628722) (lf 3391773) (lf 3391773)) (lf 981891933365026870))) (node (node (node (lf 7527046280383705464964) (lf 9298077833243826683932) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 138001528610971) (lf 693632411296284686) (lf 138001528610971) (lf 138001528610971)) (node (lf 1990891) (lf 7748515301152875118618) (lf 1990891) (lf 1990891)) (lf 3342703)) (node (node (lf 84628054252200188107194376) (lf 5682272789415183171592) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1663171) (lf 1098956382189486094) (lf 1663171) (lf 1663171)) (node (lf 68727597867061) (lf 111057922768932) (lf 68727597867061) (lf 68727597867061)) (lf 819744752580083736)) (node (node (lf 1384489) (lf 8781532959386884407304) (lf 1384489) (lf 1384489)) (node (lf 61028197556239) (lf 1126008766681628692) (lf 61028197556239) (lf 61028197556239)) (node (lf 16980590780) (lf 1108019656671526950) (lf 16980590780) (lf 16980590780)) (lf 837764099630121004)) (node (node (lf 168228903354419) (lf 1125976880844144652) (lf 168228903354419) (lf 168228903354419)) (node (lf 103367511432038939215052822) (lf 1098960780235522070) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3260715) (lf 7748524331441874059332) (lf 3260715) (lf 3260715)) (lf 1144016570873266234)))) (node (node (node (node (lf 107761535877253) (lf 963883580894396494) (lf 107761535877253) (lf 107761535877253)) (node (lf 30239992635415) (lf 76973062111244) (lf 30239992635415) (lf 30239992635415)) (node (lf 1794139) (lf 1107967979624955926) (lf 1794139) (lf 1794139)) (node (lf 3408193) (lf 9076870048736472842308) (lf 3408193) (lf 3408193))) (node (node (lf 10035244966473436872712) (lf 1107967980363235350) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 12685058205) (lf 891790796242862094) (lf 12685058205) (lf 12685058205)) (node (lf 16644636840) (lf 107756703236132) (lf 16644636840) (lf 16644636840)) (lf 3277179)) (node (node (lf 8043618171440365453450) (lf 9002704737087451774984) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 117661570228418) (lf 2818867220) (lf 117661570228418) (lf 117661570228418)) (node (lf 140204444672215) (lf 108856349114406) (lf 140204444672215) (lf 140204444672215)) (lf 900809546141335580)) (node (node (lf 103365905588364) (lf 1107960283043561480) (lf 103365905588364) (lf 103365905588364)) (node (lf 1974477) (lf 7748326147769501958166) (lf 1974477) (lf 1974477)) (node (lf 1056881) (lf 1098987168514752554) (lf 1056881) (lf 1056881)) (lf 981880387217866798))) (node (node (node (lf 40134926082057) (lf 1080981571400237142) (lf 40134926082057) (lf 40134926082057)) (node (lf 3825639465) (lf 8781596011980690964492) (lf 3825639465) (lf 3825639465)) (node (lf 137453652033738) (lf 1125984577425539098) (lf 137453652033738) (lf 137453652033738)) (node (lf 3375437) (lf 9076870049835984470086) (lf 3375437) (lf 3375437))) (node (node (lf 29139004497941) (lf 7305541231908302716936) (lf 29139004497941) (lf 29139004497941)) (node (lf 12819325111) (lf 882783596854001678) (lf 12819325111) (lf 12819325111)) (node (lf 69826438094895) (lf 134148203560996) (lf 69826438094895) (lf 69826438094895)) (lf 734170311808974864)) (node (node (lf 17044242358287) (lf 882780298319020040) (lf 17044242358287) (lf 17044242358287)) (node (lf 1663051) (lf 130849265991700) (lf 1663051) (lf 1663051)) (node (lf 2056315) (lf 945863679390810150) (lf 2056315) (lf 2056315)) (lf 878304192522305566)) (node (node (lf 131404458745999) (lf 9076437672385918910476) (lf 131404458745999) (lf 131404458745999)) (node (lf 8929206034056095482002) (lf 1107967979624366102) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 3227925) (lf 909834881834975282) (lf 3227925) (lf 3227925)) (lf 1116991674574110772))) (node (node (node (lf 24740957921293) (lf 5829855753602429288464) (lf 24740957921293) (lf 24740957921293)) (node (lf 1531963) (lf 675618012786769934) (lf 1531963) (lf 1531963)) (node (lf 6376087631) (lf 1107970178647670810) (lf 6376087631) (lf 6376087631)) (lf 3440987)) (node (node (lf 118209782210711) (lf 9002650693891923230728) (lf 118209782210711) (lf 118209782210711)) (node (lf 499745) (lf 8781541969884674048014) (lf 499745) (lf 499745)) (node (lf 1657395039200706608) (lf 1071964470836232228) (lf 1657395039200706608) (lf 1657395039200706608)) (lf 1080953530431176720)) (node (node (lf 270361) (lf 882780298319118344) (lf 270361) (lf 270361)) (node (lf 59929625468997) (lf 115454224252948) (lf 59929625468997) (lf 59929625468997)) (node (lf 9372076526007534436538) (lf 1126010965704917030) (lf 9372076526007534436538) (lf 9372076526007534436538)) (lf 900812295390167080)) (node (node (lf 11879702701) (lf 693631315676971020) (lf 11879702701) (lf 11879702701)) (node (lf 65426915254343) (lf 945838390623158294) (lf 65426915254343) (lf 65426915254343)) (node (lf 3359007) (lf 1098989367538040882) (lf 3359007) (lf 3359007)) (lf 1144014371850010678))) (node (node (node (lf 43432789811215) (lf 8043618181331607306286) (lf 43432789811215) (lf 43432789811215)) (node (lf 137451705688218) (lf 8781343811501069385742) (lf 137451705688218) (lf 137451705688218)) (node (lf 1990819) (lf 7748524308352129875994) (lf 1990819) (lf 1990819)) (lf 3457393)) (node (node (lf 12349284502) (lf 675614714251886600) (lf 12349284502) (lf 12349284502)) (node (lf 5167980613) (lf 9224443971639603740686) (lf 5167980613) (lf 5167980613)) (node (lf 68727329169461) (lf 1126010965704917028) (lf 68727329169461) (lf 68727329169461)) (lf 918823944382414872)) (node (node (lf 10920724719606218145800) (lf 7453376393276635529224) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 13893198023) (lf 1107996566926999572) (lf 13893198023) (lf 13893198023)) (node (lf 115457138711704186634747998) (lf 115454224252970) (lf 115457138711704186634747998) (lf 115457138711704186634747998)) (lf 954857689941966892)) (node (node (lf 31339638579237) (lf 891789696731234316) (lf 31339638579237) (lf 31339638579237)) (node (lf 135804116066455) (lf 7748515298953851863062) (lf 135804116066455) (lf 135804116066455)) (node (lf 3457327) (lf 9076689904751377694788) (lf 3457327) (lf 3457327)) (lf 954873083104755784))))) (node (node (node (node (node (lf 1204357) (lf 1135017068199903304) (lf 1204357) (lf 1204357)) (node (lf 64324987412517) (lf 1125976880844161036) (lf 64324987412517) (lf 64324987412517)) (node (lf 1108003719927611542) (lf 891795196839772182) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3309875) (lf 9002920942854914785348) (lf 3309875) (lf 3309875))) (node (node (lf 113810124972175) (lf 630578723279699976) (lf 113810124972175) (lf 113810124972175)) (node (lf 4094074925) (lf 78068681310222) (lf 4094074925) (lf 4094074925)) (node (lf 892965) (lf 8781559990880253329434) (lf 892965) (lf 892965)) (lf 3252619)) (node (node (lf 50029859676187) (lf 675614718144200712) (lf 50029859676187) (lf 50029859676187)) (node (lf 7822338331541218279556) (lf 945838390622994452) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1135043461982863572) (lf 1126015363751493668) (lf 1135043461982863572) (lf 1135043461982863572)) (lf 1080953530968047640)) (node (node (lf 163831125213227) (lf 9076689871766028861448) (lf 163831125213227) (lf 163831125213227)) (node (lf 16040714383) (lf 134148204101652) (lf 16040714383) (lf 16040714383)) (node (lf 140204578889967) (lf 891820483057057834) (lf 140204578889967) (lf 140204578889967)) (lf 1135001675037114412))) (node (node (node (lf 188431) (lf 1135020366734786638) (lf 188431) (lf 188431)) (node (lf 135802102669463) (lf 882782500026875916) (lf 135802102669463) (lf 135802102669463)) (node (lf 52232909905995) (lf 9076897045045469675542) (lf 52232909905995) (lf 52232909905995)) (node (lf 3547567) (lf 9002920943954426413126) (lf 3547567) (lf 3547567))) (node (node (lf 9731956873) (lf 2818883617) (lf 9731956873) (lf 9731956873)) (node (lf 9298010295745849426076) (lf 1107963581577871374) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 7584194637) (lf 130849265991716) (lf 7584194637) (lf 7584194637)) (lf 3441021)) (node (node (lf 51129237069845) (lf 74770146426888) (lf 51129237069845) (lf 51129237069845)) (node (lf 1477229061188665352) (lf 115454224138260) (lf 1477229061188665352) (lf 1477229061188665352)) (node (lf 1144050661371822262) (lf 107756703334438) (lf 1144050661371822262) (lf 1144050661371822262)) (lf 981874339434151964)) (node (node (lf 1433647) (lf 9224479997138087886856) (lf 1433647) (lf 1433647)) (node (lf 1080977173958426768) (lf 9224065673668950442006) (lf 1080977173958426768) (lf 1080977173958426768)) (node (lf 3547567) (lf 1071967769371164714) (lf 3547567) (lf 3547567)) (lf 819754099167117364))) (node (node (node (lf 756688309946753156) (lf 1080983768276009050) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 8120639513) (lf 9076870017950147264524) (lf 8120639513) (lf 8120639513)) (node (lf 6241869909) (lf 84669643407386) (lf 6241869909) (lf 6241869909)) (node (lf 3195219) (lf 1107996566927278154) (lf 3195219) (lf 3195219))) (node (node (lf 1243039680132513813) (lf 9076428662987640897544) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 12819292319) (lf 1098956382189010958) (lf 12819292319) (lf 12819292319)) (node (lf 140203907735727) (lf 111055640870948) (lf 140203907735727) (lf 140203907735727)) (lf 783715955024183312)) (node (node (lf 86441664369572614550765582) (lf 1071931485487153160) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 120410416455883) (lf 107756703268884) (lf 120410416455883) (lf 120410416455883)) (node (lf 1702428837122097210) (lf 1126007667169984550) (lf 1702428837122097210) (lf 1702428837122097210)) (lf 963859941058854942)) (node (node (lf 1450033) (lf 882782497342128140) (lf 1450033) (lf 1450033)) (node (lf 64327135158293) (lf 909809593067290646) (lf 64327135158293) (lf 64327135158293)) (node (lf 3490073) (lf 1126007667169984562) (lf 3490073) (lf 3490073)) (lf 918834390481076278))) (node (node (node (lf 1207006484530167821) (lf 7600770210677578252312) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 67623924949035) (lf 675618016679084046) (lf 67623924949035) (lf 67623924949035)) (node (lf 6376054815) (lf 945840589646479386) (lf 6376054815) (lf 6376054815)) (lf 3473761)) (node (node (lf 963870386419851410) (lf 74770146295816) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1564849) (lf 909805197302775822) (lf 1564849) (lf 1564849)) (node (lf 16846332147) (lf 945864778902454308) (lf 16846332147) (lf 16846332147)) (lf 734173610880778264)) (node (node (lf 3557138469) (lf 1071931485487251464) (lf 3557138469) (lf 3557138469)) (node (lf 13758980237) (lf 107759387836436) (lf 13758980237) (lf 13758980237)) (node (lf 114852675792889672658288700) (lf 1126015363751493670) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 1080956280485314600)) (node (node (lf 11879686289) (lf 882782497342259212) (lf 11879686289) (lf 11879686289)) (node (lf 65426781003799) (lf 1125982378402332694) (lf 65426781003799) (lf 65426781003799)) (node (lf 3522847) (lf 1126015363751493682) (lf 3522847) (lf 3522847)) (lf 963872585778118714)))) (node (node (node (node (lf 1597579) (lf 963882481382768716) (lf 1597579) (lf 1597579)) (node (lf 12617973941) (lf 909804095509184524) (lf 12617973941) (lf 12617973941)) (node (lf 5973401625) (lf 7748542320551616135190) (lf 5973401625) (lf 5973401625)) (node (lf 3522871) (lf 8781596042767016542276) (lf 3522871) (lf 3522871))) (node (node (lf 927828394321764490) (lf 78073983025166) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 8389107757) (lf 945833992576598030) (lf 8389107757) (lf 8389107757)) (node (lf 16712081609) (lf 9224317877447106904090) (lf 16712081609) (lf 16712081609)) (lf 3449251)) (node (node (lf 1270064576834289691) (lf 693629111956094984) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 1630279) (lf 1107967979624251412) (lf 1630279) (lf 1630279)) (node (lf 2023543) (lf 137447141638180) (lf 2023543) (lf 2023543)) (lf 734173611149213724)) (node (node (lf 26941055131661) (lf 9002920909869565952008) (lf 26941055131661) (lf 26941055131661)) (node (lf 131405532684431) (lf 693636808403271702) (lf 131405532684431) (lf 131405532684431)) (node (lf 140204511772910) (lf 1071964470836232234) (lf 140204511772910) (lf 140204511772910)) (lf 837765199141748782))) (node (node (node (lf 581655) (lf 1080980469741125716) (lf 581655) (lf 581655)) (node (lf 135252279746710) (lf 891789699281633292) (lf 135252279746710) (lf 135252279746710)) (node (lf 67626072629275) (lf 882790193923653658) (lf 67626072629275) (lf 67626072629275)) (node (lf 3457353) (lf 8781596043866528170054) (lf 3457353) (lf 3457353))) (node (node (lf 11879456909) (lf 1071967769371164705) (lf 11879456909) (lf 11879456909)) (node (lf 8523341883) (lf 891790796242894862) (lf 8523341883) (lf 8523341883)) (node (lf 62129722466349) (lf 3355787300) (lf 62129722466349) (lf 62129722466349)) (lf 3359103)) (node (node (lf 85837127663781805736230924) (lf 945830694041714696) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1646791) (lf 137447141048340) (lf 1646791) (lf 1646791)) (node (lf 113643749955258445950812216) (lf 7248166950) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 1144003926019784732)) (node (node (lf 34637770743847) (lf 639588115719241740) (lf 34637770743847) (lf 34637770743847)) (node (lf 185823237144659) (lf 882787994900398102) (lf 185823237144659) (lf 185823237144659)) (node (lf 3326221) (lf 1098993765584617514) (lf 3326221) (lf 3326221)) (lf 927840490224205876))) (node (node (node (lf 9597722763) (lf 1144034165206794330) (lf 9597722763) (lf 9597722763)) (node (lf 16711622839) (lf 1071934784021889038) (lf 16711622839) (lf 16711622839)) (node (lf 6241820749) (lf 84665751126042) (lf 6241820749) (lf 6241820749)) (node (lf 3342675) (lf 9224480037820018114642) (lf 3342675) (lf 3342675))) (node (node (lf 47832447000599) (lf 639585916695986184) (lf 47832447000599) (lf 47832447000599)) (node (lf 17114325151) (lf 8781532962685419290638) (lf 17114325151) (lf 17114325151)) (node (lf 1144046262788374734) (lf 134148203626532) (lf 1144046262788374734) (lf 1144046262788374734)) (lf 900809545336029200)) (node (node (lf 105014031999119) (lf 891787497708011528) (lf 105014031999119) (lf 105014031999119)) (node (lf 8634058123378647646346) (lf 7248101396) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 140204713140443) (lf 1071965570347876390) (lf 140204713140443) (lf 140204713140443)) (lf 1134996726899245086)) (node (node (lf 7583703087) (lf 1071933684510261260) (lf 7583703087) (lf 7583703087)) (node (lf 134154714497220) (lf 1098960780235423766) (lf 134154714497220) (lf 134154714497220)) (node (lf 3293467) (lf 1071965570347876402) (lf 3293467) (lf 3293467)) (lf 963870386754863158))) (node (node (node (lf 112711552966797) (lf 9297933718055750565916) (lf 112711552966797) (lf 112711552966797)) (node (lf 94905178124558541550665754) (lf 693632410356760590) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 778333) (lf 1125984577425653786) (lf 778333) (lf 778333)) (lf 3211631)) (node (node (lf 48929945329673) (lf 1098953083653881864) (lf 48929945329673) (lf 48929945329673)) (node (lf 104466222612656) (lf 8781596013080202592270) (lf 104466222612656) (lf 104466222612656)) (node (lf 16846315731) (lf 1107994367903711268) (lf 16846315731) (lf 16846315731)) (lf 783715955561054232)) (node (node (lf 3691323431) (lf 7453367386077380771848) (lf 3691323431) (lf 3691323431)) (node (lf 1695823) (lf 945864778902454292) (lf 1695823) (lf 1695823)) (node (lf 16980590836) (lf 137447141638182) (lf 16980590836) (lf 16980590836)) (lf 783720904101576748)) (node (node (lf 16174686353) (lf 76973061996556) (lf 16174686353) (lf 16174686353)) (node (lf 65426780905495) (lf 945838390623223830) (lf 65426780905495) (lf 65426780905495)) (node (lf 3162411) (lf 1108016358136594482) (lf 3162411) (lf 3162411)) (lf 1080966176089964602)))) (node (node (node (node (lf 9463472261) (lf 1135019267223158860) (lf 9463472261) (lf 9463472261)) (node (lf 1499191) (lf 1125976880844193804) (lf 1499191) (lf 1499191)) (node (lf 8120901705) (lf 9076743922658138800150) (lf 8120901705) (lf 8120901705)) (node (lf 3522875) (lf 1071964470836559940) (lf 3522875) (lf 3522875))) (node (node (lf 9346855575561) (lf 82472029437974) (lf 9346855575561) (lf 9346855575561)) (node (lf 12685107357) (lf 1125977980355772430) (lf 12685107357) (lf 12685107357)) (node (lf 16644964552) (lf 9224443978236673507354) (lf 16644964552) (lf 16644964552)) (lf 3187075)) (node (node (lf 120409073901723) (lf 7453178234893030866952) (lf 120409073901723) (lf 120409073901723)) (node (lf 118211393167559) (lf 1098962979258581012) (lf 118211393167559) (lf 118211393167559)) (node (lf 69826975031351) (lf 1126034055449444388) (lf 69826975031351) (lf 69826975031351)) (lf 810737553593761820)) (node (node (lf 59926403964941) (lf 9076743914961557405704) (lf 59926403964941) (lf 59926403964941)) (node (lf 1974479) (lf 7231817313704694988822) (lf 1974479) (lf 1974479)) (node (lf 1056895) (lf 945864778902454314) (lf 1056895) (lf 1056895)) (lf 927848737299611694))) (node (node (node (lf 22541666230281) (lf 981902377450422358) (lf 22541666230281) (lf 22541666230281)) (node (lf 3825655849) (lf 909804097791148044) (lf 3825655849) (lf 3825655849)) (node (lf 138003407855819) (lf 84669643391002) (lf 138003407855819) (lf 138003407855819)) (node (lf 3260747) (lf 1071965570348187718) (lf 3260747) (lf 3260747))) (node (node (lf 14161207443) (lf 630578717441228808) (lf 14161207443) (lf 14161207443)) (node (lf 4228243487) (lf 1098956382188945422) (lf 4228243487) (lf 4228243487)) (node (lf 69826572574799) (lf 115454224187428) (lf 69826572574799) (lf 69826572574799)) (lf 3473791)) (node (node (lf 103364630364300) (lf 1107960283042971656) (lf 103364630364300) (lf 103364630364300)) (node (lf 13490495625) (lf 111055640772628) (lf 13490495625) (lf 13490495625)) (node (lf 16712130745) (lf 137447141163046) (lf 16712130745) (lf 16712130745)) (lf 810737553727979550)) (node (node (lf 61026049777679) (lf 639588120148426764) (lf 61026049777679) (lf 61026049777679)) (node (lf 8043744303020015894674) (lf 82470620135446) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3457297) (lf 1108016358136594474) (lf 3457297) (lf 3457297)) (lf 963877534721294388))) (node (node (node (lf 13624270987) (lf 1135043456478969976) (lf 13624270987) (lf 13624270987)) (node (lf 12416524441) (lf 675618011847245838) (lf 12416524441) (lf 12416524441)) (node (lf 6241755165) (lf 945840589646413850) (lf 6241755165) (lf 6241755165)) (lf 3473751)) (node (node (lf 100615985504407) (lf 7453124191697502322696) (lf 100615985504407) (lf 100615985504407)) (node (lf 516129) (lf 7453376396575170412558) (lf 516129) (lf 516129)) (node (lf 1974385) (lf 909834881834975268) (lf 1974385) (lf 1974385)) (lf 963859940119330832)) (node (node (lf 104464276177038) (lf 1071931485487185928) (lf 104464276177038) (lf 104464276177038)) (node (lf 42336231399437) (lf 107756703334420) (lf 42336231399437) (lf 42336231399437)) (node (lf 9372081034555501134042) (lf 111057922768934) (lf 9372081034555501134042) (lf 9372081034555501134042)) (lf 810740302842593320)) (node (node (lf 3288670225) (lf 693631310845132812) (lf 3288670225) (lf 3288670225)) (node (lf 16376307908) (lf 882787994900447254) (lf 16376307908) (lf 16376307908)) (node (lf 3440925) (lf 945866977925742642) (lf 3440925) (lf 3440925)) (lf 1080963977066709046))) (node (node (node (lf 7527046286980775231620) (lf 9298113862040845713436) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 104466222637210) (lf 7305604285601620901902) (lf 104466222637210) (lf 104466222637210)) (node (lf 1925315) (lf 882790196608270362) (lf 1925315) (lf 1925315)) (lf 3375473)) (node (node (lf 101715094462601) (lf 675614713312362504) (lf 101715094462601) (lf 101715094462601)) (node (lf 1728707) (lf 1125977980356362254) (lf 1728707) (lf 1728707)) (node (lf 8121131061) (lf 1071967769371164708) (lf 8121131061) (lf 8121131061)) (lf 837759151089598488)) (node (node (lf 26940786663461) (lf 9002893888271801679880) (lf 26940786663461) (lf 26940786663461)) (node (lf 61028197523471) (lf 945866977925742612) (lf 61028197523471) (lf 61028197523471)) (node (lf 16980541628) (lf 107756703334442) (lf 16980541628) (lf 16980541628)) (lf 900814494413422636)) (node (node (lf 168229171789875) (lf 76968632827916) (lf 168229171789875) (lf 168229171789875)) (node (lf 135804116164807) (lf 1107967979624480790) (lf 135804116164807) (lf 135804116164807)) (node (lf 3309867) (lf 891820485607211076) (lf 3309867) (lf 3309867)) (lf 918844286085726280)))) (node (node (node (node (lf 122889) (lf 963883583041880142) (lf 122889) (lf 122889)) (node (lf 65424633258023) (lf 1098955282677383180) (lf 65424633258023) (lf 65424633258023)) (node (lf 51133398278219) (lf 1125982378402873366) (lf 51133398278219) (lf 51133398278219)) (node (lf 3440961) (lf 9224444001326417690692) (lf 3440961) (lf 3440961))) (node (node (lf 10035244966473436856328) (lf 891797397272313882) (lf 10035244966473436856328) (lf 10035244966473436856328)) (node (lf 16980091061) (lf 909805195020779534) (lf 16980091061) (lf 16980091061)) (node (lf 16846282987) (lf 108856349081636) (lf 16846282987) (lf 16846282987)) (lf 3342715)) (node (node (lf 8043618172539877081226) (lf 9076491713382424199176) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1646665) (lf 3355738132) (lf 1646665) (lf 1646665)) (node (lf 140204444672183) (lf 111055640805414) (lf 140204444672183) (lf 140204444672183)) (lf 918823944650850332)) (node (node (lf 12617908397) (lf 1125974681821478920) (lf 12617908397) (lf 12617908397)) (node (lf 1679505) (lf 693636813235109910) (lf 1679505) (lf 1679505)) (node (lf 3350935) (lf 1107994367903711274) (lf 3350935) (lf 3350935)) (lf 1080959579020197934))) (node (node (node (lf 84122371432581) (lf 1117010366271782998) (lf 84122371432581) (lf 84122371432581)) (node (lf 3825639449) (lf 1071933684510982156) (lf 3825639449) (lf 3825639449)) (node (lf 120410617757850) (lf 84665751093274) (lf 120410617757850) (lf 120410617757850)) (node (lf 3391821) (lf 8781596046065551425610) (lf 3391821) (lf 3391821))) (node (node (lf 46731190542357) (lf 7453115184498247565320) (lf 46731190542357) (lf 46731190542357)) (node (lf 12819325103) (lf 891790796242960398) (lf 12819325103) (lf 12819325103)) (node (lf 1648379043718479918) (lf 135247849406500) (lf 1648379043718479918) (lf 1648379043718479918)) (lf 734172510832263184)) (node (node (lf 86440483642843358226989070) (lf 891787497707978760) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 50033081294923) (lf 134148203528212) (lf 50033081294923) (lf 50033081294923)) (node (lf 69827377979483) (lf 107759387836454) (lf 69827377979483) (lf 69827377979483)) (lf 900809546275553310)) (node (node (lf 104465417232526) (lf 76968230027276) (lf 104465417232526) (lf 104465417232526)) (node (lf 1744981) (lf 1125982378402283542) (lf 1744981) (lf 1744981)) (node (lf 3293461) (lf 945863679390810162) (lf 3293461) (lf 3293461)) (lf 1135006073083625524))) (node (node (node (lf 42333143965709) (lf 6420151563962208682000) (lf 42333143965709) (lf 42333143965709)) (node (lf 33539064487979) (lf 7231799294908138962958) (lf 33539064487979) (lf 33539064487979)) (node (lf 8523604059) (lf 1125984577425588250) (lf 8523604059) (lf 8523604059)) (lf 3318163)) (node (node (lf 819742003801809042) (lf 9076437670186895654920) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 401441) (lf 9002902898769591320590) (lf 401441) (lf 401441)) (node (lf 1974511) (lf 1098986069003108388) (lf 1974511) (lf 1974511)) (lf 1116982327450206224)) (node (node (lf 270353) (lf 891787497708077064) (lf 270353) (lf 270353)) (node (lf 59928551661581) (lf 7248166932) (lf 59928551661581) (lf 59928551661581)) (node (lf 2072701) (lf 115455969345574) (lf 2072701) (lf 2072701)) (lf 918826693899681832)) (node (node (lf 11879702697) (lf 9224065668171392303116) (lf 11879702697) (lf 11879702697)) (node (lf 48934106488855) (lf 82470620184598) (lf 48934106488855) (lf 48934106488855)) (node (lf 3408159) (lf 1107996566926999602) (lf 3408159) (lf 3408159)) (lf 900822190994817082))) (node (node (node (lf 43433863553039) (lf 9372026949020989390894) (lf 43433863553039) (lf 43433863553039)) (node (lf 1548349) (lf 9076491716680959082510) (lf 1548349) (lf 1548349)) (node (lf 1597603) (lf 891797395863027738) (lf 1597603) (lf 1597603)) (lf 3482023)) (node (node (lf 101165338640520) (lf 7231799291609604079624) (lf 101165338640520) (lf 101165338640520)) (node (lf 1459212463857270853) (lf 82465922400276) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 139104933028053) (lf 115455969345572) (lf 139104933028053) (lf 139104933028053)) (lf 927831143637172248)) (node (node (lf 11879653513) (lf 7748524298456525225992) (lf 11879653513) (lf 11879653513)) (node (lf 16040714443) (lf 115455969345556) (lf 16040714443) (lf 16040714443)) (node (lf 115457138711704186634747966) (lf 7248166954) (lf 115457138711704186634747966) (lf 115457138711704186634747966)) (lf 963864889196724268)) (node (node (lf 33538661834789) (lf 909804095509151756) (lf 33538661834789) (lf 33538661834789)) (node (lf 135254360342726) (lf 882787997585014806) (lf 135254360342726) (lf 135254360342726)) (node (lf 3162419) (lf 9224263857341322543172) (lf 3162419) (lf 3162419)) (lf 963880282359513160))))) (node (node (node (node (node (lf 1335429) (lf 1144024267454660680) (lf 1335429) (lf 1335429)) (node (lf 64324987412501) (lf 76969169731596) (lf 64324987412501) (lf 64324987412501)) (node (lf 5973401685) (lf 9002902903167637831702) (lf 5973401685) (lf 5973401685)) (node (lf 3326259) (lf 9076707919149887209540) (lf 3326259) (lf 3326259))) (node (node (lf 113811198713999) (lf 76974471151628) (lf 113811198713999) (lf 113811198713999)) (node (lf 4094074909) (lf 882783596853886990) (lf 4094074909) (lf 4094074909)) (node (lf 958533) (lf 9076707896060143026202) (lf 958533) (lf 958533)) (lf 3375481)) (node (node (lf 50031738724379) (lf 8781325793804024987656) (lf 50031738724379) (lf 50031738724379)) (node (lf 918844288368394372) (lf 82470620020756) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1135043461982863540) (lf 130849266565156) (lf 1135043461982863540) (lf 1135043461982863540)) (lf 1116982327987077144)) (node (node (lf 163831125229611) (lf 9224263824355973709832) (lf 163831125229611) (lf 163831125229611)) (node (lf 131405532717255) (lf 135247849947156) (lf 131405532717255) (lf 131405532717255)) (node (lf 140204578889919) (lf 909834881834975274) (lf 140204578889919) (lf 140204578889919)) (lf 1144008874291871788))) (node (node (node (lf 319503) (lf 1144027565989544014) (lf 319503) (lf 319503)) (node (lf 135802505322647) (lf 9076680866765797359628) (lf 135802505322647) (lf 135802505322647)) (node (lf 67626072694859) (lf 84664945770522) (lf 67626072694859) (lf 67626072694859)) (node (lf 3293509) (lf 9076707920249398837318) (lf 3293509) (lf 3293509))) (node (node (lf 11879456911) (lf 130849265991713) (lf 11879456911) (lf 11879456911)) (node (lf 1564735) (lf 1125977980355788814) (lf 1564735) (lf 1564735)) (node (lf 7584194605) (lf 134148203528228) (lf 7584194605) (lf 7584194605)) (lf 3473789)) (node (node (lf 85835946946058649289785356) (lf 882780298319003656) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 13490512069) (lf 7248052244) (lf 13490512069) (lf 13490512069)) (node (lf 1117028513516011702) (lf 108856349179942) (lf 1117028513516011702) (lf 1117028513516011702)) (lf 1080953531236483100)) (node (node (lf 26941189349415) (lf 5682236762817187397644) (lf 26941189349415) (lf 26941189349415)) (node (lf 1728595) (lf 82465922514966) (lf 1728595) (lf 1728595)) (node (lf 3178765) (lf 1107996566926999594) (lf 3178765) (lf 3178765)) (lf 837768497676632116))) (node (node (node (lf 900803498022609028) (lf 1117012565295038554) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 12416639157) (lf 78067741655054) (lf 12416639157) (lf 12416639157)) (node (lf 6241869901) (lf 1071941381091803162) (lf 6241869901) (lf 6241869901)) (node (lf 3227987) (lf 9076870052035007725642) (lf 3227987) (lf 3227987))) (node (node (lf 1237015) (lf 5534662808028219293704) (lf 1237015) (lf 1237015)) (node (lf 17114325175) (lf 7305793436785970806798) (lf 17114325175) (lf 17114325175)) (node (lf 132507191861423) (lf 115454224252964) (lf 132507191861423) (lf 132507191861423)) (lf 810737552788455440)) (node (node (lf 87421577519247) (lf 1125974681820905480) (lf 87421577519247) (lf 87421577519247)) (node (lf 129207314784459) (lf 108856349114388) (lf 129207314784459) (lf 129207314784459)) (node (lf 1702429936633724986) (lf 909835981346619430) (lf 1702429936633724986) (lf 1702429936633724986)) (lf 981874339568369694)) (node (node (lf 3288719405) (lf 891789696731086860) (lf 3288719405) (lf 3288719405)) (node (lf 64327135043605) (lf 945838390623125526) (lf 64327135043605) (lf 64327135043605)) (node (lf 3522841) (lf 909835981346619442) (lf 3522841) (lf 3522841)) (lf 927841589735833654))) (node (node (node (lf 86321394720901) (lf 7600842268271616311320) (lf 86321394720901) (lf 86321394720901)) (node (lf 67623924949019) (lf 8781325797102559870990) (lf 67623924949019) (lf 67623924949019)) (node (lf 8523604047) (lf 84669643505690) (lf 8523604047) (lf 8523604047)) (lf 3490145)) (node (node (lf 1253401) (lf 882780298318872584) (lf 1253401) (lf 1253401)) (node (lf 1548473) (lf 8781559984283183562766) (lf 1548473) (lf 1548473)) (node (lf 16443662547) (lf 108858899480612) (lf 16443662547) (lf 16443662547)) (lf 756694357796782104)) (node (node (lf 1315079681447624741) (lf 1098953083654127624) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 112713566560397) (lf 1071964470836232212) (lf 112713566560397) (lf 112713566560397)) (node (lf 114852675792889672121417788) (lf 130849266565158) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (lf 1116985077504344104)) (node (node (lf 16174686381) (lf 891789696731217932) (lf 16174686381) (lf 16174686381)) (node (lf 65427317907527) (lf 882787994900512790) (lf 65427317907527) (lf 65427317907527)) (node (lf 3178789) (lf 134148204101682) (lf 3178789) (lf 3178789)) (lf 963877535123947578)))) (node (node (node (node (lf 1335443) (lf 981896879892283468) (lf 1335443) (lf 1335443)) (node (lf 134153036562613) (lf 945832893065019404) (lf 134153036562613) (lf 134153036562613)) (node (lf 5973385289) (lf 909809595349286934) (lf 5973385289) (lf 5973385289)) (node (lf 3359035) (lf 9002956971651933814852) (lf 3359035) (lf 3359035))) (node (node (lf 927837190414786698) (lf 1071934784021995534) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 8389107741) (lf 78072573624334) (lf 8389107741) (lf 8389107741)) (node (lf 16712081577) (lf 1098962979259252762) (lf 16712081577) (lf 16712081577)) (lf 3473785)) (node (node (lf 102815008792731) (lf 693629112224530440) (lf 102815008792731) (lf 102815008792731)) (node (lf 47834058006599) (lf 84665214124052) (lf 47834058006599) (lf 47834058006599)) (node (lf 69827109511255) (lf 1099009158747635748) (lf 69827109511255) (lf 69827109511255)) (lf 756694358065217564)) (node (node (lf 33538124898341) (lf 945830695786921992) (lf 33538124898341) (lf 33538124898341)) (node (lf 1071970524325265550) (lf 693636808537489430) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 140204511772862) (lf 1107993268392067114) (lf 140204511772862) (lf 140204511772862)) (lf 900815593925050414))) (node (node (node (lf 581671) (lf 1117009266760155220) (lf 581671) (lf 581671)) (node (lf 135252682399894) (lf 8781541968785162420236) (lf 135252682399894) (lf 135252682399894)) (node (lf 104576584825608357357961290) (lf 891797393312612378) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3539273) (lf 9002956972751445442630) (lf 3539273) (lf 3539273))) (node (node (lf 11879456905) (lf 630578715964833800) (lf 11879456905) (lf 11879456905)) (node (lf 4228309039) (lf 909805195020812302) (lf 4228309039) (lf 4228309039)) (node (lf 7315497005) (lf 107756703268900) (lf 7315497005) (lf 7315497005)) (lf 3383707)) (node (node (lf 103914386186381) (lf 74774038741000) (lf 103914386186381) (lf 103914386186381)) (node (lf 13490512009) (lf 3355754516) (lf 13490512009) (lf 13490512009)) (node (lf 13872528070710259286072) (lf 130849266090022) (lf 13872528070710259286072) (lf 13872528070710259286072)) (lf 756694358199435294)) (node (node (lf 25841409253391) (lf 639588116256112652) (lf 25841409253391) (lf 25841409253391)) (node (lf 185823505580115) (lf 891795194289356822) (lf 185823505580115) (lf 185823505580115)) (node (lf 3375377) (lf 1126015363751493674) (lf 3375377) (lf 3375377)) (lf 954862087988478004))) (node (node (node (lf 10403029131) (lf 1117024659922944112) (lf 10403029131) (lf 10403029131)) (node (lf 12416622761) (lf 1098956382188765198) (lf 12416622761) (lf 12416622761)) (node (lf 8389369941) (lf 882790193923702810) (lf 8389369941) (lf 8389369941)) (node (lf 3375445) (lf 1126034055449444460) (lf 3375445) (lf 3375445))) (node (node (lf 3691241495) (lf 639585917232857096) (lf 3691241495) (lf 3691241495)) (node (lf 9371806279240076607646) (lf 9002893891570336563214) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1144046262788374702) (lf 135247849472036) (lf 1144046262788374702) (lf 1144046262788374702)) (lf 918823943845543952)) (node (node (lf 87421510402190) (lf 909801896485928968) (lf 87421510402190) (lf 87421510402190)) (node (lf 8634058124478159274122) (lf 134148203560980) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 140204713140411) (lf 1107994367903711270) (lf 140204713140411) (lf 140204713140411)) (lf 1144003926154002462)) (node (node (lf 3288703017) (lf 1098955282677137420) (lf 3288703017) (lf 3288703017)) (node (lf 14295908548) (lf 1107967979624382486) (lf 14295908548) (lf 14295908548)) (node (lf 3326235) (lf 1098987168514752562) (lf 3326235) (lf 3326235)) (lf 963877534855512118))) (node (node (node (lf 6346382602072256233604) (lf 9297996768450533867548) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 94905178124558541550600218) (lf 693632410490978318) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 778273) (lf 7305793443383040573466) (lf 778273) (lf 778273)) (lf 3285391)) (node (node (lf 84628054252200188107210772) (lf 1107960283042840584) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1614019) (lf 9224317870850037137422) (lf 1614019) (lf 1614019)) (node (lf 2007157) (lf 1126008766681628708) (lf 2007157) (lf 2007157)) (lf 878297595049787416)) (node (node (lf 3691372583) (lf 7748515291257270468616) (lf 3691372583) (lf 3691372583)) (node (lf 61028197556295) (lf 108858899480596) (lf 61028197556295) (lf 61028197556295)) (node (lf 139105000128700) (lf 1108016358136594470) (lf 139105000128700) (lf 139105000128700)) (lf 810742501865848876)) (node (node (lf 8855234388183685070992) (lf 1071933684510392332) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 103366625961301253300994070) (lf 82470620250134) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 3195179) (lf 1108019656671526962) (lf 3195179) (lf 3195179)) (lf 1116994973108994106)))) (node (node (node (node (lf 13221568645) (lf 1144026466477916236) (lf 13221568645) (lf 13221568645)) (node (lf 31339772796967) (lf 882782497342373900) (lf 31339772796967) (lf 31339772796967)) (node (lf 5973286937) (lf 9224317875248083648534) (lf 5973286937) (lf 5973286937)) (node (lf 3350935) (lf 1098986069003436100) (lf 3350935) (lf 3350935))) (node (node (lf 10035172900632860393480) (lf 882787998994300950) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 16980091067) (lf 78068681326606) (lf 16980091067) (lf 16980091067)) (node (lf 16644964520) (lf 2818883620) (lf 16644964520) (lf 16644964520)) (lf 3219847)) (node (node (lf 6862900449933387776138) (lf 7748326140072920563720) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 113263121064130) (lf 1125984577425457172) (lf 113263121064130) (lf 113263121064130)) (node (lf 1684412239320891446) (lf 3355787302) (lf 1684412239320891446) (lf 1684412239320891446)) (lf 819744752848519196)) (node (node (lf 59926403915789) (lf 9224317867551502254088) (lf 59926403915789) (lf 59926403915789)) (node (lf 1695889) (lf 7305604289999667413014) (lf 1695889) (lf 1695889)) (node (lf 1056893) (lf 108858899480618) (lf 1056893) (lf 1056893)) (lf 954858789453594670))) (node (node (node (lf 40133852274697) (lf 981902379597906006) (lf 40133852274697) (lf 40133852274697)) (node (lf 3825655833) (lf 8781559983183671934988) (lf 3825655833) (lf 3825655833)) (node (lf 138003407855771) (lf 1098962979258662938) (lf 138003407855771) (lf 138003407855771)) (node (lf 3293515) (lf 1098987168515063878) (lf 3293515) (lf 3293515))) (node (node (lf 14161240211) (lf 630578717978099720) (lf 14161240211) (lf 14161240211)) (node (lf 8523341871) (lf 1107963581577904142) (lf 8523341871) (lf 8523341871)) (node (lf 69826572574767) (lf 7248101412) (lf 69826572574767) (lf 69826572574767)) (lf 3506559)) (node (node (lf 12617752716) (lf 1125974681820889096) (lf 12617752716) (lf 12617752716)) (node (lf 13490495625) (lf 115454224154644) (lf 13490495625) (lf 13490495625)) (node (lf 16712114361) (lf 891820483057057830) (lf 16712114361) (lf 16712114361)) (lf 819744752982736926)) (node (node (lf 91277957943850287122169870) (lf 8781289767206029213708) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8929188018558074372242) (lf 1071939182068531222) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 3490065) (lf 1126030756914511914) (lf 3490065) (lf 3490065)) (lf 981883685752750132))) (node (node (node (lf 13624369291) (lf 1144050655733727352) (lf 13624369291) (lf 13624369291)) (node (lf 16711622825) (lf 675618011981463566) (lf 16711622825) (lf 16711622825)) (node (lf 8389369885) (lf 84669643440154) (lf 8389369885) (lf 8389369885)) (lf 3359067)) (node (node (lf 118208171548823) (lf 639585921125171208) (lf 118208171548823) (lf 118208171548823)) (node (lf 499769) (lf 7748524301755060109326) (lf 499769) (lf 499769)) (node (lf 13577380161132323242032) (lf 945863679390810148) (lf 13577380161132323242032) (lf 13577380161132323242032)) (lf 963877532305375248)) (node (node (lf 270367) (lf 1107960283043020808) (lf 270367) (lf 270367)) (node (lf 51132458688525) (lf 108856349179924) (lf 51132458688525) (lf 51132458688525)) (node (lf 9372081034555501134010) (lf 1071967769371164710) (lf 9372081034555501134010) (lf 9372081034555501134010)) (lf 819747502097350696)) (node (node (lf 7583703081) (lf 693631311247785996) (lf 7583703081) (lf 7583703081)) (node (lf 1761367) (lf 891795194289405974) (lf 1761367) (lf 1761367)) (node (lf 3473693) (lf 111057922768946) (lf 3473693) (lf 3473693)) (lf 1116992774085738550))) (node (node (node (lf 1171471) (lf 6862999537914772619308) (lf 1171471) (lf 1171471)) (node (lf 137451705696443) (lf 7453178238191565750286) (lf 137451705696443) (lf 137451705696443)) (node (lf 1925283) (lf 9224254827052323602458) (lf 1925283) (lf 1925283)) (lf 3408241)) (node (node (lf 101165338640520) (lf 675614713446580232) (lf 101165338640520) (lf 101165338640520)) (node (lf 1613893) (lf 9003083042754686468110) (lf 1613893) (lf 1613893)) (node (lf 66528305913909) (lf 1098989367538040868) (lf 66528305913909) (lf 66528305913909)) (lf 878304192119652376)) (node (node (lf 22542605918217) (lf 9076680864566774104072) (lf 22542605918217) (lf 22542605918217)) (node (lf 12322920488879339945998) (lf 111057922768916) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 2089087) (lf 108856349179946) (lf 2089087) (lf 2089087)) (lf 918828892922937388)) (node (node (lf 168229171806259) (lf 76969169698828) (lf 168229171806259) (lf 168229171806259)) (node (lf 118211661586583) (lf 7305793441184017317910) (lf 118211661586583) (lf 118211661586583)) (node (lf 3326251) (lf 8781541999571487998020) (lf 3326251) (lf 3326251)) (lf 918844288233209928)))) (node (node (node (node (lf 188425) (lf 981897979403911246) (lf 188425) (lf 188425)) (node (lf 65424633258007) (lf 1125976880844259340) (lf 65424633258007) (lf 65424633258007)) (node (lf 51133398278171) (lf 9003083047152732979222) (lf 51133398278171) (lf 51133398278171)) (node (lf 3473729) (lf 9224480030123436720196) (lf 3473729) (lf 3473729))) (node (node (lf 79724190736521) (lf 108856349065249) (lf 79724190736521) (lf 79724190736521)) (node (lf 12684992669) (lf 78072573640718) (lf 12684992669) (lf 12684992669)) (node (lf 16040943819) (lf 111055640772644) (lf 16040943819) (lf 16040943819)) (lf 3375485)) (node (node (lf 1286173) (lf 9224065665972369047560) (lf 1286173) (lf 1286173)) (node (lf 40136939708425) (lf 107756703219732) (lf 40136939708425) (lf 40136939708425)) (node (lf 136905775308983) (lf 115454224187430) (lf 136905775308983) (lf 136905775308983)) (lf 927831143905607708)) (node (node (lf 11812577420) (lf 9003083039456151584776) (lf 11812577420) (lf 11812577420)) (node (lf 1974473) (lf 8781343815899115896854) (lf 1974473) (lf 1974473)) (node (lf 3449251) (lf 1126008766681628714) (lf 3449251) (lf 3449251)) (lf 1116988376039227438))) (node (node (node (lf 92919001391241) (lf 1135024764781297750) (lf 92919001391241) (lf 92919001391241)) (node (lf 8120639541) (lf 1098955282677858316) (lf 8120639541) (lf 8120639541)) (node (lf 137453652033690) (lf 882790193923670042) (lf 137453652033690) (lf 137453652033690)) (node (lf 3359055) (lf 9076743951245441122378) (lf 3359055) (lf 3359055))) (node (node (lf 46732801155093) (lf 7748263089678137262088) (lf 46732801155093) (lf 46732801155093)) (node (lf 12819325087) (lf 909805195020877838) (lf 12819325087) (lf 12819325087)) (node (lf 1648386740299874350) (lf 137447141097508) (lf 1648386740299874350) (lf 1648386740299874350)) (lf 734173610343907344)) (node (node (lf 86441664234464075638292494) (lf 909801896485896200) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 181424653697099) (lf 135247849373716) (lf 181424653697099) (lf 181424653697099)) (node (lf 69827377979451) (lf 1071964470836232230) (lf 69827377979451) (lf 69827377979451)) (lf 918823944785068062)) (node (node (lf 130854635831471) (lf 76968364245004) (lf 130854635831471) (lf 130854635831471)) (node (lf 48933972369429) (lf 82466727837718) (lf 48933972369429) (lf 48933972369429)) (node (lf 3375385) (lf 107759387836466) (lf 3375385) (lf 3375385)) (lf 1144013272338382900))) (node (node (node (lf 42334217707533) (lf 7600743184681767469072) (lf 42334217707533) (lf 42334217707533)) (node (lf 67624059232307) (lf 7305586271203111387150) (lf 67624059232307) (lf 67624059232307)) (node (lf 6376087583) (lf 882790193923768346) (lf 6376087583) (lf 6376087583)) (lf 3375457)) (node (node (lf 963857191877664914) (lf 693629111150739464) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 96718788214909369626001440) (lf 9076689875064563744782) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 16175194289) (lf 1107993268392067108) (lf 16175194289) (lf 16175194289)) (lf 1134996725959720976)) (node (node (lf 29140078370853) (lf 909801896485994504) (lf 29140078370853) (lf 29140078370853)) (node (lf 12249052438445024641036) (lf 134148203626516) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 68727732084845) (lf 1071972167417741350) (lf 68727732084845) (lf 68727732084845)) (lf 927833893154439208)) (node (node (lf 11879702673) (lf 76968364376076) (lf 11879702673) (lf 11879702673)) (node (lf 65426915254295) (lf 1071939182068580374) (lf 65426915254295) (lf 65426915254295)) (node (lf 3440927) (lf 1126010965704917042) (lf 3440927) (lf 3440927)) (lf 918836589504331834))) (node (node (node (lf 3154370575) (lf 9297996781644673400884) (lf 3154370575) (lf 3154370575)) (node (lf 4094124085) (lf 9224065669270903930894) (lf 4094124085) (lf 4094124085)) (node (lf 133056612024482) (lf 9002902905366661087258) (lf 133056612024482) (lf 133056612024482)) (lf 3506545)) (node (node (lf 12349284488) (lf 7305586267904576503816) (lf 12349284488) (lf 12349284488)) (node (lf 117111747322053) (lf 82466190835732) (lf 117111747322053) (lf 117111747322053)) (node (lf 139104933028021) (lf 1071972167417741348) (lf 139104933028021) (lf 139104933028021)) (lf 954852741401444376)) (node (node (lf 101166882300040) (lf 891787500258377736) (lf 101166882300040) (lf 101166882300040)) (node (lf 13893197967) (lf 1071972167417741332) (lf 13893197967) (lf 13893197967)) (node (lf 115457138711704186634616894) (lf 130849266090026) (lf 115457138711704186634616894) (lf 115457138711704186634616894)) (lf 981879287706239020)) (node (node (lf 33538661834773) (lf 76973062012940) (lf 33538661834773) (lf 33538661834773)) (node (lf 118211594469526) (lf 9076680872263355498518) (lf 118211594469526) (lf 118211594469526)) (node (lf 3195187) (lf 7748542345840383574084) (lf 3195187) (lf 3195187)) (lf 981894680869027912))))) (node (node (node (node (node (lf 1204363) (lf 927853684363739212) (lf 1204363) (lf 1204363)) (node (lf 64324987297813) (lf 882782497342308364) (lf 64324987297813) (lf 64324987297813)) (node (lf 5973401673) (lf 9076689879462610255894) (lf 5973401673) (lf 5973401673)) (node (lf 3391797) (lf 9224281871739832057924) (lf 3391797) (lf 3391797))) (node (node (lf 113811198828687) (lf 693632416597884942) (lf 113811198828687) (lf 113811198828687)) (node (lf 8389107765) (lf 891790796242845710) (lf 8389107765) (lf 8389107765)) (node (lf 958501) (lf 9224281848650087874586) (lf 958501) (lf 958501)) (lf 3408249)) (node (node (lf 50031738740763) (lf 9224047651573859532808) (lf 50031738740763) (lf 50031738740763)) (node (lf 954873085387358340) (lf 1071939182068416532) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1117027414004367540) (lf 134148204101668) (lf 1117027414004367540) (lf 1117027414004367540)) (lf 1134996726496591896)) (node (node (lf 1417261) (lf 909801898767892488) (lf 1417261) (lf 1417261)) (node (lf 113813078204559) (lf 137447141638164) (lf 113813078204559) (lf 113813078204559)) (node (lf 140204578824383) (lf 945863679390810154) (lf 140204578824383) (lf 140204578824383)) (lf 810743601377476654))) (node (node (node (lf 581647) (lf 963886879429279828) (lf 581647) (lf 581647)) (node (lf 104465954168982) (lf 7453376395475658784780) (lf 104465954168982) (lf 104465954168982)) (node (lf 50033349713947) (lf 84665214205978) (lf 50033349713947) (lf 50033349713947)) (node (lf 3211591) (lf 9224281872839343685702) (lf 3211591) (lf 3211591))) (node (node (lf 97316510998665) (lf 135247849472033) (lf 97316510998665) (lf 97316510998665)) (node (lf 4228341815) (lf 78068681359374) (lf 4228341815) (lf 4228341815)) (node (lf 68727060930637) (lf 135247849373732) (lf 68727060930637) (lf 68727060930637)) (lf 3506557)) (node (node (lf 85837127663781805736280084) (lf 891787497707962376) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 13490512069) (lf 130849265975316) (lf 13490512069) (lf 13490512069)) (node (lf 1144050111280234678) (lf 111055640870950) (lf 1144050111280234678) (lf 1144050111280234678)) (lf 1116982328255512604)) (node (node (lf 26941189349391) (lf 639588115316588556) (lf 26941189349391) (lf 26941189349391)) (node (lf 50033618231379) (lf 82466190950422) (lf 50033618231379) (lf 50033618231379)) (node (lf 3244301) (lf 1126010965704917034) (lf 3244301) (lf 3244301)) (lf 900818892459933748))) (node (node (node (lf 900812294115631236) (lf 1135026963804553306) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 12416639145) (lf 78068681179150) (lf 12416639145) (lf 12416639145)) (node (lf 8389369947) (lf 1107970178647638042) (lf 8389369947) (lf 8389369947)) (node (lf 3277139) (lf 9224480033421971603530) (lf 3277139) (lf 3277139))) (node (node (lf 30238650343447) (lf 639585916293333000) (lf 30238650343447) (lf 30238650343447)) (node (lf 12819226783) (lf 7453367389375915655182) (lf 12819226783) (lf 12819226783)) (node (lf 140203773485263) (lf 7248166948) (lf 140203773485263) (lf 140203773485263)) (lf 819744752043212816)) (node (node (lf 105014032031895) (lf 74770146476040) (lf 105014032031895) (lf 105014032031895)) (node (lf 129207314800843) (lf 111055640805396) (lf 129207314800843) (lf 129207314800843)) (node (lf 140204713140467) (lf 945864778902454310) (lf 140204713140467) (lf 140204713140467)) (lf 1080953531370700830)) (node (node (lf 3288719401) (lf 909804095509004300) (lf 3288719401) (lf 3288719401)) (node (lf 102762974726248130400632852) (lf 82470620151830) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3244315) (lf 945864778902454322) (lf 3244315) (lf 3244315)) (lf 927848737836482614))) (node (node (node (lf 112710479126669) (lf 7896026202248525037592) (lf 112710479126669) (lf 112710479126669)) (node (lf 67623924883483) (lf 9076473702282449567758) (lf 67623924883483) (lf 67623924883483)) (node (lf 6375989279) (lf 1098962979258777626) (lf 6375989279) (lf 6375989279)) (lf 3514795)) (node (node (lf 13745439023113) (lf 891787497707831304) (lf 13745439023113) (lf 13745439023113)) (node (lf 1548465) (lf 9224281842053018107918) (lf 1548465) (lf 1548465)) (node (lf 16846348531) (lf 1071965570347876388) (lf 16846348531) (lf 16846348531)) (lf 774708756306296856)) (node (node (lf 30239724216359) (lf 1125974681821003784) (lf 30239724216359) (lf 30239724216359)) (node (lf 13758931085) (lf 1126007667169984532) (lf 13758931085) (lf 13758931085)) (node (lf 114852675792886373586534460) (lf 134148204101670) (lf 114852675792886373586534460) (lf 114852675792886373586534460)) (lf 1134999476013858856)) (node (node (lf 11879653521) (lf 909804095509135372) (lf 11879653521) (lf 11879653521)) (node (lf 52232641372183) (lf 891795194289471510) (lf 52232641372183) (lf 52232641372183)) (node (lf 3211559) (lf 137447141638194) (lf 3211559) (lf 3211559)) (lf 981886984287633466)))) (node (node (node (node (lf 1597587) (lf 1080976071694614604) (lf 1597587) (lf 1597587)) (node (lf 16376070325) (lf 76973062045708) (lf 16376070325) (lf 16376070325)) (node (lf 8120901717) (lf 9224281846451064619030) (lf 8120901717) (lf 8120901717)) (node (lf 3391803) (lf 9076743947946906239044) (lf 3391803) (lf 3391803))) (node (node (lf 927837191354310794) (lf 1071934785297694734) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 12685107381) (lf 1071934784022020110) (lf 12685107381) (lf 12685107381)) (node (lf 16174882985) (lf 1125984577426128922) (lf 16174882985) (lf 16174882985)) (lf 3506553)) (node (node (lf 120407194837147) (lf 693629112761401352) (lf 120407194837147) (lf 120407194837147)) (node (lf 5839118407) (lf 84665750994964) (lf 5839118407) (lf 5839118407)) (node (lf 69827109511223) (lf 1108016358136594468) (lf 69827109511223) (lf 69827109511223)) (lf 774708756574732316)) (node (node (lf 24741897609229) (lf 8781596009781667708936) (lf 24741897609229) (lf 24741897609229)) (node (lf 1695949) (lf 693636808805924886) (lf 1695949) (lf 1695949)) (node (lf 140204511707326) (lf 1126007667169984554) (lf 140204511707326) (lf 140204511707326)) (lf 918829992434565166))) (node (node (node (lf 1122313) (lf 1135023665269669972) (lf 1122313) (lf 1122313)) (node (lf 1515577) (lf 9002902897670079692812) (lf 1515577) (lf 1515577)) (node (lf 104576584825608357357961242) (lf 909811792090529818) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3162443) (lf 9076743949046417866822) (lf 3162443) (lf 3162443))) (node (node (lf 792713258540826760) (lf 630578717038575624) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 4228309023) (lf 78072573673486) (lf 4228309023) (lf 4228309023)) (node (lf 68726792233005) (lf 108856349114404) (lf 68726792233005) (lf 68726792233005)) (lf 3408255)) (node (node (lf 10537353356) (lf 1071931485487136776) (lf 10537353356) (lf 10537353356)) (node (lf 13490512009) (lf 107756703236116) (lf 13490512009) (lf 13490512009)) (node (lf 13872528070710125068344) (lf 134148203626534) (lf 13872528070710125068344) (lf 13872528070710125068344)) (lf 774708756708950046)) (node (node (lf 61026049810471) (lf 7231763265011608305676) (lf 61026049810471) (lf 61026049810471)) (node (lf 185823505596499) (lf 909809593067274262) (lf 185823505596499) (lf 185823505596499)) (node (lf 3408145) (lf 130849266565162) (lf 3408145) (lf 3408145)) (lf 954870335466537012))) (node (node (node (lf 13624254603) (lf 1135039058432458864) (lf 13624254603) (lf 13624254603)) (node (lf 12416622745) (lf 1125977980355641358) (lf 12416622745) (lf 12416622745)) (node (lf 6241820701) (lf 891797393312661530) (lf 6241820701) (lf 6241820701)) (node (lf 3359063) (lf 9076897093423981297774) (lf 3359063) (lf 3359063))) (node (node (lf 5838725143) (lf 7231763262812585050120) (lf 5838725143) (lf 5838725143)) (node (lf 516157) (lf 9076680867865308987406) (lf 516157) (lf 516157)) (node (lf 1080995317913600174) (lf 137447141163044) (lf 1080995317913600174) (lf 1080995317913600174)) (lf 927831143100301328)) (node (node (lf 104464276209814) (lf 945830694041763848) (lf 104464276209814) (lf 104464276209814)) (node (lf 1679437) (lf 135247849406484) (lf 1679437) (lf 1679437)) (node (lf 139105067032763) (lf 1126008766681628710) (lf 139105067032763) (lf 139105067032763)) (lf 774711505823563816)) (node (node (lf 3288702993) (lf 7305586270103599759372) (lf 3288702993) (lf 3288702993)) (node (lf 16376307922) (lf 1125982378402299926) (lf 16376307922) (lf 16376307922)) (node (lf 3375389) (lf 1107994367903711282) (lf 3375389) (lf 3375389)) (lf 981884785264377910))) (node (node (node (lf 7526974222789667537028) (lf 7822338307344378200092) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 138001394393243) (lf 693632410759413774) (lf 138001394393243) (lf 138001394393243)) (node (lf 12987084340327049003040) (lf 7453367395972985421850) (lf 12987084340327049003040) (lf 12987084340327049003040)) (lf 3309935)) (node (node (lf 84628054252200188107210760) (lf 1125974681820758024) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1630403) (lf 1071934784022609934) (lf 1630403) (lf 1630403)) (node (lf 68727597867093) (lf 945866977925742628) (lf 68727597867093) (lf 68727597867093)) (lf 810737553325326360)) (node (node (lf 1324087980348211239) (lf 882780301003620360) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 43435743043599) (lf 1098987168514752532) (lf 43435743043599) (lf 43435743043599)) (node (lf 139105000128700) (lf 1126030756914511910) (lf 139105000128700) (lf 139105000128700)) (lf 819749701120606252)) (node (node (lf 32439284441139) (lf 1098955282677268492) (lf 32439284441139) (lf 32439284441139)) (node (lf 103367511432038939215151126) (lf 1071939182068645910) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3244331) (lf 7453376426261984362564) (lf 3244331) (lf 3244331)) (lf 1135009371618508858)))) (node (node (node (node (lf 13221601413) (lf 954876381639639118) (lf 13221601413) (lf 13221601413)) (node (lf 34638307680295) (lf 891789696731332620) (lf 34638307680295) (lf 34638307680295)) (node (lf 8120901657) (lf 1098960780235997206) (lf 8120901657) (lf 8120901657)) (node (lf 3375425) (lf 9003083072441500418116) (lf 3375425) (lf 3375425))) (node (node (lf 10035244966473436872716) (lf 1107967979624341526) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 12685058221) (lf 882783596853903374) (lf 12685058221) (lf 12685058221)) (node (lf 16107765928) (lf 3355754532) (lf 16107765928) (lf 16107765928)) (lf 3244411)) (node (node (lf 8043492070650799079562) (lf 693629116653715464) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 117661167575234) (lf 2550431764) (lf 117661167575234) (lf 117661167575234)) (node (lf 1684415537855774774) (lf 107756703268902) (lf 1684415537855774774) (lf 1684415537855774774)) (lf 837759151358033948)) (node (node (lf 90673421238059478307602444) (lf 1098953083654602760) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1679561) (lf 7453178242589612261398) (lf 1679561) (lf 1679561)) (node (lf 1056889) (lf 1071965570347876394) (lf 1056889) (lf 1056889)) (lf 963865988708352046))) (node (node (node (lf 40134926016521) (lf 1080981569252753494) (lf 40134926016521) (lf 40134926016521)) (node (lf 8120639543) (lf 945832894810177548) (lf 8120639543) (lf 8120639543)) (node (lf 138003407790235) (lf 1107970178647621658) (lf 138003407790235) (lf 138003407790235)) (node (lf 3342667) (lf 1126008766681940038) (lf 3342667) (lf 3342667))) (node (node (lf 115459056910483) (lf 7231754255613330292744) (lf 115459056910483) (lf 115459056910483)) (node (lf 8523341855) (lf 1125977980355821582) (lf 8523341855) (lf 8523341855)) (node (lf 62129856700463) (lf 130849266024484) (lf 62129856700463) (lf 62129856700463)) (lf 3539327)) (node (node (lf 1302559) (lf 74770146443272) (lf 1302559) (lf 1302559)) (node (lf 1646729) (lf 7248068628) (lf 1646729) (lf 1646729)) (node (lf 136905708437688) (lf 909834881834975270) (lf 136905708437688) (lf 136905708437688)) (lf 837759151492251678)) (node (node (lf 131403519221903) (lf 9002650696090946486284) (lf 131403519221903) (lf 131403519221903)) (node (lf 8929206032956583854226) (lf 1098960780235407382) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 3522833) (lf 891820483057057842) (lf 3522833) (lf 3522833)) (lf 1080962877555081268))) (node (node (node (lf 1155085) (lf 1144052854756982908) (lf 1155085) (lf 1155085)) (node (lf 16711622809) (lf 675618012249899022) (lf 16711622809) (lf 16711622809)) (node (lf 6376087639) (lf 1071941381091835930) (lf 6376087639) (lf 6376087639)) (lf 3391835)) (node (node (lf 118209782161559) (lf 8781289765007005958152) (lf 118209782161559) (lf 118209782161559)) (node (lf 499761) (lf 891790798793261070) (lf 499761) (lf 499761)) (node (lf 1657395039200722992) (lf 107759387836452) (lf 1657395039200722992) (lf 1657395039200722992)) (lf 981874338628845584)) (node (node (lf 270365) (lf 1125974681820938248) (lf 270365) (lf 270365)) (node (lf 59928551710733) (lf 111055640870932) (lf 59928551710733) (lf 59928551710733)) (node (lf 9298289549712696230074) (lf 1098989367538040870) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 837761900606865448)) (node (node (lf 7583703057) (lf 693631311784656908) (lf 7583703057) (lf 7583703057)) (node (lf 48934106587207) (lf 909809593067323414) (lf 48934106587207) (lf 48934106587207)) (node (lf 3490077) (lf 1071967769371164722) (lf 3490077) (lf 3490077)) (lf 1135007172595253302))) (node (node (node (lf 25840603766799) (lf 9297969755648862617644) (lf 25840603766799) (lf 25840603766799)) (node (lf 137451571470490) (lf 693632415188598798) (lf 137451571470490) (lf 137451571470490)) (node (lf 1990851) (lf 7453376403172240179226) (lf 1990851) (lf 1990851)) (lf 3441009)) (node (node (lf 10268885128) (lf 675614713715015688) (lf 10268885128) (lf 10268885128)) (node (lf 46734412161093) (lf 9076870019049658892302) (lf 46734412161093) (lf 46734412161093)) (node (lf 8389566517) (lf 1107996566926999588) (lf 8389566517) (lf 8389566517)) (lf 900809545872900120)) (node (node (lf 10920724719606218145828) (lf 9224254817156718952456) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 12322920488879339913230) (lf 1071967769371164692) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 69827243729007) (lf 111055640870954) (lf 69827243729007) (lf 69827243729007)) (lf 927836092177694764)) (node (node (lf 1482805) (lf 882782497342275596) (lf 1482805) (lf 1482805)) (node (lf 135804116164759) (lf 7453367393773962166294) (lf 135804116164759) (lf 135804116164759)) (node (lf 3457325) (lf 9002902928456405270596) (lf 3457325) (lf 3457325)) (lf 927851485340483656)))) (node (node (node (node (lf 319497) (lf 1080977171206242382) (lf 319497) (lf 319497)) (node (lf 65424633159703) (lf 7305793435686459179020) (lf 65424633159703) (lf 65424633159703)) (node (lf 67626206978123) (lf 9076870023447705403414) (lf 67626206978123) (lf 67626206978123)) (node (lf 3506497) (lf 7748542346939895201862) (lf 3506497) (lf 3506497))) (node (node (lf 97316511015053) (lf 108860308766756) (lf 97316511015053) (lf 97316511015053)) (node (lf 16980091053) (lf 1071934784022036494) (lf 16980091053) (lf 16980091053)) (node (lf 16846250187) (lf 115454224154660) (lf 16846250187) (lf 16846250187)) (lf 3391869)) (node (node (lf 15944730714125) (lf 74769341120520) (lf 15944730714125) (lf 15944730714125)) (node (lf 48933166964745) (lf 108856349065236) (lf 48933166964745) (lf 48933166964745)) (node (lf 140204310192311) (lf 7248101414) (lf 140204310192311) (lf 140204310192311)) (lf 954852741669879836)) (node (node (lf 103365905588364) (lf 9076870015751124008968) (lf 103365905588364) (lf 103365905588364)) (node (lf 1646737) (lf 9002704744784033169430) (lf 1646737) (lf 1646737)) (node (lf 3482023) (lf 945866977925742634) (lf 3482023) (lf 3482023)) (lf 1135002774548742190))) (node (node (node (lf 110511187435657) (lf 1144031964036055126) (lf 110511187435657) (lf 110511187435657)) (node (lf 3825541145) (lf 1107962482066817036) (lf 3825541145) (lf 3825541145)) (node (lf 137453651968154) (lf 909811792090546202) (lf 137453651968154) (lf 137453651968154)) (node (lf 3440975) (lf 1071967769371443274) (lf 3440975) (lf 3440975))) (node (node (lf 46732801187861) (lf 630578721870413832) (lf 46732801187861) (lf 46732801187861)) (node (lf 17114325179) (lf 78072573739022) (lf 17114325179) (lf 17114325179)) (node (lf 140203907735787) (lf 107756703334436) (lf 140203907735787) (lf 140203907735787)) (lf 756694357259911184)) (node (node (lf 86441664369572614550798358) (lf 945830694041731080) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 181425459003467) (lf 137447141064724) (lf 181425459003467) (lf 181425459003467)) (node (lf 68727731871803) (lf 1098986069003108390) (lf 68727731871803) (lf 68727731871803)) (lf 927831144039825438)) (node (node (lf 130853696299150) (lf 76968632680460) (lf 130853696299150) (lf 130853696299150)) (node (lf 64327135158341) (lf 882787994900414486) (lf 64327135158341) (lf 64327135158341)) (node (lf 3408153) (lf 1071964470836232242) (lf 3408153) (lf 3408153)) (lf 837769597188259894))) (node (node (node (lf 42334217805837) (lf 7822122127965194256400) (lf 42334217805837) (lf 42334217805837)) (node (lf 34638576115755) (lf 7453160223793056235534) (lf 34638576115755) (lf 34638576115755)) (node (lf 6376054863) (lf 891797393312727066) (lf 6376054863) (lf 6376054863)) (lf 3408225)) (node (node (lf 963870386017198226) (lf 74769206771720) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 1564861) (lf 9224263827654508593166) (lf 1564861) (lf 1564861)) (node (lf 1974449) (lf 1126007667169984548) (lf 1974449) (lf 1974449)) (lf 1144003925214478352)) (node (node (lf 3020234789) (lf 945830694041829384) (lf 3020234789) (lf 3020234789)) (node (lf 12249124504285601103884) (lf 891820483057057812) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 114852675792889672658419804) (lf 1098993765584617510) (lf 114852675792889672658419804) (lf 114852675792889672658419804)) (lf 963862690173468712)) (node (node (lf 16174686383) (lf 76968632811532) (lf 16174686383) (lf 16174686383)) (node (lf 65426781003847) (lf 1098960780235456534) (lf 65426781003847) (lf 65426781003847)) (node (lf 3473695) (lf 115455969345586) (lf 3473695) (lf 3473695)) (lf 927843788759089210))) (node (node (node (lf 43433863667727) (lf 8043735281518988918842) (lf 43433863667727) (lf 43433863667727)) (node (lf 4094124077) (lf 78067876003854) (lf 4094124077) (lf 4094124077)) (node (lf 958573) (lf 9076689881661633511450) (lf 958573) (lf 958573)) (lf 3539313)) (node (node (lf 1269787) (lf 7453160220494521352200) (lf 1269787) (lf 1269787)) (node (lf 117111747289221) (lf 882787994900283412) (lf 117111747289221) (lf 117111747289221)) (node (lf 136905641074869) (lf 1098993765584617508) (lf 136905641074869) (lf 136905641074869)) (lf 963859940656201752)) (node (node (lf 32438747504683) (lf 8781541966586139164680) (lf 32438747504683) (lf 32438747504683)) (node (lf 16040714439) (lf 1098993765584617492) (lf 16040714439) (lf 16040714439)) (node (lf 115457138711704186097745982) (lf 134148203626538) (lf 115457138711704186097745982) (lf 115457138711704186097745982)) (lf 1080958479508570156)) (node (node (lf 64325524299827) (lf 1071933684510408716) (lf 64325524299827) (lf 64325524299827)) (node (lf 135254360342678) (lf 9224254824853300346902) (lf 135254360342678) (lf 135254360342678)) (node (lf 3227955) (lf 909834884116725828) (lf 3227955) (lf 3227955)) (lf 1080973872671359048))))))
set_option maxRecDepth 524288 in
private def p31429 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xdac18a4ee384c21922770c5a10d693afe27181f50cf7096433d486380a202c4008431186220cf418d834f060921861778ef88d5b109c130834103ea1a8630286368d17109c1d7468389aa19e4330467b8a2e0ebc2ba84190ab119960ab86648257055c095466d848e3afa334c4111dd9199e43088628cc7165c780465b82b23c22311c5951e1918562cb8ee08a5f165c297452d8b2e14b2094c1570251049e0ab8126824b055c092457d8b2615f22bfc5930afd15e62c985788af7164c2bd409582b60252295c5970a5515862ca85608137056c04d409782b6025a26cc59909b103b60ac80ec81df056407745638b2a158a2b3c5950acd157e2ca855e8acb16542b244d58b321352309c6230c25178633385e08c0b185430245cd8c2a17322d5c6150b55172e32d85ca8b77196c2dd45a98cb616a2320c67b0c8117e633d85f88ca31a2c32846298d1618a2304c68b0c11195e35086568c771a8431d460f8d42183a32ac6ad0ca9172633685c88b4f1a0c2d3446f8cd211ba330c66308dd197e330846e8cbb197c237461f8cba11ba16ec61f05b9187630e82dc8d270bb4349413d82aa04f209fc155027d05060aa81408277055409d409982b602620a1c15502853abe0ad8f049ca71664771430585da0c121a4c2f106910c0e1768302876b0bcc1da46958b32394a180c2ed06010c5e1778316862b0bbc18a43b785e60eda1dcc2f307710d36178834c86970bc41a5468185da3b92035c29d00d519260fa86010305188616e846f1d5e188230bc61705b9191e1d786430c8e192434a866d0cb61a0431986030a2e14541a081f108ca15fc11e8eaa9e770b7431186209d3707d40c286019d36180279cc14501153cde025809d00e13cc61778f309e6b2eb46168f338162051476c431986322eb47898c2c9e630e2c18c430985da0cfc1d6834f07760c22797c38b1e253cb604e80889e2701447894f2b884a3ca61a08f279d220eba0e0c1b3036234620dfc1bf05c60702792c2ed10c93c8e0098ef89e4310a41d64f1f88520eba329c6410cf6194a34cc66d0d313c7620c83ae9e3710ac1a04f19831e060a78bc5451d060eba78ac0b1028a038a2fac5f50a8a185434d4f13828a023a335c6950cd539fe1ab81930c5b39fc0c145c58c5a1712788c035039e0164078466f89760cf431a866e9e1f0a842b844d78b32135a2b7c5010add3c3614685648b7b17642de4ee5802a3b92785c48b091a011a2d9c46f0b66050a190c40d05ee0c82784c40b019203b25aac203040e2d522dbc5b70c5b188c3164eed8176113c7764f078cfa16d633385b49e0b075c04b435d888a0d72095c45502563bfc2b34f0385de005419483049e030564121841701da170c2974eff8d4e175e33385d69dfb138423e45e385de11f22d1c5a30bc53a1674284d89df7099c0c14eed82b23bb277cc0b1009b013400845c18d16170230dc61b05b93b4676882dc81e30564078809b0b63170434585b08c17168c3054ef79d4204a22e1c68f0cce170a77ac05300213bce06b80fa82570a340954ee189e23b82778c46f012e167c33145b38bb219722cfc59f0b653bbe33985d98d5a1762776c0f10b7e04aa775c6950d013ba61d58e6703e13b9e2128eda9dcb0cd418245d18b4616da2dfc5d10d4216fa33cc59f0cf118ae346867b0c5519de314868b0ced17a62d185e89dc7075c26c4ee1850e159a34fc6a10d3d189632d86249dbf139423e4edd8b46171276dc2631cd13b66028811a9daf051408b4ed58bde1912769c3f51d9d21b605a8051002121ae21283ac90d321a4140827f10d521a6434828b10d93b462ce861a9d9f0bbc18c4ecd809a01c2765c29902613b1e2378ec70af93b262378e891d8f1aac32e4ec585e60ff2344c2dd0d12186a761c2931d830ae41754ebf8582089a1d9c3b308753af61748ebb85c206ea430c07b00f22182432c4e308f9218e431807710c9186630c82dc87670ecc1da84eb087d0c1e17683069d573aac16e4eb985da0c2275bc2ef00213ad610c8b3c9d67139c2904eb184c607d2757c5a30cd11a26296859d8b3a1a22750c46f0ba21a8432f46659d420492035c06b026516862d0866508dd17de2fb867b0d493ab616e8e891d57185c355c6ad0d55340e681842719f1181e35086069d5319142e3c6830b8d3a9e1328d729d4b139c23e4ea3852e0832750c5d705ba168430f4e9f857209ca689cd1308fe342a74ec5c91d3719b42f84e99869e0cf274bc33d1cbe060a74ac2ed08f93a4e19f8e918c621912306c6ad0c193a3e24d847c9d1b14c42924e8b8b06149a1aec33b06b916062c984650b013a262c985809d0f166426b8e8585ba19e433d861c9d07191434bc6830d2d193e356864e9d0319cc31ec6ad0c7939fe72f833e8d27012c349459b8b3617d273ec3411cbe0612318c6830c6139ee10d81f49cf30bc400b8365061139de08f81089ceb086c1ef8e689ce707cc73383ac9ce3196c3244e6f8cda191a736c327092539ae0d781809cd30ebc0fa8e678c92196c3014693802e0042061c11f018517ee2fd85e58d261792732c20303e5169634985a49cc719b43004e618c6a0d0272fc5f30c6b196c31a4e5d809602740464e5b832a0d5c031c11f00c539660098e5780960042313c6950c4d17be34185ee8bcf1a542f34e55835e0612729c1d509ad) (ReplayFast.packedGroup 6 0xac5d24f5b9ec6120c03384ad035e11fc64d8ca507923d6c0108307002a247a7b2c3c91ec93c76543869313c912ee130821d1d3512b603384831ec612042568c99035e128c1b58ed3062a3c745d544ad88fe019c2418f63095a12ea7bdc2611d353a6631b81931ef112ee7c18ca4895b06bc7bb84a280cf120c7b180671d32338c1b684a3035e327a251cf7b094612b425d81810ce3166c3384e998906019c64f84831ec6019c0d78e99030212042568f7d19a93a662f98635090233541938e99062a005c1b589e906ae3dea7b7c3351edd3e6e1fa8ed307220c5a7c8c4eb06623e427ccc29b0ae53e5e12585369f1b3e340374f9586560c5274cc3271d320c527c5c1831ee318040f94f6389063d8c7c58f951ee2120423f802d093613ac6688ce907923e2474a4f9580ce120c7c58f63045b00b4671422b845a0b841154f9384c239ea7c8c3b7060210641a7833e9f1f11fc5db4f8d853a066a7c5c48319463d3c0338c9f093613ac179847f194a0f2423e8f89800a3e1e18383971d713d8e24084831ec53e161e483069ec73d8c23f8f7f19b234347c1c3c91f030c9c18a838f06013dfe1958f589ec7019c66a80671ec633f27bac49709263db612a85369ecb3d941db4e9986d63a641824f6580063ae27abc4eb07713cd604f806c9e5f064c4f04f1d865e00744924ebf86823a4e74883ac8cf711fc548466b89363c921d4cf65067909c6748834080cf019c13883a9090612940d7866b09023dec1b5836d19a219ec18a466b8752019c1388483094a06bc74984ad094606042f685f30cd639c47ab84ba9d270d441ea83df19a20c5c33dc32f0cdf007c49244a5890233621d4cf5104e3019c79784831eda19ec79a83a91d2612942f98635067a0cfc1b5836d06e230b4543802900a22eb475f81451e2609c4045864783ba06f2252ce93035e06040c28259094a19bc1b68371150e191c19f80291d7d191e3198e6f00523c721d4c1af069e0d5c25684a3030217b42f9866b1ce212ec1b6833b13ca191c1d44f358cf60f7c1f18f751efe17cc2f886351cc60cf419f83710832109c5438f3504b239ec6604f7f835e0f7c1f18f75030206140c984a504b22794337801706e22a1c75f833f0c6639bc00f83ad124e0eec19a83069eeb0f7c1a786811eb919ee0d7867b1eea3df67bb8f7b867a19bc31b84a51ef3166c0c04f77864e3b927bac34f095a128c0c085ed0be619ac73884bb06760ea41dd832706013dce19383149edb120c7b68f71805a339a7b6c483064e3dc418a8f7303263db44f64f7386d60cf431b859b030206b41c08a8e9ee30d3c1ab8305002e27b27b2c6331cde0eaa797c0670906328c7b28c9b06da0f7c797833d0c6639bc7ad80210756247c1dd8f6f802a0c1a797cf5b1e5d3d96033848319460c9c18a8f2f1eca064c4ee8f6d802e3dae1c783049ecb0dac19e86370b3606040d8838114fd3cbe1a78357060a005c4ee467b87aa189a323c3bb002e3ae20d5c02111e9019e03381ab0052191c33d84831e5e12042568bab004a2a147b28259197e3da610d8e9a9ecb3a4c6158f3308323c9e793833e9e5f120c1ea83df09023344771c31707223b3a75fc419084e3cd2323c0290c8d22762f082dc8c8f00b4241867b0c8e06b40d18481095a2eac5428cd11d263afa323c1ad07aa0f7c323889c8cf700a433d489f86d604dc047467b805a120c24d889f1dc606042f685f31dd639c4240847f19b6138c65f821b0cf61922771c89d035a068c2408bab150a0e2c7898c2b197e086c7714ebf9e5e30aa44fc3d5113a0094323489d89023342323cecf0716120454241ab80ce06ac7b18483005a064c4f2801f124e0c661b386808357126c0338f630632120c258847f0356031410f802d074a14e4285889f113a33046748ebf0c923c940c0825904c2096c12f800d035a06946168647150e106476c8149045a100c3e541ab893606ac0168ebf8be2398c2f98e710bda3bac6608ce904363afa0d5c4b10a72060c0c081ad035606940168f649ecf16743584f6584b2227c44e8a871982086c12d82610c8e106479a4f1d950e3c7479a4f63864e3d627afc5e10c210c66241849b07aa0f7c1f186271ebe3d8c18c819313ca005c1884f638be617c47388e6308fe33a4792800519820c1c10d81f50776096413083ad08323cd47b0c025150d0c6631382ed030606040d181ad150e3304130838306313d7e1ea862707be120c19a8f5d803e249a7abc33b075d3d4e32086608c4f0c9c18b406789063d3c7ab84831936019c0c989dd002e3d6c188c3670609019e7ab8f530906326c24d8f5b08fe32942718f25001200140068c97060e0c141dd834f0756009c321864514fe189c2f786310622060c0c0833f06d6096413081a3083230940468557023215a403381349eb70cd4010891e9eaf120c7ab8f5986fe0c527abc3271e9d3d4e1ef8f531eab120c64d4f5387aa0c5c1938f5189063d3e2408c989e9b066c3c24f4b813a011a184c42706113d261a783bb1d713d1e79f8f409e8b05140444f438cf2135a79fc26f1e7d3d06271849b0ab2155c2c3856905d53cfe13882ea9e7b0a8409a4f0d8d0e1a7c2b1406181260182784c3411e0b0f541b58ece9e03109c18a831706d60f541a08e910d153a4e2138e930d153be614f85729ddb0f0c1028ee89dcb)) (q (ReplayFast.packedGroup 6 0x43ee187868aa1eb43d405a80b3173543e667d80b3176543de2ce90849fc30efc7f050f5982202c46444de5840e3792879c3c1077e2e0a76ecedd0d5143c610089cca1df080c1008b4c93e7347c0ca89f2a1db042c2e58602a18b081486250eb886e0d32874c245041523e601088f8a1cf009c0168a969b1f363c63a82611b85399e73383aea1cb027403650e384c2060a47cc02b11f143861e088de8d37181434d50df8336435286ed09f008d436e07c8042a1b3077417550d7858e053a86ac13100d9434e1fa8316a1a307940f58070852f0a5c0cd50cf851e0832866c337008d432e1648522a193404c03850c7852604c2862c26103e5430e22885a0a18329d453c836d14e5296652c8a5704c2294285fc06f053a01c285ec3d3076942ee1b68ae2a1730b1c0a94ac39582080c57a4a47948e29341008ac2a16f0b242c750b58ae63a7c2aa4a478406081c523505f884e0cfa80bc2671ca910ce219905f202d42ce1978316a1630fe418b50af84062aca856c265085239ca855c1df037542a608e818700e505de1198176a0df05648374e8582b63a12341c15b0d051a260ac86889d8f05547634ef788a63bda849c2a7212540ee0ad903a8c3309f430c4f11882a3c42095c28d025542761c7909ca133075c84c509183964242853c49b1d49403611d900ca0170a2c8054fef80263fba842c4172109412622a9048a06f009c81b50558936415281cc41720713f8e0598fe2a02f127c80b4e8b89ce3a2a311c4550c45419e1619066a14b0b2c2c650a38596054a850c25701f140a615f9028a13f094c07c509d87220c1284dc2e305d2089a84cc0971e0e420a84bc4130a5942560ec81ba89af072c26b509384fa08c430e5091896e135a847c1db211b0b040dd508b85d20b9c105508986c20c14843c39106914216121852c9d0b075c74246138c261aa22a3c5471d293d962728f64a0b313a41f983b88ce30e2482c44bd8ce212f2841c1d709a91a0e0eb86828a2f15dc28b5081888e14fc218507f8a62124a83ec53109291a2612184170d1114be347852ea0f73ff42bf4ff988d23fe283ccf0d0a5d13f627e8572a0ef13b429750758cbe41ce32883eea0e3167c30e506f818e08d444e8142a0db0c9c7804b29a0da2ca41e08cdaa0db0efc1e18b1ca0d7093c07e48a1914e080c4505069821e04ca833c0d9029d419614b820aa0c70a7c0ec8198a0c30d2c82fc38f06990ca61948316a0bb06743ba4ed78006000476b505b87820eb282cc49d06993a0e1d68e830a85415e1938496a0ab160c265505387c639a2828c1710931413e29885048b9f049c09f85d90b9d41362e0861aa09711a415b8140a0930a342b1504780a205140588fd883430cbc18a419d833a0b9c0d0504580920e7c021504383ae135a820c2c7098616422d8c243082e03bc2d88098a07f0bcc17783faa07b01dc1598142a077112c32f5039848614aa81bc025003624ea81ac2bd02a140ce162851f0b2115be14d856ea063014c1c38348a05f12741c483489baf0e7c24b4abd957a375c1b883731b89375e6eb836f1b9540b61658150a05713c45f84abd95822aec1b68abca05315442c64fcb85923f2a813c2c50b1940961cb83149d7f109475f45cd8b9a18da811c425075d408601e80fca03f10cc7ab501d85260444098501b858603640a9501983c20a44175501788660d2a80ac04b013a004c79b806f20270a740984f978a3a3e5a803c4a9200d404624d8864a01f02cc1fb84e9076905de2f48f3b042e05da806c0b9081603b230cc2a704621862805c45500be12bc0948eff0ac9402611e84f10a55401e0e884d4a00b0b1428f858ca007095c07e5001802604d27ffc0fd0d020f4a2dfc3f91d9d09e62df80ec84ef0b24265421184ee0b7c13c420f84220b941074ffd8c76135a7fdc7670ec612a43a74ec788d20adc7634ff9856e15fa7fbc6ab0afd3fd605a8435022d3fce1d8843a9fe311d423c8553022615527f7c09d00893fb60948eaf0b3e17527f5c243082e14b4346c4d70cf21a327f4c26703093f9e26b8f0701313ce60288f389fcb098c74d4fe387ea0ee279bc0131e6d16de2db83229fc3109c1d64fdf826e068c0474fdd8aee3c5a7edc04f06ca0d227ecc13502293bde0ab828900be3bda7ebc13f0b4611ba7eac3b108713f4e3028e649ef33de419e45f58bea06127e8c7a109661e6a7e7c69f0cb9394e7298f071d5d398673085f29e4f1094793463b8cf21aca1afc63b06bd3f3613186489f9713242c84fc9858e05427e3c04104a603f27dfc01f1f7d3f162758435016a0eda7e1c2c11f8309241144fbf805223ea7dec01f12d93eee00f802911f93ee600f897a9f6f06bc7d74fb5835e0db42514fb3803e256a7d8cfb10056007449d4fb183562f027d7c2611ed116ae2d586369f5b1a7c30c4fab857a09ca7d4c435016a3d5a7d3c28f04e521b6179886c9f4b10d42ac4fa386ee3a0426b4fa189c614042ab4f9f803e25ca7cec21b03e13e461ab835114293e0e1df8b3a9ec707c430081809eb7093c07c4f1d803e25a2755c59d0a5d3a66755857e89770f5418b44ad869e3ae2033c483090212b40338cd11ec60db425181af1931019e23f84ad00ce120c7b18f5b09460db41b88ce907923e2474c80b5016630b45d684bb19813a6678e8e991f213de67bc86369efb) (ReplayFast.packedGroup 6 0x461612682510931460e3d387ab061a1ec28c0c1950ee545fe1b283049b17362c0d98d169abb06b40d88d5ca2fb1e6c3b584a90f3d35f60d681b31af945ee0d08920a0df0abc83746838b321a0a742c5991d093b1e2c98ec6a20744148814433893e10ca095c5950255446e02a911aa1d701548754f4b80263d2a8bcc481125945de127820ca2eb1224657516d8912326a8a6c2631a9d395e1778e56a23b1204672505383c20a7c0cf4f93852209ca77ac4271c8d1a6e0d0832f2295150e0f9869b0a852e1e1788ef48bef0e1c7674567870e0c52090c4810242159c8a685670902414c5e34567805a3e4c829916d024312047c981210bee3722090cf9309121204672802d1f2604842b38489170e12042428ce5001e003464e8ca5223a40441b68ca2970f12242408ca1005a2e1a752c02d19292e1e2448f93193612247c98caf0242127c007800d090a33a48088ea519ce3edc6754567970e00b42b3511b893e446a875c49f21d5159e7c98566a2df1834136514f98be02c45f34121a0a604848b78481005a453a8b9cc2d01622eb28b8c02d178d45be82981211f2645b62409167980602c463d5053805612047c991669fd305c424b4121824200b47f441218242413e2408d6a9fd304847c984811c6d17de0168d2a82470f7c7ee41218bee13b40918fe909122c5c1e0848102413fa609184811a3d048e01681229d07138482746998bb2050a2fbc123090a00b42408d668ab7138473186990ab607ca091cf930246159e2408b6c8ab7156c2a14197843a414a091c3c11f26122424084851b2a04862148f2104ce191474185c70bde39dc0848fe90306048c09081c50ace17dc0cb516b803e252a8b4c4271b4d459e0148d489c4f10a47134f93874a3e4a8b2c4270681458e0148ca0a2c3109482d515f804a2a0a466c025003e23328aeca830036248a2fac5770be9456e00f895c9f270bec782c4891d53120466342fb89120bea545c0251515356600f894e85f70bec684c48119f521fe2408d5a86270d3c43f42fb9d522bcc18980290912342478284811ab20bec3018f9319690bee24082fb19e1356610d8d59222e007c4904d09890234228acc2470451455e1658590a2a31204546513b801e00348084d11890a3442312c1b11fd10bee1e08481000e1894738905b1e420eac20c83d5062e0c6c17d834f0696127c6854f0589023c1278dcba501623092782cbb3016230ca754c48109122c92749cea91ced390624f90309227007c4894d59884e09843568f051cd12e1e2408b36949312045244b75890233c2189c313169700a4579c481091232824c8c487132129de2448cee9493122467d487f884e3a4c82f454584ca36c2250c4b90a8911c61318e7c8627122418943858c9e0fc21a3c201078242b2189c31310f242c41c28481003e0cbc4c6431390f216fc1b583850902003c006831308fa139c2708347206200941e8c48515e10d1e058848121e645441a38f21215a19143188b871e3608147204347890a3932189c8790b7e02c41c2848105ea003c0068d5908e212741c383470422128452483c114ee0994214887f06260f4253bc02515e529260128a488943009453b4471870a21e46ac90b10b7e0fe4058913b090211c41b584a1098e0e2c2938213169644740128ae296972dd43568b4aa27f007c48e513b89020cbc48b4b87970e3c6c5ba4d598b7e0dac007800d227e429c89d8d58a2a31214646513b890244ec6d0911d169544ee240826122764474678513b96ea2e042139125835e39f26acc0b11aaf12046194917803e245a43cc48117650e16240913b22aa45446ad90b10b7e02c4240800f001a355c1c3838508fa138443c83c11ab242b41028d669ab32a94197801b128921e62428b3a870b0e141c383471a3e35ac6b28a9d042206fc13081b1085221e26abc36b001e00346ac847d09c2355a6acc36b08e2355c59b83c1223a35641328429215a14c474181f7224945562408bc69fc3109c6ac4d579fc20f0488e8d591aae454e10290ac9fc32cfc5998b3b08520d047488fe0a2771204007800d227e45446ad8d53166e2f1c89d911ca2a312048a7cbc7229b02c46215127843a449a89ec3cd22790c4e77e8471229614c41899110a2970e4c83f5149803623d28a3c4e1227945167449143828645062d186b6a27f127c752513d8a62141a89dc36b0b7d44e62988520a26f10ac19f45178436145a89ac3d51e6144ce1e68506a2630e2c0d0512f84c63122896c3870341444629291110a4144ae15f8590a24f2e8410c8c468ab7156c893512984c2099465e512783ee1422892c55b0a09448e58080b316d544861028ce88c17182c348511f859213242c7462b8a5a18ac19150ed867e173408541f5a1da07d2345c2e3033518de213864b0c6e3c24345511d884e0d04748905aa23710dc1a551198b1e148a88bc32f1e0139561308e54a22b09946ce51138322438a888c2c50b1d40c681883872049443e5f280b31b7544365f680b31bbd396e1ab8e5b0b5716ac19f510b97ca02c462e4b8ba21602d40598b8aa21730c40588bb0a21333540598baaa20f0d3c79b5105816a02c45fc4aff95fe02cc5b04dab97be02cc6d54bd397a602cc6c3510398e202cc5c9489f8346227a87fc19121fd44062b98554a1ff098487186011cc943f684285c301dd))) (q (q (ReplayFast.packedGroup 6 0x4ae05c812aa523463c13189449f0b00147c2528f82022e42946c75102ba1daa945c21904362c2a944c75500721f02943c75501961d7a942c777061a1dea941d2830f96031c3a152838192032c39a52818e321c84186871ca4ff02f405c871ea4fb2f045e683df178949ee37281670dd5097e12f846924f549b6123926ca4f709841319141827e45042be52798b32075430b527788c611a441f527589ea08f4295526b81c649a606e926585723f0292fd25f180d42ae006800904220aec9014d8d84321e225a7d25b1771255685584ca81eb463c07a926b1b1a189c6cd40f581ea255465d83fb064a49a207ac955231e366c771832d07ea03d24aad18f1b3649948c7802507022ad207ac955197636045a78201231e08ac5f0821901ce1e8c07a86f0a4e7422c8e781bca4e3003423a80dd1f86038c268926f849249b61628228a4d7122465d5269891236326cdc02d1b35499e3e5830d0f81499618a8d9b24c700b48c7526183b606ea7e1c00d01ba3f0c0714bfd979a2ff40168c06a4bf00b45e6525d890e308a5fecbb909120c9c5fe525b89122ff292cc03500661e9c24887528b5f114404b85650d3e16ba92bc1ad035e426292ac0bf017a1b82929c005001211d41b1834924a30e54037523da47a1db28cac479041e093c8ca524f801a001400487e702061ce2926c1e102f9492e410830d1001472e8e58150a4931fc425c878aa48f429416583f7029d49162428cbea48708146634c39964a064c4dd4b29a3a230e21e2cb2919aa33fc1e28b229873333c8948c38a48313042c7523f832a0d5c82e523b885648ea91ec779017e1c3a91dc2670fcd48e602f8a0ea46f2c4c1008c66a46b17cc2e58108a1e700140048eb900e6288c51e83c513911a8e14881988c2b08f430a84f10d45379614f81e583ca066a5c1cb6321e62dea5adcb5b040237925adcb5b04062e0a919c00500120a440ce806f03c6066a918c33b06e948be3dd80bf105d48b60ec81bca4570cbc858522985220462913c18f13f948968468798a44706b40ba8750a43f487c65a4f4f9e9e32828b4d1691b593bfe628842518a5375677f9048943b36f41a98dd4940f275c50e826113b5275e133826313ad278e4f18191140e0d4450549e393c60d444f35221a42e274a90eca1904c2283a6d8c7dd102a14f4685921d032a064c65e4d0b948236c4685521f890232b290ec9f10322284a520ca411432098c5074c8b9916314a90dcc8f1872064462d52198fde1fb427787e0a42f485c0ca818f18a9485e4ec819113a9485602c805b0ee931d62448c74a42712246ff4da18902278a678ccf1031e36841a98d8899e3335c1a98cf09b63063c6d85211944612244f5520f8e5212bc38d520d857a3e9a905c2410a5948260eb809881eb093c07a5207a00a13428f5c0dd23d6038a902c14501b9480e08b829304e92596150813091d723ac4918931040a237a475c8eb12ca081c47148eb84060804475520186620c1225ec1b10aee12f40c251ff887e0ee28fec26318b947ee1e48f86a3f3120c61551f7a3ea309a645cc8b04c6318a8fac48918991f1e3e287c7002147ce1c8839d20a91fd63f987f508f947c61b091f100020d228f8c32523df0d84182467180a619c2026c013009947b60a28f1501ba47ae12480fca3d300545c351e7884a0cfa17fc00305fd47961f98626a05f014c81751e3835a1daa0c0c18f030116f62de813a89cf139c29251e1831e3a5a8efc1ad1f5d0bfe17f83b6a3bb0c9c85851db841644ca25fc523097e124a316c34f0c5939867308180a3b305f424b51d7835e0db47bc4f099ce218d478483aea3ab014c04751d395362a7c1b68a98a3a3099c1318c28a39f0b848e6c2df0415472e16180df02993ab6232859303ae12cc75651c981be053a8e3c5250b1947162a690a4a0f70c141e645b7882600dc2db80989c4f41ec63b8e271c3d41ee83d8e31085631e283dc427084a3202236c33b088a197432b843082f305e42964323861a0c8a16dc30d06ed0b4e16d82d308da12cc83d463b8c7615fa8e1c04f00211bb616186e981a6054a2f4c6f50dd21bb4008417982f217a434846ed8dce05fc37546e98dd205fc37646f58de61bd400850d9858243628e0c2df02611ce639b8739002146fe1498272a37b07740dd4eab8742125a351ceab0d4516e614c820a8b4f169c2dc51bb858645628dcc29902693bce1248ef2a36f0acc0a04ec1848a3b027b8c2611ee2438a8dac2610be6180c871816303e5454e1e191529a070cc424b4c7198e231d663a84270852381a63ace11085637f2638cc7518e210946374c319a0630e46188425185d340e681842b085233ba7f0cd531a6e0d6c4fd4d639ade31142158d5498833f846b18c41085635427f0cfe10852109461f4fe19fc231227c1c343087d357e6228139179134fe6af8d391a7e0f0c5974d5f9abe3e0c59a4d5f878a0f046af51b3829e02228d8c27d0472185a8d7c4e5076d46b616081df05d546ae07e80daa35313941e483b4a32b465428151a7872246961c98492a347204c82e91a18952203a8cfc353067d46761cc83970925466e24c91998926465e0f4817ca32b0a6c1055193858608a268fc4831a3d43a614790e8a3231414292829921d1463e68f848319294636147820aa31713fc24c518984ca34828c3c24702f9) (ReplayFast.packedGroup 6 0x5741e24a1b93de43c450d53179416279e519819113cd3fde2c982ab1fee46c298ac59308c2144c76453138a9e15c26fcc2b70af937566ea81289a8337e40168d40a623009446551978a6241fc8cb8498a35f0f248d751f186f247c2987c523261b0afc2c7530b80a610ca864d0c900dd4c262448948a60f0e441cf808aa60b0e6483f530386fa0d22980cf6b062945fe193832f1291139600b917e85ff0f24272830105fe0c1a451c02d11454b9e76b92e71e654bfe1c38f72a5fb0f5485952fb8936415426881df211924c6496847f12614be61318f8a9e6b012c79a4e8f89d60bcc7474d9f885210ac6cf52f783b2066a97ac27d03de1864307826aa5e734fc0ba83c4a5e3073414182dc819708d406580eca5df0aec80c4ec1851e3b02976c015213a0682189c3bb06253b9624f8f248c63019c4b743418c8a18c47728340a5d70b7c17381baa5d3046c08b92e7852604d2972c9bd162e065459b4ebb83b63aec0be52e3848a08a416f820ca5c3079c05742238062088c29252df866e011296ec2e705d2083296dc0a301154b66165814ea5871184961529588c24a5296bc1e9048e0baa13cc0bb089e09e409351458b06126c2664f6788d201fc25c91449d03094c0be424ba12201fc159824a86ef12dc8488e8106ed14b622d82b10a1e15f47b3852c825311541468128a5170de47b94eb5a5163ad457d49db859216324ebc201040a30d24eac9d513ae276a63dc02d18f53bbe8258eef20854b5661692d3890631ea646c4831919415e2438dcc9edb007c4c24e6d9cda3db482b52d185724062967c2f305e210e2078c415006a08ec05c80f09e0f410c7839208a59b095417552cb82ae11547e78622a593152c2c6907f0ad54b1e6fd82631b050bf61e982fd0d014b161548140a58714342be521789f614da4e9d21713a6309c0c98c32a58301dc0e48098a57f031c11a80eea4eb103c93a52bb82aa01e495d52bd874e115c83a52bb88ce16ca77bc10108c63bda81dc25701f50c8681d862906414ade15e8152a553034c0a74ed79dae218a953c01300963cdc14e806ea52b144c2be42db88be0b6a944c159082e168293dc5190a6d2826944927b1b2a0654504528999ca27940c98caea4f706440c78a2a86070d3c25782f70606288a892c1b3035e2ada75fc28f05760baa34bc36d2249128621282631d7e0eb432285ef0d2e12840c252598a261e5a922c2030f6100c69538030a08b23dc94a86b89d6b087475a502983aa07343bf4fe78f22207c25a88249fc32af40f792489a2311d4004834d103a420455e45e9801a001400485e899971f140b3879086ab49ec3784251898606f2125ceef028500c61aa825104ae092c01886ef24b200e4362839f0f4d092e12a8ccb1d56095c12882550a6a4aa4665824b0f460d5417482e11a224ae40de4ccb84ae094412a85352552092c3d18355073e0e7436287b703a6332c688c6c50f5600243c3808d02ce01ec4644ccb85d20b8475e81bd00ea12c47f34535800a4112018c3550a6a002423a82550496095c17282e1251200c495b8ebd25760c6c1cf8397073a022c265853306623f840ba8ccb0436344466e4ccba48a332a7f0cfe103de058464b4fe188ea00241a48fe100664a5c36486cd205209cc0898d2706761b5a7f0c47500120d2400680050df61bd437c8273022604347f08700a05315d423a80090692001494b86c90d9a40a4139810d1fc30cec0378fe0a57700c412a92b989b6125a95bd2ad00614ad637580330d854ac653f8487154100c612b825506aa0ba417081bd04964a24958800908ea4ad41cf8397065602341a492b700621ae295bc0330df64acc37552b5801211d424b831507420e6447b808d06921bec37586b9256701ec8e952898de24a24019839f0d8d4ac693d8167007200cc3c6839f0d854abe0d78788a55b11d4955c4db099d4aa629a88eaa50f11d426d84ca86ab14d4002825504a2092c12b82e905c21d4c9438533254e1d741aa9045037a16443a8876909722676497899d12c54a9e12a92a587224a8e1c98496933b080c4ce52938d7e0014021875d0dca1d54006800901b61cb404580c700f22312943c533250d2b0e3b186bf0eba002423a8769099612cc0de8751011a01ec5618a8ea50f095412b86e5253e1d74128875304961d5429a82e905c20d540de85910ea21da425c9287092e1d641d09292a50f1d443ae800908ea0e7c1cb832b0d7e02341a4807b157a2a7c10d8af686ab0d5437281590eaa003423a82e505c212c47bf84db099e10043b18f751d7a036c2cc839f028a1afc13981d720861d5c33c909286ab1d7437281590eaa003423a82e101be1d7c943845f08164a8428987690b2212c426d84cf0ec63dd475e8599073e0e5c03a86bf0eb6075c82186730cfa18f42da85a106ea0d5404b4beb97ce0f7c5f552a197e62ee41018c22a53f0e541c8929d8d7e4a6e01a8758a5331d6c3b186bf000a0024038874f00ba12ac45f50298d8e1b7c36b81ef20521b2294bc7f7073e1b3a94ac0370ded36c63ba8db1102542063e787b503de1f9a3b3c33b210104ae3a987670eb61d8c3a7870d094e33c40954933a52a086c4768932a52b247c10088e0a52700d435f48ed8402086c476490784ca09844ab48f7806600e436548f1920e23fc47b923b11e1104620884150ff1)) (q (ReplayFast.packedGroup 6 0x4b5c0f081db20aa3f443c287a1011e01fc2354fc7a4ee11e42938031044e031428582b71bf21ad42f0814300ea423c42e8e17854221de298857285a73acc1ac84fd006211e4293850b001a001400485390e721d0c3a6870b0e7e1ccc1558461054215f417586ab05a61cb496b81e103b6079c82a872f011e3f4439886bd00f611ae0bf8ab085a7070c2c982ab2362056c16986bd03d61d1a187c00d08f2149c7598031044e037406283590a9e142c00280090a7211ac1878e1708c23f1c43b850b0a720adc6fc81010d6a1f7c2f08f6702861e2c03a92fb037d3f1e29c850b018a385c230846b001a037475984790a4e00140048b8310ef1ce4155857d0d66167c39f800920063f1c017803f0e5a1af404581d325f606fc04c807b0e610c3e28583590a9e11e42938eb30062089c062853908d6003406e883f0e9a20941878405106213ec17e9002861f153c3f88101055211e42938eb30062089c062883f08c604fc2ee86510a160c3c1f8446b88d620fc3a687f1104a201423182a902020c34203813f0d5f0fc432885dc88d711ac70b86af0fb621dc39d4e178e861f8c43bc10117051abe00680050012101c35787390e7e0aac18688770af91abe2038b831bf2040435887df0ca20c341f843599d6600c423c85270a1611d429c85550aa60ae411380c506b20e3c70b9085072e11ac8a086af100620f43a58823080e0c3443b8df8a2831c2c390846b25021c646fc840710ed421608891be88d711ac84246af9c2e0d641c7850b0a7211541cb86af210b1184232932f0ff51abe759847508f2155429382b9001a00c411380dd06b20e3c1cb8455051a055c70b8593018a142c29c8fe717060adc6fc86af0d6a1a7c2f08565028603fc1398f9305ce01d4846839922fa125c7b3807702fa00f43674fe78e861cfc1c2873a9c2f11d423c85531d66149c01885550572089c1ac838f018a142c41f874d10ae209423181550b2a3f9c13982931c2d3f9e2ca838f104a044470bc3970e56201422a8385880e0c341c2861e86b311e42938eb3006211d42aa82b9044e03142a9850b0a724cb41ac82e704e603fc0888ec31c2e2e0c3c2872b2016215a761c73d102a2e0e93b82b722810d661ac84b108ea3acc01884790aaa154c29382b9265a142c00280090a723b0c76081bd00e63f9c99b8fd107220c1429883cb10de2e0c99590850fe94cae002933b16b61eb43dd87130f4e4cac3b6533ba2fa490c25a877ea48712ac257884e96b72d6c59292431a0d2e0e41888150f0a1cac3de8857017e12bc5c14fe788f2149c23a855505723acc018933b044d3f467f38fd1097212dc428532f90321cfc9978824a677403c00680dd006214c47ff532f880e3b1a857d0af154d0d6623a8eb3006211e42aa85270572003411380dd06b2403c9978ffea6731b0c03c87908d072bbc4da835b15950d6600283591d724cbc1e7435988f244e4759847508f2155429382b90062089c2a9932d06b2003406e800907964ce499d829304de1a0c24b908708751a0e018849120421a0a99dc03105d64cec24b9331866e400a1acc47922720d6270bc72f0e96402c38543598636001418283d31d66003423c8527006211d42aa82b9044e0374998800506360c142a9850b0a720ed499c84971d924cec761817d10de00f470b83592109385e66c84871c2d0d6617b835910620ad43ca533b82f6400a99cc4df266f002423a8f3f07260d2421d5331863611d423c85550a4e0ae4998933389b64cca1e2c76910621e141e287bca66b10342038826a667451482a838303754cc626e849703b64512997c47922714cb67c981112465493e22884530e514216404873d210a2052438d24f020a04043a2435985ee209c3688741105620c4203815b08c637e443886b306b219e4841532b80be0c0a3f9c5990b2e2132341c7f30ee61fe4365873b0e321fec3ff844f08c610142558682a6530b2415d8554a64f119c1255325857a044c0a8487b855a0ac443d532382ce12dc54f4377861a0dda990c2b904514c7e165808e8cbb117c34f865ca28723244a18373127542162068ec696fb04dc1ea928301a21bc242ec72b0e223d9c38e485b88d2450c2bd465d82b6101c32e485987c6087c3e546678cce217442c807f10b52dce2448bf4966b2ec42448bf88d2f2cd45a48b7d16d61a5c5b944d983a213625cecba30b062e722e1d085082e170c0764e578026395a98ec9a703262a32813ca1b040a080c4dd45498a36409a2a3c5490a8d3c8627483b89d2710a47498f20a6033bec1339234a3672f1c1768481177d435e025809d23653b260ed82c10379139e298913909ce16141134cff864e4c02585c48913c12c0e04590d70119000600091fa90fb33fc1028cc490e72c044398b0a90ef1ac432883f081c3038406f80b102a121d643a887704fe21f243ac28b050e0a0443a4881861a01e456e487387be2c0a42fc15b02ae217a438c4611d9121be439886f089a113c438486f90e621bc22a888090e7112c228845310e54c6e0408fc8a633056c2d0529d89f60f2a764c5931d9113f614d84fca5271ef43d587331ece1e1a878d28d02ba1cbc3c287771ecf0acc7b34e99817202ec3d64b7f81ca4a749494b5d8e5e40f43604b598b263a625a9c1af0366295a1dfcb5916ba0efc5a94b2396462dfc1018b58878b) (ReplayFast.packedGroup 6 0x1cbc396825325dd15f63a1822b0e6a144c10c8ca709f3080475a430f84b21d0c29c822b0e6a0ac494a86b50a26164c230800d114e2fcc7718dcf07c20f6c1878fa9203e3d5c6348ddb0832153c87690c30e9503b63a185390e9a0b4c155822b0e6a0ac494a86b70a2603b43a0859308f20034002800908ea155439c84f925061b8c7ad873304fa08c40f788a71a6236046668f3b038606240b9872f0e5a3794740803d0e8e075c35e44f9801a0024002873904561cd45f981ef0e66135e280820e855703b43a0874d0b261d0c23082d308f20034002800908ea14e40628fc301c60374398821304920ad499085550ab21ce490b84190e92143420492c30d621adc2ce865107de0aac6988d81035e05fc6f5872f06ef379426642ab875a192c30281f1047a09f429588a104063cec65381a5197503b63a6874305a611e4006847507760ed415580ed0ab21d141d3830f24d208aa187c743001a038c39a85131bc2358410c8c1285571d343a182d308f2003423a85550e960aac018932101c61cd4289830f09da13e48678732861f0eec23c830f231a1422155c74b07761d0c23c800d0a061d24277850d05560c3c93280e2861f37b46b8822b1846086439a42ab801a0374371822b2506308a076c00d08f20eec1da8743080a1d341698005001214e42a7873905560c3c3a4850d25861ac42ce85c124ea1ccc1bb80dd0dc608ac94190390486304c1e180ec86ef0eec8ca430f8e9a003400480050a9e1ce423c83bb076a1d0c169803109fa1ccc18785130e6a08ac1148fc301ba0b7c171873103361cbc0bf900306ee35e4659820116910dde1ef83bb21663dbc6c183c116890c3e27e8733001a0024002854f0e7211e41dd83b50e860b4c18780e30e6a07bc5f98de125060f843718dcf06b342cc81d430f8a721d343a18461001a0024002854f0e720aac2be86b30cf21ad427e8733006210142c982d3045608a40628fc305be0b8c3988659033649c439f872f06ee12e40bf872d21e232da169c479001a001400485390a16149c759803106b20b4c18787430e9a11842c984d70e8210142e7854f0e720aac2be86b50cb30e3c39e839508964c6435e45cf880a1d34230847908ea14e42ac8745052a0ae41398443074e089c07f842f018a41cc32c44d785a60d6475984fb000a0e3c1c8846b860a0f4a187c2d306b23acc01884790a4e142c23d800d0a720c3c1608227018a135c235838f089e173c41883b301fe2e0a2e7c00d01ba00c427d8ffe88d7142c23c85271d6600c41ac830f001a0b0411384d7018a11d429c85591e420a5413980ff170611aa26bc4790a4e3acc018830f0582089c062815506b2142c23a853909ae156414a8273235a03fc5c1883f1092214420284430b324af226bc00d08f20eec1da8eb30a4e00c418782c1044e031493b815505a60d6428585390a9e0e3c1c9844f087603fc5c18ec3107e1fc4428844b080a0aa42cc8fd6889f0dec1be81be861f49dc1698eb306b213f401884790a4e142c0068005001214e418782df05ce09ec1508295044e03141c8838f062e0e549998089071a407c83d84d70fe21ef439588310552040422780bf0b9d135e5c184d70fc2040438f44d789ae3b1c20293350ff5135e227844b0e3511ae41884fb079d0c3e759887706b10b4e759835909fa00c423c85270a16002423a85391d9e0b4c2ac834d052a0ae4139822701fe031423584d1011e0c3c949815524ee2e0c41287a1157a0acc03f813f0bb2178426b876904721a546f2878521e222249784695847220943d0807f056611d42688fd11f8e07ec54744d788ea134415c82eb03864b4496b87851fa20a0c4478f67151d0c3e004808f08ea134415c82eb069a3b3c3a287430e9a1cfc39984570e620c3c55e82b509721cb496892d703ce1cbc3a386bd0506056c03d8ead03f22a3a235c00921b246b40459055037d0c3e39f874d0386002423a84d1011e1cc415a84b90afa1acc2cf8679061e1af403d8099151e05d454f430f83d61a543a342d39d9e3acc1ac84fd08f2149c285800d000a002423a85390a9e0b4c15282e305821344047830f0e721d0c3a6873f0e661cc4230857d09721acc33c83770e5a071c7fb88a9114622340d688a486ef12348488746861f11d4268803124ee0c3c0be802f092212347e883771bf21ac435986b50c5219e42f0846b0f22135c40f446b88d61e5c3c69141880e0c8a235c46b21221faa1bbd277107e20943d0880510a201fc1bb430fa4ee055423a84d109fa0c3c3f888250f7a1da43d081c700fe45048d885d9258a03fc08091bf92ca1caa8a0c16111110c3e0aa85931bf21ad435585e1061e217403f84b908d62a3c54f8ac10f4a1d5c0fd81731ecf07e430b485d8f0e1d448df81d5039a1e6c6f2876a88d701fc25c92c515620984560430f8fbe1eac3ae8791038e46c2169c3590a9e3acc27e803108f2149c2858539044e031418782d302aa49dc23591410b260adc6fc86b50d5617840a1807525f606fc42e929305420bac0e191bf1ece1f7c8d8875ca37f1e2c8d88750a283142c00487f1104a1ef43958769055209f415082391f8e37948d687850f42023c878807f02fe2a027e3c82502aa415442892790bb2050c03a807f037e1e82235c2d306b23acc01884790a4e002429c8fc70fe2209439582a105d6)))) (q (q (q (ReplayFast.packedGroup 6 0x11d429c85530fae03e480e8b7d0de21c548248edd20191c7e2898377061e00c48c687a28d5f08ac1bb830f006211e400687d90436087427c87bd219e13fc1da8ee324f913e627c8ba48b9f01f416984d704560ddc187813d08f211d42aa84fd0b9e1f643f881ef0f79173e03e82d309ae08ac1bb830f08ea11e4771855509fa032c00685130afa13ec1da90a10b9d1a5601e84968b9f08ac3e487a316fa1bc405e88728afb00c429b44d7827a01f4065927705a611e400684750a7203147e180e301ba092499082290aaa0a9416f82e30336135c2be869509fa173c3d246958afa05540fb85cf0f161dc40e282830d2a3fe45ac86b5047217843ab903d02fa00f436446958f16196692484b50fbe0e4c3f545cf8b260554130813f0bbe17642f0859f0cf21ad42bf85cf10ba1dac0be803d091a00bc361879b09b2073c0c9809a8b9f05fc25c84b50eee0e4c3bf457d8fe21e840bf878489af135c2be850d0fe205fc3d0457d8fda05fc3ce45118a2208041018b6e8a23448458f43db964621f41008b2285571ef428687b885230374124822905be11d423c9321220104f6169807d027a0a44155800d01ba038c124932104520b7c17183db07be066c26b85111956120c6bd4511801a0014004857d198e377c0c78fa90a2228622bec00d000a00240c88193198a27847d48511a1aa02a48f544d78f0a14343c043db88ea11e42aa83df001a485c1da8ddf09063312155c3eb01d90a4609e807d01960b4c1488ee305550dde28685110fb10c3e42a85130fa90aae1158be704d62df43ec850d21421f52148c2d3001a3f0c07180dd049208a416f82e31dc635d466082911b92066c0c8876a852334946ba8475035e06b46e58abb0706134209ec07d05a611e40068475027a0a447e180e301ba1e5c12493210aaa1f8c7718d751a4a05fc0d7877b06ee372a148c22b0f963b8c135cbe7043e349209ec0cb00fa0b4c006813d1f86038c06e879704924c8411487e305be0b8c135819b0ef509ae0bf9262827b20fc11587cb0a1e20ec01880cd018e03b60168bbc819f2f942448ba8819b03e437f407d81960b4c006807d019e038c5f980cd01d903be1d084ca81db01f4169800d019e038c5f987cb01da31a47d48de107c23b8c6e740ed85a6032c03e80cf001a038c5f980ed0a721f643e580ff218e1c5408187cf0a9e3b8c3eb8dcf08aa0f6c76340ed8f9611e423a85550f7e3b8c6e783e11bc23ea4634810112ca1c52067c2d300fa360469880cb08f2003423a8539045603147e180dd04924c841148555054a033c07f84d702023f0c0628d811a6249dc8df8df90d6a17840a181ad12ca1c42067c00d04560374124822905be0a9499080c524ee2e0c09f87f10bb6082c30787bd04fa09aa03ec0cb05a6003403e80ed24d614e411587cb019e03ba076c0cb05a603b4006821301c6033409e407d85a6003407680cb00fa084c07182910fc6034409e429183de04f406380d10dfe1ec48509194827b00145fe8bb9060e496a03ec2d301da0a4415580cb0a7201f4187813d005a3b8c675413da4ee11d423c8559083204f430181f10402120c5c2413d9ce20ebc1d68029004a00b420286af02790c3e1698ca7090635a2155c00d08f20ed46808f890912383a03ed27704c21efc3f8822b056e37e40628fc30d6a1e2c2f0807d02850a4616980f484bf00948c740ed819649dc1698479001a11d429c80ed0522155415580e30fb21f2c6fc86b50d6e1aac2f080f50f7e097c5be8f5b0f4609f415b859302aa0984825807501f208bc1298ebd1e76069c42e425f84be2f82155c47508f20a442ac84190aaa03b41dd80cb05a6003429c822b018a3f0c06e82490452485c77182a505be0b8c155830f1b36098426bc7f10f1606bc0d6885a861f463c65382611ad2066c0c88770855749dc0aa8b83027e20fc3d087f110aa176c2ee85d90b2e1024307859d0ca20fbc1d6864b0c0a07c413e823d0c2e09b429581a50406329a148c2d3001a49ac07680cb05a614e407780ed05a608ac06587cb16fa3d6c3d18029194e080459e417383f207ec5ac40efa4ee08ac3ec8df90d6a178415b8bcd17c22e0c0a180ff00ea06b4077878881db032c0aa82d3001a084c15780e302e620fc0688bcd042a0aac18780ff05221e1426b92a101da1ef226bcbe1177206440c488990a7213b426b885705163eb42b0429197c22f3400482911f260b8417182bb03321e840b381ad0ed2299c796817c89af2ee45f0829504e6306417181911e990c3e41f9277174204fc2ed85dd0d3e167426b84ed0afa13ec18788548afb11e423a85390aa6215c08890490e55135e92e8bb8855711e423a85550fe207bc26b87bc82e749dc23c84750a7237e4358859d05562f345f08bb902e6085412f85550fc6121c61184fb0fda0c3e204852a8557031c06882190dfe329c7ad84f90f6105ce93b8df90d6a17841578bcd17c22ee45c1814301fe01d40d680ed01de13e43c340ef85764bac13940ed851e09cc170820a81970b4c29c87430e9a0aac11587350562144c94a86b10b8203b418781730dc64a0c2058235019603bc5e68bb902ea08043968733049a46320b9c2d30e9a0aac076830f0e8614e4115873505624a5435b85130b263d6c399857d04561cd41188897179a2ee40fd8f3b17c206940c481730e62) (ReplayFast.packedGroup 6 0x1f8c23c883d04a21ec428281ef09e205ca128c74304561f2c0638f5b0dfd07e60e680cd0fc61d0c03e800d001209442a5829103f216e408a928f0e4107e641e852908f207e43d8429184561f2c3f18743001a00240f787b10b720454390810103f5094611587cb0fc61d0c00680091066046c09e810703f72e3410d8ba0839b1d0c06687e30552055403e82e105d208bc018883b039a1bfc0fd87b1049a1d7c128829104fe0a043bd854f107909460e381d50f2e094441b4291882e165c79d869120ee083a0fdc1cd0dfe00c441d859705d20b843a180cd0fc60aa403e827d03f608ac123850b0b061d7c0de8797038e1a220fdc1f7039a1bfc018883b019a1f8c03e84790f964a0c29281ef027a152c41e81f98a0a40aa0e6c031107603343f1807d08f2092412787cb0a4a1ec40f7813d0a9620f428284f117e205ce697821f1bd904f63f18743001a0024419811b020e31a45c8821f1875033603e854d107a04f40e681f925061bfc0668031049e05ca066c13d00fa153441e81cd03f24a0c06641cd85221d0c03e82bf0aa220cc169845d0a9a20f42238539039a20ec01882270f960abc8c687b1050e08c40d341cd852204f43a1807d057e154441982d308ba153441e84470a720d643e59283055e08dc37f81cd034e09ec143820b0f61069e2ca81550ac61a7435485d91e7605040e18075034e07ea0e6c59502aa093c12987b10ebe0a1c2b1869d0d52176479d8141038e073403a8797212a1dea1acc54d107a165415f81550456426c11382470a16160c76081bd045e09243af87b10f2e1bfc14382b3038e3b4481c4291827a01f415f85511066153441e84470a720a441ac883b074e1f2c84d82271d8208bc12487b10dfe0a1c20b9078874f463c23c82130432087c2928d8086b300c411382d5a5060aae85086fe8523463c09e874300fa0afc2a8883305a6153441e847903f21f2c9418219043e1bfc6258d8104de1494018903b05d60cdc0bd84df092d07e6115909b0a363b040b9c83b09e21ec209ec74300fa0afc2a8883305a6153441e800d08f20ee412c800902e62f645e88ba7171e045c0fc84ed027907e623c8bdf03f21f2c115851b232107e65ef8bd1231e11e4109821b1d1a2f820b9c74300fa0afc2a8883305a6153441e81f905221f2c276817305550b4e07f810304e60a4c39042ab855e11742238539027e176c2ee869f0cae18242b1855f08620b540338220852301f43a181f90f9605cc5d4848717e107e62a888330a9a20f422382bf02aa11e429c822b2136089c28d85831d8206f4117883b0f6214143cb84f1050e0acc1558bca82e70abc10985511066153441e8447057e055429c817303f20854148820f0f624a84143858309ee0aae2ca8563183a1aa40d78f3b0f2e070c0de429188ba20f4223825909da0a443d8828f04e603fc09f81f30bb617fc34f85ef0ac60a2c0c1429189da20f42ca815508f207dc14385050ac600c434e86a90bb23cec0a181c3034a01d40fdc2eb25d61e5a0fcc479179a14940188531174a2f2c867924482e7086c065413d840639943d88603219e39c401883ab09de20ea065c1f9174901f623c800d08ea0b4c03e813d02e620fc065822b0f96086c10e850f107600c40fd87b109fa15542a98259219e106427f83b5178a399c0f941fb84561f2c10e821b09f107e62418bc6819707e40658173107e0adc09e927705a611e400684750a7203147e180e301ba1e5c12493210aaa1f8c130817f027e1dec2f08de50d6a20dc25a857e83f3032c0b9883f056e01f409e927705a6003429c918f04361f2c11580c501ba092499082290fc60b7c0fc87b104fa135c07f810102621c820fcc249239a08a20b9c07d027a032c93b82d308f2003423a8539074e0d6411580c51f86037412493210452155415282df05c63b8c14882ab09fa066c217857d02e61e2c3c3827d09ae03fc08081310e2105ce06281730f4a1db413f84d701fe0404098871282e703148c7817303f61dc426b80ff020204c4387417383f2164c0aa8283038a05cc30b81b30d3115f665783df196510be06292770fe21e143de828309ae03fc08081310e550aae77180c524ee110c217820b055609f426b80ff0261153e6f284948a1b1e84286879c89af04fc7af826c885f110c0068009022a10bc080872b0a1a1c9a221c7f10a1a1fb2217cc4f07be314a148c2d306b2003411580dd049208a417182df054a11d423c93210aaa3f0c1d3807d0196055429c8fa9076a485c21785970a1a1fc43d082910a020aac0cd813104fa08f43c2872b038a04048b7861685230b4c1ac822b001a0a42217c2d3001a11e41da83590456037412484752642155490b822905be0e9c06587ed0ae600347d491a902621c9c08091f6878f12246134359827a01f41d3918f0436032c1698479001a11d40718377061e00c41e38537242e13fc2aa87a31dc610b41ac8fa901f2431c5be86f10e2a02e457e442d87be0f8c5ea43c788f200341da835907be0f8c7718bd486b32f641f58b7d06b2364a1d3c13d00fa032c93b82d308f2003426b822b06ee0c3c2e786af056e144c38f857d09da1f542a784fb07721f3c3e48405074e110c216864d078e02f485086f0885b14e435586550afe10b42178fb700ce356a3eac22b06ee0c3c35785130e3e15f4276803108f2)) (q (ReplayFast.packedGroup 6 0xe3c1cc813b04d508f63a581551026111495e83cf105d016e03e800d01c60b1406e82490452146c2c180c502f200dc00484750a72152c2a8823d04a209f4155825b023a045421d8349089e494c1c98391072a06743f9805b0e961fbc4098ef70f05016e08e886f000a0b3c23187410e7a1cec35e872f00b60c0a167c15708de4b2c2d1917d16ba12bc8d042ab84fa0e5c1c78399073604ec13887f304d60aac3a086bd089a056c7f342ab82aa0b4c155882b059e207a169c7f90f1a1fdc365844d05664aea155c15505561e543c882cf889a0e12155c1550566092c40b86cf089a01dc2d9426b8e96208c427824b0f3d096e13e800d01c60374124825b0e9620bc394885310260554231844b0b72165c32f87bb0b3a49d212dc27d001a038c06e824904b609ac23182710e921c2c39e83930b721d1c39984a70c2909ae00680e301ba0924062800908ea09ac07f843b234e0d22148c391092509ae23c8503001a0014004826b0b723a8c08a807313a61c3a135c25b04d6055416c87490e821ccc80484ef1e1909f62048405105909c6231845f0e7d09ae2ca825b08de197c2d085a30b3a1a9c135874920121cca135c13f059e0aa490c856284b71134228880884a311e4006800904a210ec08a9191079d0946002800908ea42241e6423d80fa15442a5800d01c60b1406e82490452146c2c180c502f200dc29c83a51f52407c807823d04a2096c385872902aa118c393859707de193c30f8451233a1c6a12dc00d08f20014004919123d604bc1e980a906ce4322128c00500121024203872710020e7c1cb90c9025d08f60628ee3001a08f4128846302020aa409f85db0bba1a7c32883ef0812101c4298801209247ac27682fc84a3055c3a4874b0b2e102422a907508be1cfc1c78393072a0e3439e87470d7a01d4253805b1ca508f60ab87370fda1fbc23185970812115483a417980fa0034285817901c649bc06e41798a163b8c01b807d001a08ac0bc83a51f52407c7ab84190a96154411e80cd07d60fa41ee825104b609ac62f87350f7e040438a425b8a72087439a87d70f7e165438a81012596313c0338c7684a304c417280f8847b142c29c823d04a2463c5e08bc3171a224c5de8ba507b20f9403391b504c2172c3f792cb0211094610d8bd117d2019c5f6423d8456002439a87bf047a1f147e583950f121b1c044824180ee296211ec735055208f452c807f04b508f639a8463001201d498381430f821774203830d0ca20fb20bcc50b04563b8c01b807d001206a40bc8735047a09041ef842d04a21f14138808b014228240ce876e84e329740d6825b80f21e2436382c92379094611580091f960e543c48089035a2972120c1a9045600245ec8c0104821f0418687c51f960e543c48089035a2982120c73500124c1c1cf83910482298211ec7351dc600dc002800910b20fac6c98ce3091237c411e8305260e0e7c1c88ad504831b1c03c87c4847b0d8470f80671c5107e667181cd891237c20d4d27d035235341f08d6083530f8c1f58d4682f3086c10f8bea827700240de81bf03ba022a066cb7d25061b8a01bc07d001a033407182c501ba0924114851b1076160c285813b006e069c0bc817c834f12641ce849482f30b9c3cb8743000a002496b81e703c220dc36980890ef6467403b880b00e212ac02e89b2806f00240df8ec9037a077403a93070ebe070c36987fb048216dc2098037005a05e209dc07d001a033407182c501ba0924114858301da1e5c09d813d02e705cc0d381f91529069e0d681b11a5905ce128918e827b0024138413b80fa003406680e3058a037412482290b0603b43cb851b107603143a184790a7204f40d387e3027603fc080872112ca20f42dc919102e504ee8c782b302761ec41058299041e09ec14d872109da09b441e8613209104ee159859702aa08f413e826d0c2218342f08617035204ea0d3c83b08f21534874883d0a0a05ce3d884f121de32e209ec74300fa003406680e3058a037412482290b0603b43cb82b30a3620ec29c813d0fc615342a890e9107a20cc3d88447050e13c422e82d3047a069a09ec02f1076165c3a1815504b20aa4130825b02fe1dec83287b1047a04f417581c3015a1874369859f258104f63d8883b08f20034004829f053a20f4282811509e2275c58940ed827a06f2066c74300fa11e40e680ed0b0a089c3e5852502e60332138c0a3011109466be8aa683f306bc560413d815a001400481bf03b64c1c02340cd839a01f40768585044e1f2c2c18743019a1f8c154813d17a22ea45de8bef035e1e5c0de922d03b607740ef877b0ebe1b4c41b8191031a08cc742413d81da073403e8585044e1f2c06687e30e8607bc3d8813d020216e4390413d81da073403e8585044e03343f187cb03de1ec40068009027a0a445c7413d819a1f8c23c80ed039a01f42c282270a4a1f2c0f787b109fa11d42ab8ee30b0600340048539027a16e408a8b9d035e49cc3cb413d88322e345e08bc91f5210dc5e28bc3075e0db413840ed839a03343f1800d001208ac3e5813d107607e407681ef0f62094413081fb052316e408a4251a31e086c5f040ed827a20ec0fc8ee301da2f9a0fcc22b05a905ce06382aa827b08ac3e580cd0fc61d0c03e800d001207e40b9854b1066046c09e8107224d05ce294822b0f96) (ReplayFast.packedGroup 6 0x16a0c5c03722ae0b2c26d83e7000a00240c583ed05d6101614e83ef80de06721f6c1d903c24ab41f4c3912571062e01b915705ae0b2c26d83e7000a3b340c5810f1e8e0b9c09a43e5a6620e8a1aac7c3101e1f741aa87a8831700dc8ab82d709da0b2c1f2818a87bb136c24a849303b60e4495642d789b611d429b8f75092a01f41c881db099d062e002800900e6136c7d480ff006e0f9c2588ee30a7203b417e818b04da1c6c35d870f241e0f72136cdd5209248543528f430db1062e07f84db096214e40e182d105ae0bac79f807d05460f6429b84ff10de158c34e86a50d4e183433c85d704da0fa4094921503161b021f4c72520861aea1f3c475072a0b5404084ce87cb003400491c50a96046217ec84f0dba204c17e878287bb282402e82d887b31fbc3ee871720161dc21d3c7bb0f521db4805871286b31f1440f87df0f560d562cc8323854e4bd217ec05d0956282416cca3f07be28da16ac475072a46f426742d38b3e190433c809706ea0d5c84142cf842e41c2154c1751e0d09c691884451ea509060178f06847b0e0c0048475011a0e842674179870604f600481b7014a0232076c8370da620f482187210cea1a7c824407d89b61254249833702f9016e002849702fa01068508044806f01f401b8ee302f2016c11e8031008208ac07690a1019903b660380ed0496299c1388731027a0e4c1d09338827b2ee4002813d213a496a09ec475099e1e441b98c1e81db0b247e5859101222ff495c40918012076c0be92db0375010611e803100b63b8c01b807d0b0a160c28d804101da04f404882410503076c0de4241872a0e441c7800d000a002423a853904960e34830911b0a96154412087470e7a1d2c39c84a717da2e6c1308bda84830b4c1208281059e1e2a140c46302aa296403b878d0f1e1e7c2038281055109063f582410f350b4e23181550d9a1b2c36e86c9080e0a0436c82a988a216642538fcf0ac9024609d824b05521cfc3c8881f0b32072c04886cf059f01dc155ca5714aa06bc53240918f8a1e4415681550122079c94b817d05d6101c017803d04f61bec95f823520990aa609d824b055209ac1cf81e702fa0bac017803d04f60aac03f87890f1a1bac20383230b8a4afa155c7350e621d1c37182ad039612dc0ac82351d0d09ae135873100f61af2154c00908ea297452a8a65061a0db45a98a5f0f1a07061cb8348827b3b8c02d823d00fa16142c1851b008203b4002813d03824332135c07f00f21b0a0e0c05b047a3b8c03e85830a3601042c280ed1bad04f681d8dd7001211d424b930707220e5c0df8349038209ac154813d00664ad436784b70db104f647a88fd027a23fa154c3550cce2952135cbc9176a05d448241c1837e1cb435f87630eba1d4425b807914c903b6004847507260e641d0839d02760d2404c903b091a03b482288f511fa23fc482813d86da332a076cb7f0dc902661d080051e15010603e823d0a36160c2c2805b1dc600dc066903b005e03b409e826b008200f424682a90e621cec35e8747080e026439f84b7061a01ec56c40998b3207240ad800d000a002423a8539071e0e3439e90610a9615443a5873908a2129c14085650d4a1a9c2cf86790b42026426a83e703810aa6004847502aa118c06887890fa61f043638599080e01dc96085ad0b3e18f433082a90f8a0e3c1c687c320c211442a587d6855312dc16d426b827a00bc00282a904b609ac06887890fa60aac02387c1072a101c3e283230cee4242155c39f07221b1c3e2807704fb12dc783426b801211d439a873102ce125c1cf8391072e1af439f83492565096e00283a1073a011a11ec05b00fa11e411e826b04fa016c0bc8ee3006e08ac06681a704a603ec0178041007a096c06887c10d8e124c1c988810f89096e12d87350e921cec11b849307261cfc186862a84d7016c03e800904d50aa63aa80d10e5909ae983824b059209ac2618492850f06ec0ed81a684fb016c0bc8ee324be016c03e8479047b161411e427197c22f340d68a6684d711e42c881bd21361492125c00901120e54047423d8a4a089c12381a680b705e4771803700fa11e400684750a72031407180dd058a092411485830a36016c1dc824b0aae08f48c685950a0a09ac3a288450f6a0554231840920121a3c2d0844d079e20a2135c44704d609f4204840504e109f60aa844708ae165432f92bd0b3a09c480483cf0f5909c61e7882c84d71d243998409050e40242788f0c84970b1429c854d234e092a128c449088a1c6a125d19d0012003408d847520c2001409d808f04960e841ce8de500e209443a2881d0ffa1b5c406877d061a01e402e89b084a30024047827104a21d2439e873b0e7e1af42cb844502b60e12128c25b04a2165c3f6924b020e226a125c2710012003408d847520c209ac1cf824b081221143a487ed0f3a2084408884d020e0cec25b8c8284971fcc004800d0236092c004808f04a21cf439f87470d7a1cc419d84b700f62b92135c7f30012023c138800d0236096c12582510e7a1cec39f87470e62111419d84b711560e12128c15504a21f7c4038107055211147eb425182aa09443c5878f020e11b212dc409080e2002128c155056601fc2d990c108421074570424b8e8a2074421824b0f3108f623c84750aae211c429918d08ae165c2048505047a))) (q (q (ReplayFast.packedGroup 6 0x203482e85990952485422b8a09146e0f5c965428d80620014004807301c211d4830800d08f20ee477183d909de0e3403a8087051a1c3c39481cf2486017414585ae851b48542af877f0f06075c253828d0b5d157e0e79243051228ec50789fd0b5e06bc3cf44ef80620014004807301c211d483083a309221d74386874f0ec20cec90a931681c30b2c771839f072a072422690a301c200f497043d98db21b7435d86d70d82129c02f93172016109c51b404180b6112c2c1803705963b8c002800908ea14e4020839f07220e5c843806f04fa049435f828107b104960ce84ef0e1e1c74504924300ba0492277c19d242a13bc2a7c78310462824921812489df06742778075037e40b407f900b0eee01ec3b5427d800a0024037819d0d9a203c40388130e36417425492151412049698b836d1475010623c84750aae112c02d85831dc600dc00280090a7204941c7839500de067413e8075010e01042a786cd101e204c3ee871b0f1e4174254921502fe283a2a7c005001201bc0ce83d90a9e1c3c434872900ba11422a7c19d242a13bc3c187ef248648744e944ef833a4854927828d08a21dfc3b884ef094e4872228c1cf248616ba1ecc19d0db21b0c36e86c90d761b040bf84a72471010601b81251dc6016c2c1847908ea155c13e8087000a00241ca838f00de0674292844b0a7203fc0a28451092e01041ec44ef8efe1c3c273d2151fd90f6629c8005001201bc0ce83d908f21494018903b02fa139c0e192dd074e2d6c475917d05462824921817f11460d52151c6c1006a1b9a13ed02d086e0e32092c47900b61494018844b0a1600dc16581250736072485180e1018a40843b1875f0eb61d743ac870d0b32117c92781570709072677180a5014602840be819d0899049677180370596016c2c184f70012023481680ff006e002477182cb00b6160c22584f7011a40b47d484790a4a00c4277802f0a9e0bac13d8531041e0f3c151827d033a015c09285d30baa18a42cf81c90da61b3c8a086ca8393026c0eb81c90f3504960928129245d09f635d871d0e4a1c4403d827c8a9f00140bd804689f31c3c9408a0889ef00140de81bf245a076c79a844c89df11e402d8525006200dc1658009011a428c07e80e089af20f43c18269100511b601882e723b1112e02d8583006e0b2c23c800907260e84207808d2146137c111844b0a4a038404c80fc889700241d083930596160c207808d0a361ba4225422388f2088a228c47908ea1dcc3fa87192016200a226c75f0e9e1d74134875888970e84002839d008a10760be81a6881f077c0de406b811a428a02dc03722ae136c01b82cb22ae016c01882e908ea01ac03a84d680d7016c018806b05ca0ba4207819b0f01103e02d803100d6213420e803722ae12c417e919d10210bf602e84ab213101ae20e815b00b600c43f980370596455c1f382e505d200340028009089619f433c85b508da0d3c2778075070613dc03584091f523d5c2a5819b00e204cc92784f880d7016c20e844b0cfa16d423684ef00ea13dc01b915707060d3c33c80310fe60b2c1f3806b05ca0ba477180050012103c17e805700e23abc0c3844c85fb0d3c0ad81990ae60bf422884f98cc2117c3bb881f00ba3aba27bc2e505d220dc757805700ba06643bd440f8812103c1e7882689df00dc165915700b600c4174847509af06ec14884ce88db112c02d82e505d211b426b819b0ee9135e018919c88db19d434f80370596455c1f3806b00b600c41728539233a11b226ac10d0aad11b60c380050012203c0388573102612a414586230aca1c6c22390691019112e20e803722ae016c22584b1208600c48ce880e8897107402d80370596455c1f3806b05ca0ba42588005001214e41a7846d030e073c02e844b00e21a942b9859f2486025c8418a0f13fa01d40d681bb0f3511b617282e9089a420c253819b0ae61e0a226c2e505d2066c3bf444b869e0014004818700ba01c42b992432106283c4f5884f031a11442b2442f8efe129c3c1441d80b600dc165915707ce01ac17282e90a7210740cd86c0885b094c0d3441d80621b6c36c82e5096210742b986dc883b12a414590070cea1a7c2b084f1041e1b121f3c3a107cd01ae02d82e5006e3b8c002800908ea01ac1c98399073a41040f2834900e20c14046902d1f520f9416c877b101620643cb805d00f6278c4d942d988ea00241a482d90ee61ddc3b5928500f62b7456b8aab00ce2b4a16cc005060a11d4004834908f2282416c87f5061a201a16cc05d13c60b621f2c6d30d821b3c3658269861a2822035c05b00d6003423c854b077200c424a8493049a0cc489940ed81da12ac104c7dd072e1f6a076c27f03ae056c15381ef2126186433c86070c1e420c104819104d101ae02d803108f2141412681a680b700dc8ab84b10596003429c822909b60f9c16b84ed00b640b48e48075070605e4175807d0ad20f947718397092e05f401780ed00d604bc14c829300ae10747838095106e207c3ff85ad0c7a0b6a20ec6d30d8e1b6436e86cf0d921b2c36086c5061a12a40f78dc881db03b420e86d90d761b7436786cb0b32055c22a904908be101c7e7441d9e0e1c94427881f0ffe115482485950cb9062e35d8dd50db9016e01b91570596136c1f3847503160e3c1cb919d099e125c0ed81bb028a) (ReplayFast.packedGroup 6 0x11e423a901903c2155414f82ea8b470b7c345442f872e0e3c0208037001207b4217808d08c347040a8442f806e0104148842e8473016c1cb803700820a4411c842f8252125a11cc0371dc60104148805b071e0e5c11c819d07ca0024046842f00b213e40f6813305be0542217cfd10f0a1dec3bf87770ee61dac23081d7250a01ec7d14239833a125c0948fd1145a16c42b0405b806e01040e08291006211e429c805b0a4e14dc11c819d078a0f5c21785a30b6327b450881911475168e771819d07ae10bc50484790a4e11547e883910ac6161442888370db21ffc40787d310f61c942c9846102b6101c94a84531dc116162558815096a1e3a2b1ca3f13fa283c50c821b255d11560048475037e15e403a8349262e0db4367881f100e12ac729442f88f2149c3c2877b0efe1dbc2898a430aca12cc2bc877687af10bc1eb877487df11544df43c588f211d40f681330ad20a4c2aa4239800a0024038806f053a07b40cd82e303c207640a884970722023202dc1c1006200dc00282c3044e034c02d8239072201141bbd24d092d08e601b804105220b0c02d922d000a0024046815107de07b623c8475021e04342ac405b838200c401b82c3044e0104148847b08f20034004847506ee0d2402d808d028a06f41738e9f0aaa15642b984fb0765016e1bb83a3066e00dc16181511f5201040e08291037e3f44018822701a608a4285847908ea14e424881ed05d63cfc13d855509fa0a842b483cf1a060f142b1902900b623ac11c92b525e60ad442f86d110563ab440b405b8f621edc230805a8ac72b0c3a94377806e0b0c02082911dc60ddc1c6911b02a10dde0028037038200c4161822701a60e4402284750452010423c81452272125c0be82e721690a4623a84cd09960e0c16383910376076c24b4269872200141ca804704d21b920e0c04108ea070414884ca8383010401b84790a420ddc1878281020a070414885631fa115e604381be8acb1e143bf84b50ed507060028d0f0ac607041c78391060a122470c4563825212520e0c009011a0702187c2c31f810706771800908ea2bdc6d98e391ada06b43cb8791061a0dbc3c681c11c890a06140830f10750dde082837688970b1c323437788f201042908037001a001424a91bb01be4b7c23a84930722132c094856302a60b84171817c85030ddc41f850f0f9504a6163828080b73ff42bc4041806e016c2c1844b0082146c094902d0aca12522bec2430b85159676481050ac70024148808c8253016c020851b089600dc1658129028a089c123849484d30e3c94f929884471bfc37b82690dcd04a60948037024a0a84225805b0082146c16590a304460bac2b181e10929158e0948037024a0a84165805b2146088c1758fa90082146c23c80050ac602ac766836723b615ca2b1c129006e055e79e81248253016c020851b0896160c7718037001211d40948157233a069c2498337048e3b241c88331249a0d24046902d0abe09f41ec83d708ae00944fe455f801a00242af4561a50a1dca2afc54b0a9a04622a7c0330b6113de387876d01721b9a277c9d9070a48743ab43d7885e0f5c387445795c62b241a989b282af04a402d80410a360014004919d00dd04a602d80410a36112c082c39f0925010602d8037059611e400680090a4a00c4020854b0a9a04a408c902d2392041405180fc820b00dc165800d001201042a5854d025204648e4902d08f20ee402d852509fa00c42258583000a14e422b8105245a0a7c04682eb0722078402380fc820b11d4004906109ae12bc1c7871d0d9e207c3ef87c5103a1eac0ab81cf0b32041419144d78efe1dbc38787710d821db43be859903ae0a9c0ab810525e912be004800500da003408c89d3085e12bc4f384d5084e28dc0c889e889ab20343f3884309564872257ca0b140a2834213908088af00dc165800d001201042a5854d025204648e4902d08f2016c29280310b0600141b5808d037a076c86680fc885f115c02c842e88af1aec02e871a88ab30e40c781911391114636381ef0d910d66367815b06b104a602d8129008105c627d8572825311e470b85248083016c2c1803705960104092902d025205c4050812e82e30014004817100e204ba0b8c009071e02340de82e7026104a601b9013024b11e423a810f09a901062258005001201040b88129024a06746eb806e824b112c0208171024a0e4424b442f87ae1b321ecd243085d0e164fe89eb02ea22fa092c0050a7200dc02d858308960104094800900e63b8c23a8349070a0e7c13e81250d761c3c38e872914120174145931706de1142092c47500120d2413e800500e60f5c2a7847500120d2413e83d7000a01cc0928a09095e00b44fe412588ea00241a4827d000a01cc29c86c10efe1ddc09284a70aa228cc19d877c87af485402f86c0870b112c7f48040825305c4070c397092d010623a800900821544830847900b61494018844b0b06142c01b82cb1dc6001429c80e1071e0e5c1cd84f7011a40b485180ff1e7e03140e1812900da0a360f0849682533b8c0ce84f907ca055c146859508aa04a43bd87770ee6117c1c24129941201640949316851b067426b88228253016409485d50bae167c35380970c460dbc254881e81c3003423c83b900623b8c0028009246601cc070828d0d9a203c40588130e36)) (q (ReplayFast.packedGroup 6 0x11d40048391069200141eb835f1d72016c1f789c7138627241a8877486bf0ec41e741c1831604ac13e8037073a0e4406c847908ea148c26581c109de0b9c2b98507076244cc19283fa86bb112c36d86b90d9e1b3420b845904e10d661aa90990d9e0cec3664355903e0cec40741e38396075c361418b800a002401b839700e201bc14e8057025609f421780d508960e741c880d908f211d429c85a30336070c0f181d902a2133c07f81ed021e0434092859106aa0d6477c83f707f244cc68882f508b20cec222835d0862195431c412b88ea002401b8391072e0e74002812b00de01c414e85a30336078c0ec8151099e18340f6412b84fa10bc23a800907220e5c1a4839d08f206741af82e70256132c0e08573078a13ec1eb818b1fa206fc0a28fab0ab210ec769829708aa282214bc7770efe12cc3c2418b833a16da095c35f05ce0b8c0ce803104fa00dc21780d508ea00241c8839706920e7429c851924f6183427684cf02f20cdc1988f7f09223f242e983fb01fe3f1490b813507ae04ac14b803303150d7e0ce803104fa00dc21780d508ea00241c8839706920e7419b817d09de1464165927b0c1a0bac27684cf066215a497585d3028a04bc1eb812b070a0d7c14b44ef833a0e5c1ce8391001211d426585cf038202347e883db07ae07b4150813287b706744da8a110b62478c4ff435f806200dc21780d5066e05f40ce847500120e441cb8349073a0b2c93d82eb066215a41af85d284fb00dc21780d508ea00241c8839706920e7423c800504fa00c427e906500e2083c84591b9041613fc1eb82df051e3ae42aa85190c1a0cdc267817d052e174c975814509de0d7e7fd83d90bb50a5e45988bf1186019c45d427d84fa00dc23a800907220e5c1a4839d08f20a5c26582cb041e0d7c2818ff31f4e3e821afc03704fa11d41c8839d052e132c107905508f20034280854b076e0cac1fd429780120e4414b927301190a5e8e7815084fb10bc0a2814701fe00dc06a847500120e441cb8349073a036423c80050a72083c84584ed03760a5c267807123720f5c3048ff10a060f6c2eb85910486105c28583f707f214ac1e6827d0d0e0bd41ec924f06bd182623a84cf08f2157c2918fd11486284451a80671475174e0ce86e70dca1be430386b8885f174c17382e90416001401b83970ba60e441718153027a053c17384790c1218347f8857309f63f1475c913d07fd016e02d842f0e25183628c85908c1300242e9839105c6054c09e808d0252069a303c05d13c60e122e9c0370ba60cac20045db80661b322ebc7071baa1b822eac47908ea053485192b71f49174e01b839108f2002423a91f30b9e02340a690a3256e156421a832b07f9173e16381bc81b300dc00480d920360b0c84d822b0b9e0e448f9839f037a02322e7c03701b208ac1618227048e147424c45c587020c522e1c5111b9a2d5466045b9805e00e401a87530d8a079c0be44f5967200a458344a98f8a1e2425c87d888f71b8437380590d71113628385728897056c0ac86b883c700240f181d901190f6e4298dd50e4d0a460d981b1231d02f60df83db10421bec3c884f5017a0a445a681b114990f6e55e83db0a22112c14883c304062c9a225c37306da291c544442f80b63a6437743b388ea132c0df8fd11672009452542d9a08a1afc94d86e485232e246f482011a19072638186e709521c1a02dd25524fe1bf2020c009000a01b43b687130ea61edc3dd86c500b212a41c24037806e11e400680050082016c1cc839d060a0a4416c82e105ca00c40e48573034e4b5c12691c91f5244ca16cc05b074200141ce8291008a137c1cc830508ea00241c9834900823b8c01b817d05b20ecc6f2856900e20bac11183c5089a0b1c47b83d7070a134445988bb116e22e445888af118206441a891d68767016c26f83a1000a0e74148804502fa0e6423a800907260104771803708f215542a982bd210a4cb403783d70446113447b8385090622ba16cc05b09be0e84002839d052201140be8399060a11d400483930692010423d8479001a0b642aa85531e7e0f4c1d942d9874200141ce804507320c141c98ee3001237942b98f9900e209ec1508223089a0f5c27c823f11ee19a41e988eb0f590a4602d84df000a0e641ce830507420e4c0208ee3006e11e40048291085e112c6f2857300e20b7c15083e507ae136c0de808d0dd205442938fa90a6e0f2c16c82810ff6202c41382f71449112e02d83a1072601042258036885f016c1c983a1008200dc217844ba50e0702217c29100b6137c1d08399008200dc00280091bca15a42178071078910be1cc83a103ca0f5c002800900e20e4c23c82eb05860b1c293808d085e12341408a01004a26e2217c25b01f90a46018842c83930b94170847908ea15542a9811304e5070623c84750aaa0af4217405b80823b8c01b800d000a0704018829100b60e7c1cd839508960c147e881c909fa125c81081e702fa028c05491cb1f5207b494e847500120d24002830520a613e425282231d322e045bb923f1395088e11186fa894b129468241c9808200dc0e0805b072a0e7c018847908ea15542a993251fd207222dbc9cb0b6248f2217c479001211d42aa855302264c947d5808d04730b9c0de405b80b60e5c02081c1006200140048239085e01b42d185b3892e) (ReplayFast.packedGroup 6 0x43c23040ab814a02ac2d18150815700e41368037073e0c5405581c901b211e421a83fd07f6051c0f6854b053e148c01882ea83db00dc0f6803881e303c4249426d872a00e20e4c039072a07220f6cff105960e7c1d083e70381072601c83a10392029401c82cb237a00dc23a84cf0c1a04120e4c475039211e42ac803907420e7c0f68f3f047700c424941ed87420e7c0f384968393029423c847502a240b415e855882e30d541df8778814b00e41cf83a1014a028c0b841c18c1a124a05ec9eb1432080c51e4039838200dc01c80d5017a002424981a70726136c18a812907fa02342ea41c1806e00e406a90a0824f1b1472987b681db14642004039817a00dc23c8475007203b414c81c10062049c27e920d0aaa0b2c306902d02f20baa0e0c0bd000a011407691852335062e54b848914fd04964d489ad043626e2076c039017a00dc23c80ed054204940f6818b1f8a1134078c2cb01e1062e01c80ed054215cc01c80ed054202f427d8135000a00240c5919d00e1062e6f28492824b00e44b280ed807202f40028045006e11e423a812501da062c2828031218e1554165902d0c1a05e40be92b883170494002812f06220f4a076c005008a00dc23c84750a1204c486382e705ca15540be80ec807302f40028009007201bc036839902570a34095409b80620dda01cc09b0072083a09ec3b11fe647bc1e54039813602f40028045027a00e427e8498807300dc01c809b241a02f40028045027a11e400484750aaa155c165902d092e062c2818ff3033f0e4c1cc834883171834261823c825700140c5409b813604ac00280bd031701140b8c49302af00c48ec409b800a00e405e803708f2002423a809b07260e641a4830520f63fcc1e981570a0a15a47d5855925b240b41fb90410119055e01b847500120e641c983491fe611e427d85570aa60af481a860d0986023204dc05b0136061c1cc83d707dd04ae01c800905c6054409581df07260232095c03905ce3eac01b82e302a2026c05e847908ea124c2e28179141218342aa857309f6016c01692e481770014022919a8137067404d80bd000a01143b9870f0546055c09e820f025602ec8c5877882af13dc095c8e90906237a076d27b0931026e01c80bd01b21bc409586b90dc20014022844b00b203b409e86e5208a08cc04d413d849a422c0be40ed8d721b8402c81cf030e0014022844b0dde04f482286e501da05f417082e5006205447d5870500ea1bcc2cb80970b3e424a076c2e703b63eac2f486f303de281201cc0bd000a011406c80ff01da00c409380390de21ae437086ef04620a140ab8187039e016409e90450dca12340be81db0e060b9c3758599055a1994742805b02e207220abc039025706743734039800a02f40768127006e011406c803902563fc40ab853100620014022818b1bca0dda0c5c005008a1dcc3b682a311d5055e01b803101fe036490b8fc5082206741ff876f0eda1c3c3bc80c5046a0a1413c412b806e00c407f80bd08f2002429c8519059649ec306855f09da12c47ac85092572136c1fd924d02fa10cc1e4870f0f06070c1b4826c824f00dc018820f09fa082c27f8ff105be3f14078c5190c1a3d641fd403980620014022844b00721e9c3d187130d8a16e411a80590137220c04d4039806203fc0028045007203c438c80590d9503c60c383d7071e0e64141823b08960a2420a80f1006a016413e828712661c74392821704361464756872a81e30a0c07f86bb0db21b3c05c859906aa114408986d708921164750812680730a0c11d8005008a04ac144813d007200d435f86bb02fa02e40e180f0827b09f44578201115904ae141823b0f821c6436580b9039e03c64428355137a085c33240ed817a001402280d901da04f40ab919903d20b94126819f031603c440086f70f821c6436587a700b202e41aa82cf137903c606c80bd01da04f40ab8005008a466412681e905ca067c0c581c10e0a1b6c393812b0f72073c07841c181b202f400280450a7203fc076813d02ae4664117824d03d20b940cf818b0512112c2cb841303820d6435c847b0dde073c19186f302261c0429687090abe175c278870686b300d435d86c501720d5416792e486ab270458d818f16810b3e10c821b0af90a2637886c70e2a1e8c05c8f1083830a1c13e84130b2e112c0e086b901361b82143d18f123e063c458427d9246251c0c788b48383086410d90fc83170014022876f0f021dcc27b876d0dce0a8c46f88e111c6080c10c866282af0014022844b0eca1d543ac86e50d7e1c342cb8243006a026c0ce874e81370a240e78059013622c416788b4827b02f4828412b8db61c9c02c819d0f0103b624980bd885e03b40a2814701fe09f401b80d502ae062c095847500120e441cb8349073a11e429c819d07ae04f426783db1fa2157c2c88505074e0fdc1fc80bd204e0f3c55e8816827b10bc0768145028e04ac14340ed82ae07040c58037073a04ac3f9827d085e035423a800907220e5c1a4831b01b211e429c835f1f56155c2ac82cb205a01d404690630ae60f5c26b84ed0a0e274c98b84af09aa0fdc1e4835522ae12c409e835906ba0bac4f1822f0f8603b43d4435f85ce0b9419b841c82af062c0ab812e8383062c095827d006e10bc06a839708f207042a5850506be043c097435f833a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x63c52b417f815e00e4004808f02fd070614c9176820b02bc05590eb001200e4047800d020a04541cf8315064207040bfc17f031107061cf87890f1607bc3c38299230a083209ec2bd159504160048039011e02ac05780ff001a09bc082822f0062070409e917701b607140e8817f890e05fa0e8c0090072023c00680db038a07243b587310f221e240e8879d0dd6119c2cb80c720de063452b41c594fe2a0c0c48d8d14a507060828031001200e404780af03822a440c484f30f3907060828031015e002401c808f039206d43b587310f221e240e8879d251a0a0c233859704a641bc37541b582e6080c0bf413d801200e404781c90f0e1eac39987a30eda1ee40c48155055e119c0e28597236e177c2ec85f90c2e0a2c0c687bb036a153425c87bc820b02bc05580ff001200e404781c9219e3cfc0f381eb020a04f40bf818904061edc3d587a326461d4a0c4c289151d05fe1438af4827b1dac39887910f121e1c3a8879b02aa0abc2338231050649e42ec8140820b2a0c0b9928d0f0d02be05590eb001200e404780f1015e05fc19040af80720c8c05781ef027902be01c832301e202ac0e480af0e621e443c582af038207440c48105045e08c486782ce83a307243b581d107421e6a0e0c0390f2203c4875837306e20e7c18a828d19c106263b58283027b083c167410580721cc42338155006e14e45ac87a1225615342a88519073e1e7c3cc879d0f1a165422384130c4102be01c832301e202ac87581c905220ab405781050e7e1cbc0e2813d0e5a059c6aa836f1a9605fe1cf8314827b072401c872f01e214e40f38f3f045e00c4129824d0e921b8c167859702b2105c14186170c361aac2ce826d0e9a44ac2a6850b20121d2a082c039064603c405581c900fe1ddc1d0813d1e7e00c4082413d852203c40f392dd0eba0b3c0b3815d194502be0578736815700e409e80ab02af0e8407840af80fe1f7a055c0090072023c0e4835d015e002401c808f039202ac0bf81570ed61cc43c8878908ce07bc3c3818914de0404765871083130abc0aa827f04c229b45358887028208540c4889c82af055c13081af14d905fe3c592b1035e055e5598487150104f605780090072023c0e4813d02ae0d7c0e080ab059a0b743bb87910f8a05fc0f7918f0f56059c126875c86bf002401c808f03920d765418173154e1dac0c88abe838302bc09e8157001200e404781c903820b3416e87770f221cfc3e2817f03de29bc3d58101041a0a6438e42dd8fe60d743a3884d0efe1f4c3cd815508ce0abc11b827f038a05fc16e918f0bc208640a1435d896e1e240f78355841e1e1a166c7eb0f1612dc3ef41c194f22ac45478af521fe2bba0abc0090072023c01b803124f63f44055413d815e00e401b80f1073e04f40ab803124f60b3424b81e705d5055e01c810501e104f601b80af007203c41cf847908ea0b7c09e829b0382155209ec2e505ce00dc057803901e20e7c23c800d000a11d4249927b02ae15547e88559092e04f4150803d01b60d52057c039039200dc057835d06be3f4415f860d04e60a4c0828005001201cc04780f107ae26b44db89a7135626cc87f89a486bf00240478005218e01cc1d080f107ae26dc24389a686bb02bc01b83991fa20afc306919c815f02bc0048039011e02ac1acc39b01e10b3e3c387ab00fe1cca057c2cf001200e404780af0ae6002401c808f059e11d41a480af04e60b8486782bf039200dc23c85531fe6431c002800d001201cc1aa83db01b60f5c8108eaa815f072401c800d000a002417382e5051e0a4c03983db07ae0e84057835906aa1a5406d435581f20d521acc00508d50b3e0e4803906b20a4c16743598072072409882cf872e0b3a1aac05b09e90b3e004808f000a01cc1cf80f107ae26d20e4c1c9073e0b3a191c7350f8a01fc3c442cf833a072405482ce86432af40b98790859f0b3c0e4431196ca06bc5a142cf8742026a11dc23b24990a7e18a81ed053e0aa418e8a97057b06bc55442a9953206bc555429f8ffe12dc3fb427d89122b2a0f6c8cb035e23220e4c1ed053e072413e42a3890e3662146c4871c450a2654081af14fd0a1e55981af15410a16206832084fb07b46f2827d07220a7c24b81e1033509f60f6829f1bca00e4004808b037e03c413e8fd1151e2a7c56085a303363be417481e120fa08a457b821b0d8e1f4c154875484fb07b46f2803704fa0a14249427d83da0a7c6f2833704fa00dc9268495050b168c306427d85d2066a13cc383011509b67fc857b0e92143c39a41ed833a001400481ed073243447c641ed807200dc00484750b4607b41cb838f01164254267919d006218342d941ed833a168c01b8005001201bc14e819b03c207b4135860d092909ae23c84750aa642142aa41ed80120674002806f053a07261f6819a8137026c24940f184d61cfc36780770f21036639b86c900ee1e2a055caf5090e2a3a052cacb09122a3a01cc26d007200dc05280ab073e0e840e481ed086a03c401c80a5006e072413680ab03da00141cf8315086a0ff40a391bd07420fec82a80d5021e11d4004839b06920c1406c84791fe23f4429183db09fa4a7402d84a516ee48fc5c041ed88ea00241cd8349074205340a8902d1fe6035416f82e1025e082c02d83b2815702940e48039000a00241cd80ab00e6) (ReplayFast.packedGroup 6 0x5cc01b83d50522085412f81ad1aba31146b28289875e3b54889421585220852039c0390202068c12581c901ae0014004807307220e541c78071060a025c0e882910b6207ac6828193196d025e0d18189012e05fc0b8877508ae0d5c1ad8ac682e3063c0ca8aae80e705c401c81010346092c0e480d7000a0024039831b073e0e5c07880710312025c0bf84b70eee4a5c02e8806812f2bbc572923f07b501ce0b880390202068c12581c901ae0c5416b8073059a12ac14481a301e201fc1cd873c80e700e40e480d7020205c416b81a300e603c4148839b100e12ac6d781ad1ac901ce01c81c901ae04040b882d70346092c039839b100e12ac54e8aaf035e2bba039c0d7007204040d1824b031200dc03981c902e20b5c16a81cb09a60e8c367836900ae025c2da867d0906136216ac31509a63e1416a42d78346092c397877700fe12dc0c4828b89062bba0cfc31d1e0d05c601c81010346092c0e480d7000a00240cf82d705ba123c1c983a1060a0c540788071031205c43ba877708ae1a0c8e9817f035e48fc55641718516201c0b886ce85bb068c125800500121d1c3bf880f05ba0e441ca830500e205c436c42dd903e01fc0c48f9505150b5e0d1824b071e0e641cb839b103e1dfc18a80f105130a2c0c4419f80e6072408080d7007200dc0048433033e0e641c782d6833f068c1258005001211d41a48391072a0e4c18280710e8e1dfc36c880f00ee01740bf8682820301cc01b800908ea0404144843305ba067c3cd42dd89a60b743c8839106f20b5216ec4d3001211d41b5834905af0e5c18a82d5a0fe0fea144c1c902021dac06b803904960a241cf839b07420e543c7879b0f220c5425582cd859a0b5471983711c410b561b9836f1c7d0b361458a8c8513092c3b58289071e0e5c3c880f1062a0a2c5478a8906da2a1a145c28b1556064456b428b85160644558836d15590a2e85d8aee85131b0c3b58005001201c43c7920102e301744f192108203035c03981c9007211e4002800908ea06fc0ed826d037a0b7c1709329260e1714051808b0726113c8a5838f092601c490b84fd026a0f5c145802d231e28044fe806713f5035e01c8479001211d406b810102e21554077839507260e3c26681a31d7a0e4400281c9001201c40398569006e3d64249907f242e13f41fd8fc5026a0f5c14480270517282491e89c4851326e44d689a913563ebc4d24101a50e035e01c8037001a00242c3858324da035c0ed8fcb0376024498385c504a6036c20040d7a55a00e401b824b00e607242c1926d0b0e00340028009072213041ca838f06fe01c41fd840101b6094c06b82eb0ad20a2c1eb8ff5059a0fbc50481010aa20a3c1448027134e08044d64101807200247fa8073039200dc7a083b102010b363b7876b03a20492145c073052604bc21a8f4081af003401c926d01ae036a080d2210516487408083d90e790a2e00287db0fc21fbc18187dc82030404907921c81af094c0bd80fc80e701cc145858301ae0ba416b40d781ae01cc01c80370b0e160c166428b81ae01cc01c828a859f05540ac86e285170a2c0b8c00908ea03bc167817081df0e0c0778278859f0aec930428b81ae01cc01c803705160b7c1739333059b4564006800908ea0b5c12980db059a3d6420042cd87220e7c045839d0376133a15ec3d916b5035e06b847500120e441ce807323e600e498384cf1d7a0b5a141c76b05061e1a139c005008e096c135c0a305a905c626681058726134206bd2b900e502ee0168a7e815f1eac25c87868157121c46c407380e602ac12380371f2e069a039c037015640cc0578f97042607241ea8479000a002423a810505c60b9c84d822901ae0fdc1fc82bd04b209cc2b9826b0aa6106421b83cf00b602ec34b80731d7239a40b842bd815600dc819810505ce0a2e23c847522010416082847508f202ac17582b922010a1e2348142820b02ac01b8f97007211e4006800908ea0b7c113822901ae0fdc14382950542156408a843b01760412143c0ab05be08a401b822707ee035c7cb847908ea154c2aa826f08760a1c05dc39b072e02ea143c0ab006e089c06b8f97001211d4082c34907220e5405d40af806e11e423a92dd048a4b8c760820d0a3e0a6c2aa40ab8392001400480ab020a02bc1ca807084ff02140df40af839202ac08280af050e09fa144c7330eda1c4c3da810324410a1e1ca83d7000a0e44182820f050e0f4c144844f0f5a43cc3d489e324790a268138a1b040e2782143c3d7050d09fe05780ab020a072401c827e850f273424389ba84ff0e541c9824b07ae0f6c0bf876b0f361e3c2558b5b06a905fe14889a9035e26aa057c03701560e440bf80af04fe46640be927b05c60b9c2b9826a84ff0e4401891a484db076c0be82e1037902be0bf847908ea05ec13680af037909b60bf800501560e440828395008a094c1c98f750072002404480f9006e0fe41c6911b025d085665b81ad194507ae0ca818f1b5d074639780770d8107063b586c300ba1e3a0bfd2a5015504161c780ab807211e423a80ab027602be16f8573265102ae0e480390012023c05580ff015e04140bf876b0e621e443c486c302aa0abc23381cf0282177c2ec859f012e016438881d103821e1c14182310c2e22444458203111107463c48731001a036c37581c5018e)) (q (ReplayFast.packedGroup 6 0x180463082671aed039e30a860f0912039a074c7df104a14f441140e781ce180401b821118ba36e43088d7281cf00dc0738cc3087e184a073c3290c42180401b82110c36110430c860f0fce039c76780210b21039e3008619040e183407387b501d21c8c09882e705ca0a740be877d02ba1d82074c037042202e438080f701aa03f44388253187605d43b040e7806e08443f38601000a3e1c2768037000a41ac27f856f0e02211442380e701d603a429e8849200a1f3c1538cff07f6142c295860b0441186e3008037000a3e1c1e4820f0c2a183c30d860c8c4700dc5948caa8c43180401b8211121e251c4ae8611887e48ea194c601006e084430886150c26188430c83290fcd1866212842b18c50ca630886150c26188430080370422186440e8623247635e468a832907aa3c9c1a7802d1e061642194c03710660ca431485908c472074310860118c630ec31183d50652317c314c30d066a1ff2311cf27069e00b47818c5e8c3300dc31142078c1a180401b820f040e18643da8623884a10ac64546218c0200dc00691af0c1a083c30dc619040e1ed429f856b0f75081e3068601006e08441038d7f247648da30cc601006e08443f387a50856081c63346138c0200dc108800d18c235dc13387e7082246bc5ab820f0c26376230ac037087d184e10387a48c2300dc21f860f8c0200dc1088c29195648ec661460d8c0200dc1088b0f24762d02304c47509a20c82303d1cb01b9180601b86011b8634cc303802d1ba1181e0028cfe8c0300dc2448cce8a8b1804303854518a9181e1318261191d18066bd8de704ce31922fcc34f07760cfc748886a883b080c20e45e98c4e3dcc2edc3d506d63caa2ebc2bb037917560ec81bd05be066a2e9c26503e516e61988300836716e40d981b11a3516e654d81af155916de1d0808c8b6700dc74745af880a066a2d1c0b323d5167e00a886c8b2b18a431f45918b2235d488a8c4e8b2316442bd82671ba1164662f82631901161e08f93008afb020c022457b84ca09846ce452d8a5a28dc0c78cfa8a5b064c29689e88ae734dc7db8d848abf127c8f8455d80c62daa2acc32705fd155e01b88648aab014c981455387023dca2a8c3330609150e13385428a9b428c0e1454ba3f231ca2a1c4291e2d14b60ca81911419147e2c681bb09a114060c990e289ef363c27ac4f504ce47f227acea7189913ce0128ab889e3120423f848319b513be2438b9e89bb35cc55c81ad1a450b5e2448481196905c616b89ab02e22a0226cc3ab1b510d7e193835e89af027495344d5831e42ba0f0c1e12599134e5a58bae895f00dc853446180261182255c0d5029d101e2039314807b094c01e80fa88f70bbc762446b849a3afa09fc467027d118617891c280db01b403781870c5911661b881b11cf9115621c811a864b0c94272444d804200b448f4449805a30b2223cc9b086700a45d64431805a327a217c02b19351076132855d0856150a20bc365205d103620b80290819105e20b8a55003e231220bc02500464522208c4111bc610ac6e94411884e10a46ee440d8046007446443ff8606011a1f7cc7301622fea1f6ce550c0243121f4c12121e904f61f4813d152d0fa66c581ad036234f21eec4dd09290f4e0e7805d0b5d0f3e50389d5140a099450943cb876241ea1d9c63b210507760ec81dd21a906d60da818886430e341904269872609a20fdc3b303f50f1622c8766877f02c48f643b3818a449a03ec3dd00f90ebe02b923e850f0adc14343a789c244e21bbc2c325510da6058920486bf0e2c18a435d852a4c4a1adc4e322650d5629884e10a060a6c8a3431b81620372181c19d03c23e3216ec00319fd097e9828304839334ec2418c9883870ff4293412589062b22039c2c70582036a01cc261246a061201bc1c900720014004812504be00dc03983a1073a01c418a81c302010746403873d00f21b320e1c02714110406397877700f21b02039c399006f01cc19b825f0202049403a84750996161c82a803902ae3af41148037001a3dfc8d5840080e701cc24b412580e64a9409281c30203040403981c90072038400481d1059b4c1c24b41d188ea00241a481bf0ed61e443c7879b09560b347b98315065a0e7c16a41c3824a040403981c90072001400484750742096c1ce839901160c141a481bf05a904960928399024a01cc070412580e600e4004812504f2375c0048039024a0e8413c4125839211d40048349096200e400284db20aa132c26785871d7a4bac8de81bb045201c40e181d105ae1cbc3bb86c10efe1dd43b7846705a6049415785df07ae050407f813285af4c740c7819113650b56002800900e21d443b5878f0c0e1b0a080c4750346097c95581008513082c2834101801200e40d1825f011e040403981c905120e640704289800a002423a8349051201c4054839f07420c1414f80a485130014900809684bf01cc95241d195022ab4557923f135504060d18073007204041f4815788ea055c2674101842a0a4403a81a300e6072401c8005001204041ca838f00e207440f583da8203068c078839f1d55035e10a81ad1aca35546a5819106de1dda039c1010346035c01c803707aa002423a824b02e601cc2199061083210dc12f818905120b542418aae85ab06bc2418a9c85132bbc5588aeb051229e212fc0090866) (ReplayFast.packedGroup 6 0x186e020800d0c2211e41dc813901c6092400480370422001439c8fc304520b141914611829a00dc10886150fce010411183b5205a1fc43ef847901aa034c76787e30a4e1efc71385130c36184477a8e4a8c3729ec1b78c848c2348ec2148e3c844711e4006814d01aa0ee2020c037042211d402082230c32186c26886110fbe1e2c92486150fce358c3108db51b4610ac62b4621806e08440d68a7915ca48ec57c461b801a11d40df807312a918461118619008211d430884d109f1186601b800d205a0374309d00501b5184607380370c26463c30c82651b4e2adc89286108c33314453782910c21184e073803704c2098c6438c4914fa06bc308c3710f2113e6073803709f209841318c928c1711d40df92eb1d7a46b42654323806e08443ef84750f161344924807f14f22b9457c923b1561088e020803704220034002800904460c8c37a860b0c1f10fc3f3460b801a002401b8211029a001439c87df0c161e2c03f860f156e29bc2158aac8c1f00dc10887df001a00240a680050e72182c3c5807f08f210641dc86110c261efc063860f2476297a309c03704221f7c0068009029a001439c878b00fe11e41dc84750456401482c84d12492430491d8ae48c231f7c3c5807f006e11d45348aa5018e06bc3df920715f1182e20c800d001200dc108814d000a1ce497584ed0f7e031c305860f81ce00345cb81fb14a20dbc82c8b948c1721c4194c1310e2d0c8e111814d0082039c01b800d06521064295832309da18048c782190f8a1cd40838c5114de316c1b785410b221f6482c89da8c03039c01b826104c6321c53e8c4904321f1439a833b00f21f0c1cd86c6864714ac20c814d01ce00dc006860b04c2098c6438a7d189208640d683230f221804115460b8a56003423c841907720534073803708ea463c10c860b04ca15045378323200a13443d0860d8522315a305c52b01ce463c10c8419029a00dc0068da7156e316c191810704561cfc300d05906de1642295c0e7006e14ac130826517c514ae0738037171e098c5d14329829a01041948a590c2a20743a280790dae14ac03f87988a5711d40df852b04ee46f2295cebd25d6039c01b821103be46b40dd91cf210113fe01b8c2104c62f72194c041006e10fc19444f981ce00dc62b82651b6913b684d908c8653088c0a6804101ce00dc23c800d08ea0ee440e87010e8a031c3e7822b2136401482c908d109213443cc807f097243041308ab0844701040a68139844200dc2208211001a001400483290fce1ce41118139085610a40148c0a827313b42138aed02723052276cae70272303a111c037042211043f38221044613b40148b9889db10940148b96876b00dc1a18eff18b50d0e6cf803722d10ca601b844101ce0ca41a182651b4e36b45f18ab7084e04e43a243438652088401b844101ce322c62d8b8f18a229bc2128219103a1d143e7807f21364892194c22101ce00dc1308263044700a45d14221806e110407382111882463c3f38261225d010601b800908ea0d34020843c825f4a0c10c80cd10cd02e67e880f111ad010623a8009069a0d241b0839706c60e641cd812f00820ec424b8005008a00dc75d8493255a00c40be82e3211605442c7805b01e23f445254041825e00141cd8045033a0c541cc803708f200341da91cb044642f427c80dd233a00c427d84ff008205f475d92ad0a62426c078858b25063f445324041800a0114097819d05b2010405c88e90902239207bd2670f89039e11081a301ee039c0048329068613b4286c39b011913b607380f706520d0c11081a308ea05cc1cc84ce8653039c110800908ea0d242aa837b02e5088607380370422002423a822109da0d241b1832889db00dc108822109da1e2a194c19d0ee20ca46558f2f198d0ca61948d7b032a2812194c191031e2862153c19d0ee10886073800908ea088419482a7069113d641f830d10090ca6110832901ee180401b8479001a10f41da84ed0f4214f43cf84f509f615aa27ac2210f2e0ca430084790a42143463482671b0113b622780e686b3143c698427f800a124c24c84c504da09fc022422181ee188c3008037087a00141d88f8704410ca607b80e70c0200dc002800908ea10f419483b11f0e13d4276834906b2276c28c919c86b30024073847501ee0ca43008037087a00141d88f8709ea13b41a4924723aa14ac1ac8aa68a57180407b8037087a001419483b11f0e13d4276800901ce11d41a4924723aa099c1ac8a7089db00dc21e83b11f06447c1c884118f1e1e5417b878c8653188c0738601000a002423a82a706920e441828220854f00dc07b8ee30b22188c0738343072e0d8c1538545079e06740ca9284854f00dc1b18545079e06748c0415d8f221e5c186878c81ef039c075c00908ea4182073c601006e0844073815d01d6185407b82a718be48ec6ba42a7801a00dc82c838106fe162c0b981bf0f421e642a0878a81ef039c30a80eb02ba180401b82110c321f9c2c883910b8a0dfc07b4221891213d207bc173037e1e62075c15d006e03ac21f80f682bb039c01b8005072210fc307838f060a0574103c4891b71057601b843f005a0572075c0370882084463080eb08221f9a0aec601006e084461d923b231d03de01b821108f200346938dc501d63f8c82c8be90456376c10f87be81d7))) (q (q (ReplayFast.packedGroup 6 0x84400680090a5623c437a87db006a1b2206cd1a7008101de02c80410c2a00dc006838d00ee41642c54059826201041c88005071e0c141c983950c2a039c01b821108f2003423a84cd071a01dc7f19059045601640ca81fb0f7e1e24111813e80b3010423a8393099a0e34006861500ee416423c8fe3045604c41ca80e7006e08448c780d90a56093c10c8c5b00b21f3a06cc475099a1e2c06c87f10fd612d4558424fa31e039c01b824e80ef04c403c8041072a00141c880450c2a039c01b8211063e0ed403b87e70e021ff436b8035120d0c7e110813100820e44002838f060a0e4c1ca8615006e08440ca83290f1606bc31041958c2a039c01b821104c21fac3f383230fb904c603c8041072a00141c880450726054417082e323b101e60208475026240b47e4814d01aa3b8c03c838d0726133203cc131205a11e4020814d01aa1bb42938fc900f20c7c0ca8037001211d41c8838f20c20dec20c833b188a312409f8c47052217d219dc005060a00dc10881ad0f161e343c782f909ed0c7e098902d08f201040a680d50dda149c7e4807901ce463c5378c5904360dec3068788826301e4020800502620c7c6138391071e0c148fa41318262113c020431f8262010401b8005032a0c7c59480eb1f060e441828156863f00dc108833a832b01e402080e7006e084453e8a6d04c61e2c0d7837b14f104c603c8041006e084400680050012185409881950e721f9c3c5815508ba0acc1a1834d14ea29f40a08a6d110e107c2ec81af14f20dfc1c88a73072a0e4c3ed861f0d921fac18f8f06869b04c401b8211032a0cec0204343806e08440208195026201e4537833b872a03620cac04100f200dc0028391071e0c1427b83c7006e01e40ca4329806e001418284f7065201de30a8a6f076a1d143cc80770dad065609f819501cd0ca62448b288447098c0d68a7c826301e40208037037e04c41bf8591005a04fe0738037225e463a02cc0e7006e11e400682630a8214fc61383b510ae0edc2b780590f7904c60df84b10082131401b911f25d61854108800d000a002439c87e70fe21fac22e82b7044604fc1ca86c9076614ec0984223806e0844020838f0fb904fe01b84a7026315c43f740798082039c01b821100f2098409f8615072a088c4388717065203649758130865300dc108807901ce098409f80410c2a1f9c1ca83930fd60e44002838f060a1f741118323096221c438b86c905fa404c3b843238d9200dc0df878b01b204f40d9835306a210ac92b8aa48447010409f839308ea40b47e4814d099a0354771838c827f039c03c8261006e084402083910fb603ac7c187dd06f60014182844f027d01e607380370422463c03c82230c2a0d0c3f3824f84ca009455b422380f204e20abc48909ed04e601b800908ea10f48304079808200dc108800507220e3c1828079087e113c1bd837902721f6c3ee813f8f160be409e4139a31e00dc083c02d0b2101e60208479001a0e3c01b8211001211d483083b7044621c409c8079020e15bc765824f20ca1c5c387920f0a89041e3d28733020e1ed209cc0e7006e08448948cbd196210ac3f3407981ce00dc108820100f209943f3842b168d01e601b8b5080b30804586404180b201e407380370272010413082651b4e2adc1b78371027e15ea020c139006e016421f80790082039c19182230652098c53e8157190d0ca602c8079008200dc5378c5102af0dbc1b8859109f20c54769832d02ae3af407d432380b20884191802514dd0c8e0738079006e016409c826314fa321c1b783710b2204fe7bf84f8827300dc02c843f00f2039c40e8139027e08841da819584c6009453e413f806e016421f8139103a01e40738479001a0edc1dc813f18b629f462481ad0f2206fc9438041006e016421f8223001a11e41dc8079200a276c30083f70a5504fe01b800d000a00242a0853f104a208c802856f0f8e07bc3d54139903a016403c804101ce098408383b504461cfa02cc07901ce00dc0048475069201641b1819d079e15143bb81952252274a03fc4f50972057202cc47500120d341a48079008200dc1b1839907360e5c21e819d079e0c542c8807f037e4bac75e8fc9099604cc4ed82c9012209cc07d83f707ca4a0402c856080ff01fc0ce807908ea133c3b584f906e605c203fc19d00f211d40d184cf09f20dcc25b81710efd01e601b8211001211d43ef807f069201e43c5836307360674364877100f605c203cc475001201fc1a4803704221f7c0df92eb25ee1dc403c81038732132a03cc00d001200dc10880051f921ce416491bd0d920d8c03c817080ff00dc21f800d001200dc10880050c221ce43ef87e70272040c09f878b00fe4ab42c5851903660cec8ce87dc836706cc572413f806e3af44ed82c90a3202440d34103808200dc10887e70fbe003400480050c221ce423387f106460adc0df8ebd0c1612c43df813f0d6a178408180f8827f00dc10887e701ce11e4006857f1d1214ec285821b0a1e1fbc62087ed242e0eda081c0c525d60adc01b8211027e040c1944139801a002401b8211000a184439c8479077204e407183dd0c160c8a1eec61b001a11e41dc86110272038c28d8623037e423484783dc8c4700dc10887df0fc6003423c83b90fce3b3c713830d0fb60ed411084750f1606bc310839d099d) (ReplayFast.packedGroup 6 0x3bc98340f588ea1e2c26781c7091e1d5a077c059008200dc10884c301021fac0eb86c880ef01cc2858059096200dc108800d000a002407787f10a361fb403b83770dea04cc02c823d0081037622f830d05b6194c1f84077806e084403980ef0fe2146c3f690050fc6102402080590b1200340048077044e037407a808f01121304810849481eb01cc28580590962010401b821100121324261808b0fd640843ab868d241501de0068009006e0844002873900e603bc3f8851b0fda165c80287e30a160164258804100ea039c1178249048a1bd403b87a501ea0acc3c5813389863fac3f540f588c605540a185dd0bb2170430b81fd0cb503be039850b00b212c4020807501ce00dc1088479001a001400485750b2603243c581b901d61fb429090670e72055423482b71d121ac435a86ab0b3a178414380c5044e08bc12482450c2e1bd43d281ff207103ae039851d0aea0164020803708f20034004847501d60ee421f837d02060d22075c04100b23cc401b8211087a1f9c3388e27005a3102064c0590082068c11e407380b2010411e8073058e0324062814e819300dc1088073008202043648075001a001400480c9061e464c8dd86f500621d5c3f681d30a9d032601b821100e60104043808100121efc5818037042201cc85287f10562010404387df01021b240ad846500b211d42658593096201d4004839d07321f6c1a487dd0c2a1f9c2228271080e10543f180d50de501ce01b821100e61fc44ed824b008101ce004857500b2010402fc47501dd016602080370422003403987e300be03ac3ef8ecf0192162c3f8805901ea1efc0718513183e301c259830d0fd60e743ed4059806e0844064858b0fe201cc3f180590886144c01891930f7d016609b80c9006e162c07582110fbe01040738133029604e46488e511a1e36cc24491b5090e38642e58e4f00b2042c2148e4882731fc492484b3081e1faa099c0c9006e162c10880eb0fbe017c60f814f058e4922064c50b006e084407587df00e6010403a8479001a001400481310fe2149c07a82c3025e034c37a813326363b2420786c901921d5a099c0370422010407581310fe201cc3f187df08be01d4004878b011a492415a8e890d66190416d839f0fb504c601b80090b1e42dc98f40eb806e0844039804108f200341be83810c2a47fc11087e700f300b4713405f806e084403987e30082039c23c800d0012031403c82190f7e08ac84d80eb025e01dc07a824906d618548ff9111044e1f9c81d82df058230c41da83810f16022471381af013a0f840cc8133147238ec3b8871700be4782097c22b08f24b6416185210062089a07ac009011e0b0409d40eb818a01041be8041001211d407a4079818a0104004847500f203ac07ac34907362c0a075c07906fa010203cc03700e611e400691ff044101ce01b821100e61e2c020807907420e7c05180e584da125a03cc037042201e43ef80730f1642dc3f8804100ea003400280091606022c364814b0252035420787570dea03263f5803309663c1a03cc037042201cc3c590b70fe2164c0208075001a0014004837d07220e541c9838f0af210fc3ed86c90fd61f7439c87e702b6075c222846900f21bcc0648ef11d5e104c2d687ed0bb200c414380c501f103263ee805d0baa1dc203cc15b082a00d423785d1241101ce02081a300e6419c12540738346010401b821100e61bcc03c824b09560b2c0644079806e08440b687be80e700dc10887bf055a068c02080e708f200340728159046a01cc06d814b0b1e1fc42c98079019210fc10d81670fce1d5c22d80eb07ee148c1da8c31035e069474486b71e7609ec0c681e10ee103ae01b80eb01ea06bc728842b192103ae6d281af1c8901ce01b82110f7e039c0068005001201cc06382190e724b64064c03704221fc40d1804100f210fc3f386591ac501e600484750aaa0df4286407387aa039c01b816d171a2f3c5d2807303e6180c24484871ce22efc5e58f1f00b22f12039cba501ce080457d4059800a47ea020c03704220034002800900f201cc0a681310dea1ce406487bf018e01040df878b05560a440758d5e808301041bd80588193010402c837b026200dc108807309da1e2c02080c907221f6c02c8005001211d41c7834b060a1f7421e83b1027a0bdc3f040eb835a2f72064c07300b201e402080e7006e084400680050012472c16780c9025e0e9407584191f060e4418281310dea1f8c39c87dd00ee1f6c205846302a20be45c98bbf14b622540d6803923be04e20a8c073231e00b45ea413988a641d2098c03701921644039802b0a5501de0068005001201dc37a412f82720162066d283019a1bfa064c05906f20102039c079001a181c02092a5008201e4006807301b6054417182e1072200140be8395008901ce020839100b201e40028395072604e402283f7092e091c0be82e322b1016603c8041001a01647e480c900e60372064c0410c2a01e41c88005072a011402c8ebb05b2032401b8211231e2514485923b127901ce75e800d00e6036c11480d98a3a469a064c04100b206fc1bf8391072a185403c80e7006e084427681950432041c3df40778fc6032439c40598082185403c80e7006e11e40068395072204c402c861900ee0dfc06c8549032a03b48ff812f044106560028045006e)) (q (ReplayFast.packedGroup 6 0x43c07141378ede1dc43ba81ef14390176362876d00ba1ea2099c03713d6286452089c904021e9208cc049000a00241c7839500de0c141c991a7008200dc0068475033a0f5c09485710ad60b7c14a84fb022a04641aa814501a64b2497584cd07b6158c0bf85650b0a1e6a094c19d025104be80191a6825302149084113828a00944d940f9805a170a07ad203023503be17182e704e903ae01b828f04e901261c8804881bb0c0c76640498092427c24c90a10093469402492a3006e00140048031091a0e3c1ca804502fa49341738071010f15c404289410052240a024c04908f24a8c18b8037000a00240178087234a00c4246817d249a0e3c1ca82e305ce426c0388571010a0374293858f047a0364073d1711805037601b84750ae200140048071010a1634266813507ae158c51d40d988f2149c85180cc80934a8c84f804881a333c415e876c810b0f648d1407393fa00a44e84049809200140208037001a00241c9838f072a011411d849300e200c40be82e305ce054c13a8fd8806b1e3437580350d8501260688049010a00141ca80f90089012603980850092068c03a8005008200dc00480d90a32092c1c9838f072a052424b817d249a14c41738071041a15b413a8db1057a1b1443a87bb07b21e943de876d0a7a0f4a06cc0852335031e21c8ed8810b00c4170803708f201cc2919241092501ce1c08400809300dc23c80850f1a012406380730dd603643c492a501ba0b84018824d01ca1e7424987870f1649040f787a10a460d6206ec03702fa0b8c17381e704ea1b0c3c58035252224da06cc22b213614748c38498818f02143c68075008203fc002802f01b215f43758731082a031c0688788818f0abc06385bd257d0366002839521b901260168048810b012401680850092039c039808705b200ac47a408783b609fc041c03102f901ce77980ea809301cc073804900e6020c043838908ea40c404280d901d624ec13682d8810f10648c7836b006e0e046928d4f08e23512041c0870082003406e8ed880e701243c6807301b21e2407586eb07022f0449d80c7006a1cc404186c281d700dc23c903b01f60e0420082e107064462039c049231e00dc03980eb07021e2c8a68d2480e700142be824a80b3063c7e6404987020164039800501ce1e2c0758049008a3fbc0f386a314121daa072c03701c903ae03a804101fe00dc002824b07260e3c1ca8149022604343cd80470d8609d43cc871104a2094c80c827b09cd039e002808500ef4374022405980e600dc23c80d907060e4c1c083950802039c88f826d0a4640ec03b82d900b1039e01b84790f161e343c486c3261e016481d80350dd5039617082e504e9037601b8087215501ce03980d981b208aa068c22b0a3a4692039c2590702010401b8479001a001406e83fd08020e4c1c78395060a01cc3c487c10fa61f0c363911f010e166429187d91db21cd481d8469076200bc14287c880e7034403940dd870201cc002838307260e3c1ca830500ee034610c80c9998212246db4077800a0114072878880e700dc5f38bd504c6302202cc95b043223f2020c04100ee01cc02c80370702041a03bc07700e6016401b8f7f020d023e1cf92b880ef01dc0208009011e077c2e783a10115023e01b805900ee023c03980c904da068408340c980820024166408f808204c402c84f900ee039c01b82c7025248b414b80af011e0984131921a811f01cc02c80e7006e023c0ba8497066e241c48640af8ec61da4259875c80ef0164020847500ee02bc26784f902623f42057c059006e01cc08383810081023e02c80e7006e44a46134081815e1ef203bc05f008101ce02c80e7231e098409f405f80120e4c2db40598082016411e80e7006e084403b87bf00b201040db807300be162423c808f238e00c4175827b01a2130c3f58599019203bc04086c902b601d425880dd0eae08cc30e8217231e410c33e867f0b6a05dc7578057031e0a9a06ec24102f9034601b82110082032404086c900b2017c04780ef09921f7c3f1845f09861fac25880750c820b4c16d8208819300dc108805900be13243ef808f0fc6117c03b87bf0962010403a800d000a002439c82af01a2050c2ef864105b64c1c3ed408f806e084402c805f09921f7c26187eb0b3201cc03b87bf0a1612c40208075001a001400485190fda08dc04787390116055423382af073e1f6c84b84130d0a1a3c31e85d90b420dd40a083390842183a047c037042201cc02f85190fda016426187eb0b12142c258800d000a002407784ab1fd61bd202fc037042201dc3df80730a160164258804108f20034002800908ea1fc429385230b26032415880310f1606dc0dc82eb04f6017c04084ab010e1b2437a87df099616042468757089608d435b81d31e75017e02c80410012017a03bc0730a160164258804100ea00dc108800d000a002403b82d101ba1fb4047900520ce1fc439c80c908d21e2c74481b90d621ad42f08287018a089c12490f70de9037603980370422146c07587f0811f01dc0398059006e084423c85290a42023c88f84c10f16072c3f5408f80e6016423c85290a42162403b8041006e084400480dd025e089c047824709861d5c0ea87ea81bb00dc10887df00e6016423c85290a421f8c20480770a1612c402080750012031406e87db01ea) (ReplayFast.packedGroup 6 0x35c022849311ae250c4b18953134200c40d6826302fa03bc3c540d786560cdc4bf802711ad031600282e105c64b7c0be407d806e163c165807c817301fc02480411e7206fc7e88133009201fc0208f39037e3f4404d802f007e00dc05c80c5204a4674018817d05ce03bc07583630ae2035c6da8d971b460dbc07440eb817208540df83db03d6024c36040c5842a0124004847506920e8c19580d7090636ba05cc1bf0082001401a86c3072e024c76683da813701fc02480411e7206fc01f8037000a026c16c8091072e3b340b880f1028e163c7e885b103d6024c10a86c2813700fc29a807f0092010479c81bf0136051c03e80b8813706fc02480370b1e3f4446b8943125e258c4a989a104c606b43c5928d01d61e1a03fc03f0092010401b800d08ea132c26789db059201f40a281bb03b601fc06f80998a32069a048c6e70d8200cc3a7407f806e15240d3407d807e010401b800d0c260c6a01fc049000a11d403f807d01e600fc1cb83990736011c04c84cb099e0b2404840998092002403f803f0736022c1cc80c5037e03c404c8363033a05c43bb872f0ed64c9c3bf4099807e0e6c03f80490012022c0df80f1013240941cc8112813300fc1cb800500fa0e6c0238049001201fc04590250732010401b800d08ea0c1c1b08367033a4ba421c83b11f0a038c107908f099e03c404d8171148e1db201fc07d000a154403f807d013200240248475069203dc983803f065a03f40df80f10227026c0898fd104f9044e03f8041006e0034004858b0b1e4c34112811b01c60fdc21c40fd8092010401b800d000a002423a84cb099e4bac1648275212a0454766813481ef012434a83a281330024024847506920104002839d04b60e84182808b09b606fc18180f11d9a04ba03ec07f0092010401b800d001211d407b807d07320d2404c83f7087203f204cc009009211d41cc834901320e841ce8ef309b60024024808b062a00dc0df858b01e204e4004804908ea0d2418a81bf0642001418284a901421e4420891d304362b3a050c049062a06cc08c81ed025204f204cc0371faa0104006800901f901f603f8041001a0024089807d06c20d9c04c92e880fb01f405081bf00fe0124089839b01e240941cb8041001a002409d811b01320d8c0ce81710ed61dcc360877f053e04640cf813c827703bc7408496822701fc0248041001a002423a8349013203f608d80e501f9026603e80a1037e03dc03f8049006e10e476983f70b163f4404c80f1027102661cf849300620262050c07f009201047898f390276044405082df208d01f607b807f0092010401b800d001211d426584cf059216341fb807d1e720e6c1a48439022501f60248475099600dc26782c90b1a146475e807c82530db418e87f682330aa456c40f7801a01fc8f54099a042125a03fc09900fe0ba407e407f80920354020814701a6051401b8479037601fc29392ad0b1d01fe0208147028a06ec04c8e810092035476780d3006e429408c80f702522a8c54f8aa5153215dc7e88825073a01fa094c041028a034c06a80991d02051c0dd8037214a046407b80491d9e04a40a540f781ee04a40a1814d1afa06b410a821b12a605d43aa414d8f4249643c44143933e36cc9118d0e82530124767800908ea3f442548291073a0e643d087910f2e05741a483710a26389207bc0491d9e002423a80f71fa212a41ce83990692182410d8add156a06bc0ae40f791ae2bdc5478ac102ea086c3aa4099809203547678041028e034c0a2847901e604a429381410376046417581430502026419b8fd10296009456c8ac1043603da0a5ca9f004e352a0a1c0491d9e001400481431fa20e741d08399217e1a040a58291004a05746a6414b833a0024024847506923b3c56e809702b9050e6b6802515ed05060568005027f05ec86641298092010401b8479000a11d48e3858f01320f9c26792eb037642540ed8273072e0ccc76681350ae204a209cca9f005a2b62094c3d7025104ce1458a8e825f05c404b876a82330124020803708ea051c28f4113a156046a088c0ef00920aec2e7813a81df00dc07740dba2aa2efa04dc049151e06245448a8706da1e42037cfd30c95016e80d90a30a410126088839100de001404d91a7009213f40188037071e0e5406d804507ae15ac2b884fb05ce016c0be82d9115901260248111833a036e04d800500120e3c928404981360e4403791a700620124020800d000a0e4c1c783951d9a01141eb80851fd227f4134811302fa0c6c06d82e30a3a456204dc1110135045e45f896f06a6261a088c39100de00148d38395008a0e4c236409b872201bc0028395008a0e3c1c98009026a026c038406f8012012408c80d5008200340888117022a0e3c1ca923306ba0f5c0028009071e0e5403783931ed604a2088c119072a0e3c1c9804901aa010423c800d000a0024088811b025e04b414e82a1053202141e5850902662d6c02e412fa34e0e541c78031000a002409a807107fe03f2088d1a702320e4c02480d5000a3dac0188041006e11e4004847505260444105827520c242ac15f84cd04960e3485883f50a6e0f342b885088233012409791a70062010401b8479001a00140048393071e0e54182804702323c3c1818ecd237204d404282df052604cc02e8b5b0a123a0c1e682290772)))) (q (q (q (ReplayFast.packedGroup 6 0x12423a8349001a00c401e8033000a0e741d0825b09b601ac18283030f1e01c43b589e300e5003601e8057006a00341d084db00d606740e0403580620cdc0a08093005e00cc024800908ea0e641cd919d006a01d4046808b0b9e12c426580ed007e3c1c36586cf006e1b4a01fc031066e00bc02487ff103e20dc01bc2db0b2a450201ac399006205040248475006a00c419b8005073601148ce83990282015c01e8033009200dc23a879b099e00fc15282df03321dac7ad8787050601047e8805f0b161524078907f09aa0712020c03d0d86056c0f18031005e01247838e8701e208c43768788807f01241cc8475099e0e6c01e86c30f3600c40178033006e054c2c780f11fa23c1a006c03f006200f40248475001a1e3c02080ad014600d2020c05720ba06740248041006e00241eb8f0f10260164045810d021e1f74406853f1a15016682e803d0f1e00cc02490b903a205c201fc057033a0d3c0068009009211d41a48057006200bc02080ff006e00fc1d183d706663c3c67887830eee1b043bf805900ea022c904810d021e16b43b8877d0caa0f1202cc03d0ed600240248475069e0d2401984572172040201fc475069e00340048049069200c401e8005073e02b4051830519e21dac01ac1bf04ee06ea006c057006200cc0208037001a00240ce80850ae23c3c14a82df07ae04540518152806300d426d8035096200cc0248041006e00140048475099e132c4ed803f1d7619b40ed807f00ea05f4172803101ca09348ce8493073e03742498331073e00240248475233a0d242858037033215c40428e8300b2017406881370df2203c3668811039e3faa02cc0bd024d00fe01a808f00fe00d401f8059009211d4267803321720b641cb80fc80b3012423a80350996133c164803f212a4bac0198041006e001424b83971d9a021a01fc049001211d401f80e1069100fe01f8049001200d40bc803708ea133c26589db0592001402c82d9072e41f424a8d0300620bac85f819d0ad60244042838507ae33c414c8b5b0f51016601f8497072e00d40bc8037009211d426784cb13b60b240198005001241f424a803105d642fc0ce856b010a258448189511336250449683850432016201fc03502f201d425887630d7e3c1c35f876305b20e5c3ad82fd00f6024201ac049008200dc002800908ea01fc01a807d092e340c1cf8397069200fc0df8111216e022c0a485cf245a0b9c7668571010a36c408b809119e228ec1c280ae807f0024024803500fa125c1cf81a700fe024c01e8033006e1d4404692b5007e3f4402f858b01da152407880d9118901f601a807f04da01f41cf808280fb00f43cd80330092010407f803700120314361808d02a6163c39880f11fa23bbc3d0403580fe024c01e804900820014004839d07420e6426f806b0f22023401a914300f63b343b5802502e101ee00280090b5d01ae1d08049008200240df840f0292022a02fc033009200240358fd0807b00f400481a30092023411e813100be02e201ec1a30066012401b92ad02e600f403f8081007e024c03e821501320e7c04b80f102ea4adc8c78d6f04c601ea04cc07f0066012404c808301e203140a940838742079c04184928133125c1d082d8812f00cc024800908ea0e7c1cb80f10692054c062809a80fb024c040807c812701247ca4081807a01fc02481a3255a00cc01b8291055602047e890a30b16163c17082e3058a05f404c80cc81030a4401e804903464ab4002800908ea0e741cc8349060a028203fc03301f640ec216403d8092068c9568041000a002423a81a1007a0e841cc825b06921a041818ecd00fe0a4404b403d8092068419b81a3255a00cc01b84970926020401e80b90b1603b42a480d905560a440524081866e124c02481a103464ab40198037000a011403f8fd105220aa42c5858f01da14c416f9177036a460a03fc04903464ab40b9803300fa03c495b807b00fe13fa03dc0490fbe01ec364407f804601f602481a3255a00cc155802b15b100fe019894300522412019c07f09b60024024847500fe0e641a4804107423ce401f8005073a011418281bf006601f416c808109be16bc16a4081852207b203ec0330092010403f83a11e72002423a839906920e7418a81bf064201f401f8005008a07a40be8247049a0394254808103de3f843ef40338092010403f83a11e72002423a839906920e7418a81bf064201f401f8005008a0c1401b847901ae3b34019848d03d205f4123824d05ca03941ed85711b620174282868308a2024c4ce40338092010403f83a11e7206fc004847507320d2401f8005073a011418a82d911ae25fc4c4803306de1b3a06bc07f074200241cc8005080a079403f409b80661afa03fc07f00fa026c05cc009009211d41cd8349073e0c5424b849303ce00c40be80a3015206fc7e883db014a2bbc54783af15c90296012814a813701fc03e803f0092010401b800908ea112c79c81bf1fa2026c095839706560cc419b8349064202e405280f10066051c36786bf0d861b7c35c86d92122071c23282b5047e19cc74386ab04f615fc13a825d0d9100ce02480330f221d4495a897f06de2622019c04900f61bec3ae8033128606b44a940b9807e026c0958009072e0014181409b809201fc0208f39037e01f47e8803f013602e40df8037000a) (ReplayFast.packedGroup 6 0x26444af894f006e3edc4c9415585da4bb434080991b260d3c514818f1b8e438c2f985a90ab9049e016815502ea3b8c1f9812702e6122400f894902f318c44ba4175824e00d42448fbc82ab049c2448f1c824f023407280e9865e171201ac03f006203a401a8483005a054c00f906d12f903a601a80e9007e00c4016808d007e049c056835f0519049e01f8127051a4bb400f8154824f00fc09384831c424bb401b81751f6e390a093c03f05ea007c0934035805a00d2027c4830912384a01ac17301d200fc018808d009e05dc01a8489090e37dc8988f9e806b126c24184e3006a12246f94177890612246f986370b363954709404f82e600fc018804f222e007c9844175803e26220b9c03f02e3120c90940e9805a03a401f808d006205c40ba8173015a41b482b417382e605dc00f895b116a005c67f417782ee007c4b14177831e109c0d7801f1cc23ddc4ad417385da4bb434080991b960d3c50b905f031e05ca0bacdc525da456a0b8c20702e212246db82ef012e05320b8c1710912007c4ac4171884e12246db8dbf034202e40d7836b02e228520b9ce5f1cd5043619a801504bd03a62448d7301d200b46ba40e9a5da007c4a3408d805a0234012803f021a03a20b8c18f1cc104de176813680b30bb402c416789062db20aed1e51f020f2473683931ee5041624d8583020a45120adc2f3095d0566241898c82ab121c4c541538d020c4c7b7414d890e370209dc4831c42261c9768dfe824f36444a692ed1b09024624d8090824b12244b6411b8906121c578411989120492089c4891bdd0436976801f081a046446a88d323ba019c46d40ab890e3852034c02d1b8d00fe0168113015600fc88d843721d60bc409d83870866023c03480a4811b122408d407b8912049a027c4891b0500fe027803f08923904027810d007f013c24f803f011a01ea0a3c39109c902ae01680ab009e0bc40a681470abe30b421b80af0865051e0a680ab05e2051c8758437070e00a45d6808f1e66029413790011eb905360558025093e0bc4546847f0aae2a420a3c0ab009e127c1788c2b090a155c61a410d804a29aa055c02d029a051c05584370abe0bc4057810c829f120c6ca414d805a051c2af804f25a5051e01680ab007e43ac1c3843700a612240148bf501620514974403f805a02ac027849f206200fa055c02d015504de0588058809f051c027802d026e053c0a6855f093e28247b8808d0a2105466688b4b1759053e089814d0abe32ba0a6c147093e40c4089814ba23a33420a3c02d0275050e33d8a8c827704ec089801f004a231c9768a86827704ec0898025150905065438f7f151d04ee089802522a104e60128a80826f00b409b8113093e40c466041378226457a09ac025118d013e027849f06fa0d8c1a4413389063822098c489025f120c5fd412b8912120c6de4129890636a2089c02d0225049e2418d8882370094092411382263904055c49f05e2046c00f80250aae02aa08dc1131c82127c17892ed004a155c24484871599046600f9310822f007c468411385e2127c2ab8111890e120c71a410f890628aa086c4830052300a080c483003e25f207ec2011ee103ee00f8487130103de0128ad681e3252c7db898281df120c71940e589120392076c4831b9103ae01280e989062b5a072c4831be503867078e0b1f6e361a06ec48901b3009456240d780522fd2068c489143d01ce014890080bb02cc03e4059802a004201fc48918d900f619585c4806300f401f803100b201740394059806200fc06880591869034601b844880bb00dc02e407380e6477401484ee806f4bb41938036819b14c427080cd09c200d42df83f9098e0e9a066c3f922210016002859e818b001476f40bd800a3b9205cc0051cad02be00292e6815b001433540a5800a3b5a026c0050099028600291e8813700145c34099800a396204bc0052021024e0028f228123001474a408f800a218a046c0051e49021e0028860810b001477e4083800a3ada03ec0050d250046002801080d7355c6154031806200f60208c24806300c401f801f12364bb40168c7e806300f401f807d00d600340418031003e00b462f8b11122208047ce8f6f0c060eec738886a806331ac640821b07be007c48e8f6f077600c458a4083a5da0c9c89f801f121e23741008f9d0c0639c425d902281033dbc2fc868080d701f401e803f00d60204039407f887e0bfa035d2ed00fe01aa040c081005a31e2040c3c91ede007c016891080ff4bb403f801f122901fe19383c90ab23dcc7c1830080fb00fc00f890925da112202cc47f186500f601f803d00ba4bb402c407b890e3232039c487005a31f2035c487003e246202fc483191101762418c7a80b3120c48b403d986e00f400640498052442a020c483188500f601e8c26807f152c2448d56807b019c6194037800a0bb427085311dfa465c24c82e1048e093429184bf1d06151c2c7403184023ba2006c037187e00c4976800c806300c46374037922630fa01ac0050bc500ce002847c80631224617400d805a31da004c461000b00c40048397000a0e6c022803321b900260188049006a002419b83a28013012401a84750012133c26582c904d600c2004c0350012012423a8349001a00c401e8033066e1a041d180a90146067403981bf0ed6278c3c740358012)) (q (ReplayFast.packedGroup 6 0x3401d806f006202940bc90b303420f541b581a506a6122479380c1199d069665f80351e56370a0bcc2ef009a2c2c50a40a5804607746dd403ba5da05dc006d2ed012605e40d2800d19ee42cc01483f9175d003604981a519a601bc0068179035a029401182ef004a2a2459083c10a16086c0148baf00760f541d58ee91dda190c32581f719ea3bac30285151d6214a41ad8cf8835b024c65881a5812605c20bcc093038902960118a771bf9024e9768179012602940d28353091206b20d2c0a500de024c0bc81e10349029603781c9012605e40f0803503c60d4c85981a107aa0dac19e86331cde0eac24080a483c700d424089ea83c3008c17d82ef009a00c20d6c1ad25fa3c9a0d6cb2b078242cc0d083d506d60ea20d2c48913e206941978425068106964dd916113e105e60f0809281830bbc0268035005e008c4ef917b21660d4c1b583d5067a2c6431983c1090239bc26c40a587822c92049c1c903ce07ac05282ef012606b413181e502f2030401281fd034a078c01d41a5959e26bc10d81a483cb008c66a8a212166063c014818317f217c41fc8e631cf6383a0d6c0231c2242cc0d0802507aa0dac0148ad11e522ffc898841907f2386c7998e1d035e09647b4409385de024c0fe802303d902960f581c9014a05e60bc90b303420f541fc81ac82f3008c85983f903d902960f381eb039207ec05280c183ca337a052c1fb03fa0bbc85981a107aa0dac7958f291c3a2d9c20c841b0846086c1008eed004a3e747748ad10bfa180c1de80a51dd616ec08e85150182090c0bc852e83fb42cc0d083d5035b0dac79581ac83f7008c6c341f584023e720f6c02917f107ae0e481eb006a0bbc0d0836b03da12bc66c81af0946335a0f6c03519ba019c66b41eb839200d465641e98ab618ca0e4caf30391079e037803083cb42cc0f1c5db034101be97681e300de36e42448cc283a30994749408d8906354a037c1e300de02340e881e503ce33dc0f1922b09a5079e7db91df19e644c454441e583c632c20e8c06f03c6334a046c06f03c63272037c48903ce00d40f281e301fe381c27b90b307aa023478f806f1c0502360f181e7006a07a4563808d226203340e841e99b0a00d401491df17ee033470241e78912078c69b41e5a5da078c0118dfd03c6008c53b41e3a5da445c099c023026607860118a48826704cc66a41dd891233120ebca8b193d075600f897483a706bc7f2403b828a014404783691e2a03cc01d8229058202220e8ce050ae638020e7c42b04ce39fa0e5c01f0395073600e8ba6839700a447941c7890634aa0e2c17119390656241899a8317062c1008194804700f401141c1890a122465c41b580f6487a0d9c01b125106b60148bfe834f3aa465f41a5831e19220cfc201166506765ba8cd283332ebc01a8bc2832b0814652418b962e080c59d418983122b2423f8acc831312041e840239f360624011818b031b00a4529418b83123e6c01184830052298a0c4c025004502ae27881890156335a0c4c4850912341a0c0c487182d05fe17381dc82fb0fa41f741798b2e4a22062c2f3018905760ed846a8047008c976832721a61032011cf9b03160574011915482ef348c0bac4811a5505ce00d892482db2a0400d892082cb120c69d415d977e008c54b415599b212f466e414d80462e9209dca0d00fa361a057c435015d04c621382611ef61ab444f81f4824f063c7b840ef80a20162070cb6b05f62d8204bc01f11cd00d6016803501c2025c01482dd0906459a070c035007e025c01880b501de03840e682fb00524412070c035012e0484014848307dd025e01a80970166038416e8487003e00a447e8c0501f70f247b740e1816600a40984097806a03ec077812701c20b746c9800f090e38b404b8e2b02ea3edc0868e2e81c3049c24381cd05f6383489d848705f6383400f80e10d3625b2093c12705ba007c241815312f9049e090800f003e049c04b84871bee445c4b9412782ee360c8bf8f0081df00d40778029005a04ec88782dd024d04ee240910c824f371c0598be681df00b40778035024e0b7482b412782420532077c02d006a03ec0778029024e0b746e7810d1f65049e00780970242442c6b98dbf084e06bc00f8db71b7a0644730836b03423b3c4ba83f911f503be014802d006a049c16e80fb1aea453c033815301dd049e01a812101f635cc0338dbc81f700b401a803f02e60b740bd40b9805a03b2046c02917ed00d605c802d003e023401a848300a201642a9897c81e300a460840ef803e258205cc0b9091200b40778035003e02344a48969005223ec1df83f902f103be01f80c3803e25aa05cc02d0186023401f80ef0912120c51180b91be503be03d818f091203c407d820101de06040b4816d02ca17ec0f840ef8bd617c42f28e6301de059207dc18f00ae36dc89881a11b7e0dac0d78f791f222872078cb5f226206845b2831106d6128c5b140ef82d607c2061c03f005a00bc244813a806b00b409380350b6600fc0ae803102fa030c07780fb235200a400f88fd12b60fdc07840c3807e00c4093815d05da02343408f6f01320d3c1dd83c90b8605540bf818f0186169c031417f890e28ba0bed16b1ede0f24151417b890638820aac48716dd00d6016803f0062023401a812702aa05d400f897b06be263a0bac01f12f6) (ReplayFast.packedGroup 6 0x23c00240af840203c2049c4831c6d020e8da86351ce243ec8b2406b813a004c86d4065813a004c021404d831e161a01dc2010ba500160028ce6807312c400240198922148a002c03b0046023c049803b0046023c00c8c9b163e3304026800519a232bc011803f19c20bcc0148bad016602644f2809f185a3edc1308ceb035a00e2002c03b0046023c64d804d19822c7c0028c2d195e008c1f680fb19d101460598158809b00ec01180648077013401d800d003200fc7a7803b25da0136047814b011e024c047804d19c2338c01d8153185a326c0f080ee809b023c00c803f193500ee01d80510aa6019200cc08f0032020c047801900463304676806b185a0134657826500462c7c1798c9b00523edc72a8bad19d617cc05981590b96026420c8e7713c901ae047801900d6020e011809280d70064047802319da3304657802304c6326c0d780291d362eb4109821b1e2a0fdc675404d811e006401181548073467c2e68e768033006405f804d00722c6c6678c97195630a46628429202e17cc73892ed20b632fa01cc0bf009a003404180af02164bb40eb812305f6002403583c103a2277c01c89a682472c7454280391959042e0d980af817e03a40264083817e013400c80e914d60094612404d809a00ea035ca45004a2c5a026c0bf003202bc0268cc500d6330c2f481a680d73314614842912460e1c65591d11d9e0f547ee8ccd003a16fc5d44051810605e2026c0bf00d601440268cee80a302bc035812500a2048c490801f192901ae0928049017e0494057801900d60994214838700a617dc1ea8f1f036a19142e385ef02163f7c0c24125817e049402692ff19dd049600c80af017e4bfc618812511be007c58b4125806209948a9862720da0f5467a8fdd006e33da05fc019011e2c7c6608ced19c630b40328125150e32bc01cc4290c4a06c42f985f1007239c473183ad017e174a092cc2d04ca338c58f8caf024a334409083c109423a4c670800913c904966168ce3024a054c670412599c630b42148b1f03a632bc086c9e51412161a041c01f1e9d00ee01d801b003e29fa028c929003e327201dc135123d0066047801901060ce401d8b1f198233b46718caf084a098c250845907760f041e18a8719a233a40288015026e3ae45d6834f032e0cfc0f48cea81070064032808322ba0134057816d084a098c22c810d003e231a041c0650032020c0c6804d015e10940918b1912423254656905b0c863bac0e081cd019a0efc65d83d50a2d048e2508123003e43844924123962e0f0464c408380ca00640418125015f32a400f8934810733142f48cce80cb023c0aa4019811e0064041809300ca4a2c0b980af02723252057c08f012606cc09181a1065e02ba091c123004a0532057c36b04c642c40579151004a12f4653418d9246007c64b4065831a01920d9ca93004a32a20c6c08f2516024a0b9d15f192d048e0c68a7e81273d8464d408399c22a2400681b280cb020c2408064810705cc5424065951a006c4964019811e07740f181e5070e06840d381e5003202c417d8092803307941c3805101060064032812301250796047814a83bb023c0ee81e399c23274006801f1251077607f808f03ba0b7464d81e1805245ca0eec08f01de4bfc0aacf5d1935048e24091631765021604280aa822b10a41328122815f337c0aa8a848127024c5d5409f85e602ba049c0291931023e049808f090200b4650408f805a3262032c2f1011e051402a91d51e72019404f85d7022907260108179a2f22492049c09302f107161cd838f1e7106b620c815987ee3c82086ca7f1952109422c409382b2024c226802d0166016400081c48177009c05d40938862024c75240c182a600c2049c44d021a056400a809305da054c018808f004e0302086c093005a3272060ca7f1f6a2a32049c17903923a940168093017a32a2049c0210056247c5d28093021a06b405980c083ab0d9479b41d386ca40520e4c02d038b329423f8ca0835b015409b41a588fe32e2049c027012503066128c9f0182329a0cac47f13dd05e60168ca2812700840494159805a3df2060c3df0aee150a049ca7f0142247a039c0c1003e01340608073006a0ce404986271ee60f541b58f2b032904ce256833e824b17a402640f1831e3e2a060c0c100e6120c00d855315390306241833901262502039c48900de0ce404981d500de00d4026801f04360ce404989771292109401281d31db6233c89a897080df12240b2404d80460ce4049804d1256007c0118c9f009b01bc092833901260134099801f0046030403988bd04c6063c3248f8b23ba23b2043c26304023e2a026c06f009a005c04381330046120c0784133804602962418d5a80e7008c039893e80df01bc01180a4824b008c68e833901263562060c93f006a2652052c489003e34e2037c3390126008c092404d826601340118cb3067200c4130802319f633fc7b9801706d627a429683571d2d013619c80310266013416e83390126008c037848300362ba403e852d1ee208045bd406f80460562026c023025101266848cd4801b003401d8cc30076003424492ed1b7100ee976803b001a01bc02680a502420122052c00d01490136037800d006200ec177804d014a030478281a106d632fc50a8035031e370c2128e6109ba06bc8988dbe8183))) (q (q (ReplayFast.packedGroup 6 0x11dc2c18018828b3a2c00240e38292027402d82f305de0bc406780f302a2037c0a283fb01c6055c01a825119c233dc1ef821b0f99055e0ab82f305e229dc0ab82f1006207045bc8e47068e33da0e0c2f105e61104177821b0f9a1f441ef8e2682af0bcc17682ef05e2334c6f78dfd1c0a00d41ef844118e220d2071c2f3028a0bc401882ed05de038c0ab90a5088231c441a884b0fa2144c6a0415785e60bb41778539006a04dc1228cdd19aa09842138e7481c70bc401882f305de038c01a8137045a0bbc005802d0262086c67540e385e20bcc1778441091230c43e8821b005a33aa06fc2f3001e0bbc1fd80e2819f02740078065207e037c067815184be08a20a4c0bb09120bb41778220811311dc044828881eb0bcc17683cc819f003c079824701bd022623b85070536140a02dc08905c20b94067812d04ba14cc0a4805b259e097405d800f00160bc407a827502a200c20a4c53308ee11ec292405b88ee016a096c2f308ee0bbc0968249038104b612a825700c9033e17982ef080608ac0ab812d02ae0bcc11582ed166a0bcc177840305da033a044c0890292055e01482ed169d0526179808904560bbc20182ed025a0524067c0cf16e62eb2067c2ed07be1f3410d80ce82930bcc1768b34825b0bcc17682ef043e1f341f583e303f10226179847705de002c096815703ee02ec04e8e5d0112052411381c3042a160c0cd41f782ae04b4179847705de002c01a81f7013a39740448149044e070c10ac3830b1d07de01a815705e6003c00582f103ee089c15c82c308a907de01a815705e6003c23b82ef001615340fb92cf01e907de179847705de153401a8157001e002c1788455057e070a0abc12d03ee02ec12e815683ef0bcc23b82ef0016027486b808904be4b640e1415785e20bcc2208031042205460a881f70fd105461768156818f0bcc00782f1018e05420fbc2f305da0bc463a412d825a05460df801302a206ec05381db21b50546179847705de0b042c481c2825b0bcc00782f102a207dc063c12d042a08e40a480c6847301ac0de4215857608e413a412d85e6003c00582f1002606dc0dc843905d604b4914821483ef0bcc23b82ef006a07dc04785830372089c0e141f785de10ca0a8c2ed05de0bc401880e903ee098412c8035005a054212cc2f105e60bbc220821100f301e43f441f785e200c417982ed026e09640fb810784220bc4179844105de109c08387e884d345d46c142498492091c032425f80160b0416180888247048c54e4197a1fe02e20c4caa1032e062455092ed003e23620cbc02d15b5046e12e801b80462a640cb90e70036232400a91fb0235074e0e98aaa84bb00d405d425b84c209946d3425997ae2d2c6c2425384c24622128cd51006a33ba121c2431a31006e010801a849f00e4651424d831605da025c09d0096051413c424b806a001209bc035196a00e409b8cb682b7056c66e4197891202ea0acce7b032e180c0ac91728037006c54c424599a200d46fd4243995e00d46ce42178c6a39c410b423f847e090c8ee806e848708fc1218483128200745e34243801a0906192806e847f08d411f81b3890606ca11fc31900dd08f618180708337012c04e819b04763d1472e838f202908ee0cd809d0096004c11d823d028a4c1c7a5419b813a004c0cd8e5d072201da0cdc06b033508f60ed819b813a012c0de82df058e066c045838f1e6d01ae17481db00d508ee0bf81bd05be437a11bc4870906359a11ac4831a9108ce1008b36836700844a041a1870e3dfc0d08f7312e105b645b835f118103a60b6848901d101b604e8013009610ac133806c81d306cc27981b30172007c0748958836702e497688cd01724bb405c92ff017205b41198035003e06cc4b342338172008c00f92ed12bd05b60b68f7f017104d67bf8023026908c600f892e8247120c05d40b9817208c208ec08112b501b6036811d02124c042e481870c66048a051c0a304f108c60168cc0845f00b401481dc844b023c668405187ee01442d18145087d088e0128aae844300b406c42198582432a10bd1e71e9221aa10ac04b21c903de01680f6841b00b470f4097805a025a104c02d1ed907b60f6843d0ce1081e0168e30840b00b47dc40d7805a035a101c02d1f7507fe00f88b883fb00b48b541fb805a3c720fbc02917b107b61c4902f03d70e6c79c41e986de0dc46fa41e7883201420f2cf7f1c150026004800c83c7009400f88d4839b44dc35085d2822f0094016811682870734498411b8236050a0c2c1851a25013e02784a48283008c17d40bb83c6050405d8a8682830c2c0f180390281078e012802703c3326c01c8f7f19450206212808080670bcc24e84e9006507765d880231759075e01c8bb4812313ac04841cd890e07320e9c0211195074624e80c4839b120c4cb41c187fa14920c1c5f30c0607cc0b1818281c303840908b5e836717a44ae41b1802e47ea02ac49f086e01548304147828e3f6a0d6cad502422b120d3c03909490136215804c831b008c0724185890e120c7264179811e33820b9c3450b7105b601c8cc882b318d4738814d80060c2209cc17b19c104de23f8cb9015a06d209ac03919f904ce01c8cd8824b03946684123a20e0cfa085c00303e639cc30183bb0c6a04ca003c003000e099c77d90a9021102fe1318f18800b) (ReplayFast.packedGroup 6 0x277465084190a023a7473b4057817a0112003c26708520eb4749864513ea171c2f78365000d0136026800e803b02cc00e802102a624da026c02d0032048478d8c97162e02ec0478c9904c2109c085818b015a32a4038811f089a01b44ee400f824201e4059808b00ae023404a8099001e038466882451bde013401281fb143e01b40d6400f81320254045808d00ae01fc6708427000a02ec130800f02b233ac2578ced19ca007c0e7892700da279203fc07f02f5026604a808b00ae048404682611a8a34d459884270216080464d40958092022c0468057012a059c58f40958242049401f809301760014676841708520432049c2010906049c7b880f7003e28ac0c381d512f9023603c80b125a9022e03c80b125aa022c0908124811732bc11a8caf01da022c04984290119024e01f8092811b022c0b38265040200ec85686030776172c73c8e77021d022e09c8d19195e01fe01a801f00fe04746e8407f8116109c03f82010215022e01a8b710102025a03fc03504ca054c104407980fe01e4045407f80fe01e603c808d0002011423f8bc7011b01e400083a5011a060487c408d80f2023405a80310132000401180951f1e06440cb8f7104022c2204ac079011a02d4018809900020e945eb8dab026e2e9c20e8be280f3025403c80cb016e03fc046800f09062e2c5d781d7095e2eec00f808111e502560658099011a30346088bdb17662c1401a820118361094131810a80f3032c04c808d012a30345d9807300f10256065808d013a028c04a8483174d02560658099043602dc07f808d09062e2c5dd8baf012a0f7c77340a389062ee204ec137006a06640338bb8813303a45de4095811a2eb400681ca811b023404a8f7f01cd023604a808d090602ec1b0902e812b023404a8bc7003e00b448192ed1805025624181d6811b01fc045c08b024212240ee408b825e2eaa03fc02d01b501e60168c0280e3099c038810880eb2efc0158d3480e3171c2e486450c660532035c2dd1a710186000823680b3327c025c0231935007669481211a45006e0258001803601ac02e807900d6000429c801d072e01fa00ec01b00f20d3c01180b5036203ec8d78419067e18bc2d28071038a02ec00e89f5126e2a540218060803b03a400dc3c91ede01e41b380230036007410180591a31007600d807900d6000429c8023016646bc1c7843f03d640dc0e9401b80f201ac00085390046007405991af071e10fc0f58117206e006a00ec0230002098c00e8059840601d200ec023088e008c00e88e7015e22e200ec059040203c400e89ce80f30f242dc4071840623e4692406b86c201e47b2405d81d2006202cc01d1601000602e806b0002008c6a7807101660164044c021128901e61e48173018901c6035805d0046353c0158bce80bb01ac07d805d0236008c81b405d80e201740118fb080ef2cc41008d2480eb00ac0d54071804647ec00191af08324c2c1e48fc5006200640388d4913f22cc472d8c9a80e306cc226406b804601ac01a85b3000901ae011802d07923dbc7b6406591de268c0fa893480b700ac6a3405781d23492025c47f008901267aa8d48808f08dc01b806e808b359c2418ca4808727cc0c892268033023464e400b80160262009c0270245002e23b800b08e6004c02d8065008a006403a804309a2132c0ef81bb04320e6424580a900d5010e02d847300ca4aac02d80450b12006403a800b002606ec0ed81d9014e011c1cb807080330114032805b0032048c04e80491e7201dc024805b00ca002c04e808b08e6004c265804b01a6010a025c47300b60194265809d008a11dc0098f0b0a45012602d80651cba06e4005809d01160114179847705de04b411381c30b06031c96c404580ca016c258801905e60bb41778057005e011403a809d1cba01248d98403045606a440d87cd0daa02542d686ab009621042618f071071012e1588581043a05da024c05b00ca011472e81b9036e11cc06780f305d6135c081804500b6019472e80cf01e6002c04e808b1e72006485280490a6e06e40db82eb0ad2135c17982ed08ee0bc41cb843b079a3d2c7a0815d0a1101160098045014e04fa022c04b00ca016c2398045099e0b240dd404589b6016a021c045091e010a025c01900ca016c23984d109964bac0ef908d03760aec17082f3024602ec17782f1041601e420181a910361f343f287b303de012c1b78d2480f30b1c06f404985e60bb407a80891a7e083c024407785e200c417982ed0b0611041088c410fd213dc129817480d708f402340658152002c0098391008e0e3c11e405b85de0bc402d838d04760bbc178838d013a002c009838f072240547a2807680b70064127805b0016004c04e8e5d01160b1c0de817f1e7201aa02dc489037e0bbc178838d02460bb469b813d03d21e4a025c19f1a4d012612687ae803303a40a4819b0032052402d82f305de0bc421c804b00620844024810704b601e2024c05b0292006402582f10062012424482f3001e0bb417880571bfa04ec0368e1080930bb4179804880330bcc177803500ca00641164065806a052402d82ef0096001200cc03502920bbc00582f100620064109806502f204c409b406581c6006410982f1006204dc1308e9b0346041200cc03501c6052402d82ef00160514125801901aa028a00cc0651fde)) (q (ReplayFast.packedGroup 6 0x45e2008c01f06720054492400585ae0014007918e800b00440028011007100160028cb6802301ec005801300220056006800e8023004c008800b006a007c0fe894d0bd2255a009c00b001e0c9c2b384830446002a008c0010251003e01680088017347c2418d2b0016003c00c804700e5003e2418d2b0022098c007848700ae01ba008c483002208cc07840118016090424189fc8017002400880190026005424480270246005c007800b04c2015461e4017804e048c131800b804224e40058b2f015e27da00ac12b0027002400880190906009c0108123003a2502008c01100020292008c00909120084013812309060ce44a080131a75002602480010022002419c8ce30176007c493801b00263342008c009002e00540748023006a0042011c001002e008c00a818f01d200d40158e31010e2daa015c0170046005400f8025006a0ce40158adf00262612015c0e9031e4be40268201008900560008d93048600542448d83010207f200bc017029e00ca00bc001009200cc0178017005603a40208025009a2b540058204809b098c10b8182808301240198035005e00940218ade805f00bc019c0bb00160552017c0490912036400581fa80570024024402393f2002400089f913ca00d45188a29004602040ff402381a22792004c00902023d7200ac1fd0013002402080150176002406e4015801203240048041001209a4005800900be00fc0a5801181a2122496380af16bd0026017801500460044004803b00ba36440188ce1024e08045b44023817603ac11a401b89124472009c03b01810026513800b12f1001605d838b1ee632b2000c001000a0024243805303110026012801a800b02ec000c033000a01342408cad00020692002c04d0906006c074802b009a0014011805104c6004c0c9864900121204031821b1cfe079c66e4013804601340098da080a3008c00d804d000a120466f803f19a6019c0ad4023803603a40268013004600040288263032a064c07c8f8a80a3000400280910309013600d8023006600b46724033803600b4026401b80363284037801b00c2328200dc01b1ea1004e02880430016004c03781c8802700cc02880190026008c1d28d191a9234946a6805900ce0644007807725f101460218051005a008c0924051804600b40c6911c8067001420b8008802700140198005001600ac2d98050800b001400980e9000a023c00981c6800b008c02680048027023c244808f002600b401080611271004e02d802d0025016e016808f00d2023c030800b011e00ac4fb8b2f040203c40938263187a027c007404f817619c4047402b804600ac0278c9b009e016c11b404f8052013a015c02b009f013c242848900b62eda027c04f005a2e940308bbe809f0e940ee8023009d01a624480611a2d018e0b8819c80bf044c670405b80b612241d2805f1efa016202fc3a5045d016e000802300ea000401180d680a7000408c404f890e1224602800117e90136011811100020392022c015012d01068b68d348013074405540038006002201dc00301dd007600180a08023000c04d400b8006002a007c04d001e0004022847f1ad5003e654804d002200640078d4f004e048c0218a03167e0074690818f0081007600e800f8022003c0264011809a014c001804f05e2008401d801080a7013c0298012809f353c945804da09e350a007c237003200dc007404b84ba293a021c00300f90106001833901de1a046248c41069e16ac031403b802a251200ec0891a9d003e0398d32800f054c00c40038076000c0078cff003a10bc003403b8006003c67f801d0081003e00e800f003a001c01d80430056012a021c48900850106003802b046900ee02680410076013c0a08ce2809f00740358d46809b331401dc4890075010e01d8043003a0182021c01d00dd010601580068077007469c800705ba016a00ec029000f01e40598007003a0104021910f22062bfc88480351c2200ec2ff85ef009a37c40f2901717a5013601680408087010400380790166122466281410459010603c80b3000e007443f8d38803b001c03c80b3003a327c03c80b3000e029400ec2dd01720104016801c8083010403c80b3000e02c402f401d8082007403c80b305ba001c89180931b25010603c80b305ba001c116401d85ba001c03c80b3003a08b400e800700f202cc64f401d800e01e405980a5000e01e405982dd00d2001c03c80b100620b7400e8041005a448a020c03505ba001c03c80b3040e08040e6834f0d02081200ec00700f202cc16e820c800f000c0038cff000e01e400780e900820034090866f0162048401880b3006a31c400e40418242001c7bf81330082120c0be4041800e3dfc0da804f00f2048400780071efe04cc01f80b109ee120c72a85f11cc607cc1008b62803b003401a812101863c24301801f11ca00ec4bb400f824232640908164800f007400780071a3d007600780071929003e016800e800f003c03c80b1005a0134020804d001e00b400380190106003c01680070032007403c4007809a003c0168121008605940a38e79093e0eec0368b2d000e34ca036c0430242003c016804d02ca051c24f849d047e120c6b28d6b022a35a2021c04d001e00b402184831a5603f459b404d801e00b4090804d1e36325c58b80bb011e326413084170ce2) (q (ReplayFast.packedGroup 4 0x149768ace800b001c016803d00110006000800b000e0044001821b0906007c4cc40038022001c00580050002004c00a802d001201cc00f8017003217f42f3816f035e003c05f8003001a05b40d0804312d5003600080070006120c0f14003800e0004002800b0026005c00a80190bfa179c0b781af001e02fc0168009004a007c00680031efe06844da400f800e003c009802d0012007c7bf89a125da386a00cc00f0022002c0008005000e004c00b802d0012009400f8eb103e201941008163001a012c73581a0802f00140058011000e003c0098015005a0024012801f0bda17c42f38e6302de3ac40d780651efe2be40d0800c802b001c0008005001605ac0b4815f02c23d8a009c48900010046003802d00120094008800d25da44b40094011800e00b4004801f002200dc0a1401382320002008c0070002003c0168009090e007c2448fbf019a25ca007c007006a0002005c0e9000f002c000c00f0002002405d803925da0d7c11881e10003113401680010176003c00e803b0062001c64f400f9e9e004409a800e8023001400980e90022334c01f8cdf04c60bc400a8009044a013c24e84191cea021466e40159efe04ca009c013007e00a400a80091efe069a00ac0010176023c0f6887880272dd4008c011003e0ce40168009001a) (ReplayFast.packedGroup 0 0x700160044009802d004a0024001821b0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31429 : (runProg 6 (evenMask 217) (s31429,get4 s31429 0) p31429).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [63] 0 0 (by decide))
  have Z6159 := (m.poolC false [6, 57] [63] 0 0 (by decide))
  have Z6243 := (m.poolC false [10, 18] [63] 0 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [63] 0 0 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6287 := (m.poolC false [10, 58] [63] 0 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6585 := (m.poolC false [34, 54] [15] 0 0 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h50 h74 h82 h83 h85 h89 h104 h110 h111 h115 h116 h118
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u32 := Z1625
  have u96 := Z1626
  have u40 := (R u104 Z2030 104)
  have u48 := Z2454
  have u112 := Z2455
  have u108 := (R u112 (R u104 Z2481 104) 112)
  have u128 := (R u112 (R u104 Z2484 104) 112)
  have u80 := (R u112 (R u104 Z2485 104) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u114 := (R u50 Z2522 50)
  have u52 := (R u116 Z2628 116)
  have good : Claims4 f s31429 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),Z4578,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1315,(R Z6969 u83 83),Z1315,Z1315⟩,⟨(R (R Z2240 u108 108) u111 111),Z7363,(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,⟨Z3559,Z7744,Z3559,Z3559⟩⟩,⟨⟨Z334,Z5800,Z334,Z334⟩,⟨(R u32 Z1523 32),(R (R Z7083 u82 82) u85 85),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u50 (R u49 Z2528 49) 50),Z7460,(R u50 (R u49 Z2528 49) 50),(R u50 (R u49 Z2528 49) 50)⟩,Z3852⟩,⟨⟨Z621,Z6772,Z621,Z621⟩,⟨(R Z1759 u114 114),(R Z7179 u74 74),(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨Z2991,(R Z7550 u82 82),Z2991,Z2991⟩,Z4102⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z6853,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨(R u104 Z2010 104),(R (R Z7283 u74 74) u118 118),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z3236,(R (R Z7641 u85 85) u89 89),Z3236,Z3236⟩,Z4358⟩⟩,⟨⟨⟨(R u3 (R u1 Z92 1) 3),Z4638,(R u3 (R u1 Z92 1) 3),(R u3 (R u1 Z92 1) 3)⟩,⟨Z1383,Z6994,Z1383,Z1383⟩,⟨Z2304,Z7394,Z2304,Z2304⟩,⟨Z3619,(R Z7771 u118 118),Z3619,Z3619⟩⟩,⟨⟨(R u104 Z383 104),(R Z6393 u82 82),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R u96 Z1561 96),(R Z7104 u83 83),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R (R Z2731 u85 85) u118 118),(R (R (R Z7496 u82 82) u83 83) u118 118),(R (R Z2731 u85 85) u118 118),(R (R Z2731 u85 85) u118 118)⟩,Z3875⟩,⟨⟨Z677,(R (R Z6794 u82 82) u85 85),Z677,Z677⟩,⟨(R Z1840 u40 40),(R (R Z7207 u74 74) u82 82),(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R Z3046 u115 115),(R (R Z7577 u83 83) u85 85),(R Z3046 u115 115),(R Z3046 u115 115)⟩,Z4166⟩,⟨⟨(R (R (R Z1146 u82 82) u85 85) u118 118),Z6880,(R (R (R Z1146 u82 82) u85 85) u118 118),(R (R (R Z1146 u82 82) u85 85) u118 118)⟩,⟨(R u112 (R u104 Z2076 104) 112),Z7305,(R u112 (R u104 Z2076 104) 112),(R u112 (R u104 Z2076 104) 112)⟩,⟨Z3337,(R (R Z7662 u85 85) u118 118),Z3337,Z3337⟩,Z4418⟩⟩,⟨⟨⟨Z187,Z4692,Z187,Z187⟩,⟨(R u32 Z1431 32),(R Z7030 u118 118),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R Z2346 u110 110),(R Z7416 u83 83),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3684,(R Z7809 u118 118),Z3684,Z3684⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z6727,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R u96 Z1603 96),(R Z7124 u89 89),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2821,(R (R Z7513 u82 82) u89 89),Z2821,Z2821⟩,Z3990⟩,⟨⟨Z748,(R (R Z6813 u83 83) u118 118),Z748,Z748⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z7227 u74 74) u85 85) u89 89),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨Z3121,(R Z7595 u83 83),Z3121,Z3121⟩,Z4226⟩,⟨⟨(R (R Z1200 u83 83) u85 85),(R (R Z6906 u74 74) u89 89),(R (R Z1200 u83 83) u85 85),(R (R Z1200 u83 83) u85 85)⟩,⟨Z2145,(R Z7323 u83 83),Z2145,Z2145⟩,⟨Z3434,(R Z7694 u89 89),Z3434,Z3434⟩,Z4474⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z4923,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨Z1483,Z7061,Z1483,Z1483⟩,⟨(R u48 Z2407 48),(R Z7436 u89 89),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3760⟩,⟨⟨(R Z563 u67 67),(R (R Z6751 u74 74) u83 83),(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u96 Z1644 96),Z7145,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u113 Z2921 113),(R Z7531 u82 82),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z4050⟩,⟨⟨(R u50 Z898 50),(R (R Z6834 u89 89) u118 118),(R u50 Z898 50),(R u50 Z898 50)⟩,⟨(R u104 Z1951 104),(R Z7250 u74 74),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z3180,(R Z7616 u83 83),Z3180,Z3180⟩,Z4294⟩,⟨⟨(R u96 Z1238 96),(R (R Z6948 u82 82) u89 89),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2204,(R Z7341 u85 85),Z2204,Z2204⟩,⟨Z3465,(R Z7716 u89 89),Z3465,Z3465⟩,Z4526⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4594,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1329,(R Z6973 u85 85),Z1329,Z1329⟩,⟨(R u48 Z2248 48),Z7369,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3575,(R Z7749 u118 118),Z3575,Z3575⟩⟩,⟨⟨(R Z347 u67 67),(R Z6115 u82 82),(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u32 Z1533 32),(R Z7087 u82 82),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u50 (R u49 Z2532 49) 50),(R Z7469 u118 118),(R u50 (R u49 Z2532 49) 50),(R u50 (R u49 Z2532 49) 50)⟩,Z3860⟩,⟨⟨(R (R Z643 u5 5) u9 9),(R Z6779 u82 82),(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R Z1763 u114 114),(R Z7185 u74 74),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R Z2997 u114 114),(R (R Z7559 u82 82) u118 118),(R Z2997 u114 114),(R Z2997 u114 114)⟩,Z4118⟩,⟨⟨Z1096,Z6859,Z1096,Z1096⟩,⟨Z2019,(R Z7287 u74 74),Z2019,Z2019⟩,⟨Z3255,(R (R Z7647 u85 85) u118 118),Z3255,Z3255⟩,Z4374⟩⟩,⟨⟨⟨(R u3 (R u1 Z102 1) 3),Z4654,(R u3 (R u1 Z102 1) 3),(R u3 (R u1 Z102 1) 3)⟩,⟨(R (R Z1408 u83 83) u89 89),Z7002,(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨Z2314,(R (R Z7400 u82 82) u89 89),Z2314,Z2314⟩,⟨Z3654,(R Z7777 u118 118),Z3654,Z3654⟩⟩,⟨⟨(R u104 Z392 104),Z6585,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R u32 Z1575 32),(R Z7108 u85 85),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2749,(R (R Z7500 u82 82) u83 83),Z2749,Z2749⟩,Z3879⟩,⟨⟨Z695,(R Z6798 u82 82),Z695,Z695⟩,⟨Z1848,(R (R Z7212 u74 74) u82 82),Z1848,Z1848⟩,⟨Z3052,(R (R Z7581 u83 83) u89 89),Z3052,Z3052⟩,Z4182⟩,⟨⟨Z1154,(R Z6888 u83 83),Z1154,Z1154⟩,⟨(R (R Z2104 u33 33) u57 57),(R (R Z7309 u82 82) u89 89),(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,⟨Z3378,(R (R Z7668 u85 85) u118 118),Z3378,Z3378⟩,Z4434⟩⟩,⟨⟨⟨(R Z191 u67 67),Z4706,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R u96 Z1445 96),(R (R Z7048 u74 74) u118 118),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2352 48),(R Z7422 u83 83),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3704,Z7828,Z3704,Z3704⟩⟩,⟨⟨Z519,(R Z6735 u83 83),Z519,Z519⟩,⟨(R u96 Z1607 96),(R Z7132 u118 118),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2833,(R (R Z7518 u82 82) u89 89),Z2833,Z2833⟩,Z4006⟩,⟨⟨Z764,(R Z6819 u85 85),Z764,Z764⟩,⟨Z1920,(R (R Z7231 u74 74) u85 85),Z1920,Z1920⟩,⟨Z3133,(R (R Z7600 u83 83) u118 118),Z3133,Z3133⟩,Z4242⟩,⟨⟨(R u32 Z1209 32),(R (R Z6912 u74 74) u118 118),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2170,(R Z7328 u83 83),Z2170,Z2170⟩,⟨Z3446,(R (R Z7700 u89 89) u118 118),Z3446,Z3446⟩,Z4486⟩⟩,⟨⟨⟨Z291,Z5091,Z291,Z291⟩,⟨Z1488,Z7067,Z1488,Z1488⟩,⟨(R u48 Z2411 48),(R Z7442 u89 89),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3764⟩,⟨⟨Z579,(R (R Z6759 u74 74) u118 118),Z579,Z579⟩,⟨(R u96 Z1652 96),(R Z7153 u118 118),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u113 Z2933 113),(R Z7536 u82 82),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z4064⟩,⟨⟨(R u3 Z942 3),Z6839,(R u3 Z942 3),(R u3 Z942 3)⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z7257 u74 74),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z3191,(R (R Z7625 u83 83) u118 118),Z3191,Z3191⟩,Z4310⟩,⟨⟨(R u96 Z1245 96),(R Z6952 u82 82),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2208,(R Z7345 u89 89),Z2208,Z2208⟩,⟨Z3515,(R Z7727 u89 89),Z3515,Z3515⟩,Z4536⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u67 67),Z4610,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R (R (R Z1358 u74 74) u82 82) u89 89),(R Z6978 u85 85),(R (R (R Z1358 u74 74) u82 82) u89 89),(R (R (R Z1358 u74 74) u82 82) u89 89)⟩,⟨(R u48 Z2255 48),(R Z7378 u118 118),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3595,Z7753,Z3595,Z3595⟩⟩,⟨⟨Z353,Z6159,Z353,Z353⟩,⟨(R u96 Z1547 96),(R Z7092 u82 82),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u116 Z2674 116),Z7484,(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3864⟩,⟨⟨Z654,Z6784,Z654,Z654⟩,⟨(R (R Z1786 u33 33) u51 51),(R Z7193 u74 74),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨Z3009,(R Z7564 u82 82),Z3009,Z3009⟩,Z4134⟩,⟨⟨Z1102,Z6866,Z1102,Z1102⟩,⟨(R u112 (R u104 Z2061 104) 112),(R Z7296 u89 89),(R u112 (R u104 Z2061 104) 112),(R u112 (R u104 Z2061 104) 112)⟩,⟨(R (R Z3262 u111 111) u128 128),(R Z7652 u85 85),(R (R Z3262 u111 111) u128 128),(R (R Z3262 u111 111) u128 128)⟩,Z4390⟩⟩,⟨⟨⟨(R u3 Z149 3),Z4670,(R u3 Z149 3),(R u3 Z149 3)⟩,⟨(R u32 Z1414 32),Z7008,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2319,(R Z7404 u82 82),Z2319,Z2319⟩,⟨Z3665,Z7781,Z3665,Z3665⟩⟩,⟨⟨(R u65 Z443 65),(R Z6718 u83 83),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u32 Z1579 32),(R Z7114 u85 85),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2787,(R (R Z7504 u82 82) u85 85),Z2787,Z2787⟩,Z3883⟩,⟨⟨(R (R (R Z720 u74 74) u80 80) u110 110),(R Z6803 u82 82),(R (R (R Z720 u74 74) u80 80) u110 110),(R (R (R Z720 u74 74) u80 80) u110 110)⟩,⟨(R u116 (R u104 Z1856 104) 116),(R (R Z7218 u74 74) u83 83),(R u116 (R u104 Z1856 104) 116),(R u116 (R u104 Z1856 104) 116)⟩,⟨(R u116 Z3080 116),(R (R Z7586 u83 83) u89 89),(R u116 Z3080 116),(R u116 Z3080 116)⟩,Z4198⟩,⟨⟨Z1164,Z6892,Z1164,Z1164⟩,⟨Z2110,(R Z7313 u82 82),Z2110,Z2110⟩,⟨Z3394,(R (R Z7681 u85 85) u118 118),Z3394,Z3394⟩,Z4446⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4718,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u96 Z1452 96),Z7053,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2362 48),(R Z7426 u85 85),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3719,Z7851,Z3719,Z3719⟩⟩,⟨⟨Z531,Z6739,Z531,Z531⟩,⟨(R u32 Z1629 32),Z7136,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R Z2839 u115 115),(R Z7522 u82 82),(R Z2839 u115 115),(R Z2839 u115 115)⟩,Z4022⟩,⟨⟨(R (R Z774 u80 80) u111 111),(R (R Z6824 u85 85) u118 118),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨Z1930,(R (R Z7237 u74 74) u85 85),Z1930,Z1930⟩,⟨Z3147,(R Z7605 u83 83),Z3147,Z3147⟩,Z4258⟩,⟨⟨(R u32 Z1216 32),(R Z6927 u118 118),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R (R Z2186 u74 74) u108 108),(R (R Z7332 u85 85) u89 89),(R (R Z2186 u74 74) u108 108),(R (R Z2186 u74 74) u108 108)⟩,⟨Z3452,(R Z7704 u89 89),Z3452,Z3452⟩,Z4496⟩⟩,⟨⟨⟨Z296,Z5163,Z296,Z296⟩,⟨Z1508,(R Z7071 u89 89),Z1508,Z1508⟩,⟨(R u113 Z2515 113),Z7446,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3825⟩,⟨⟨Z591,Z6764,Z591,Z591⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z7164 u118 118),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2959,(R (R Z7541 u82 82) u118 118),Z2959,Z2959⟩,Z4074⟩,⟨⟨Z989,Z6844,Z989,Z989⟩,⟨Z1993,(R Z7264 u74 74),Z1993,Z1993⟩,⟨(R (R (R Z3208 u110 110) u118 118) u128 128),(R Z7630 u83 83),(R (R (R Z3208 u110 110) u118 118) u128 128),(R (R (R Z3208 u110 110) u118 118) u128 128)⟩,Z4326⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R Z6958 u82 82),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2214,(R Z7350 u89 89),Z2214,Z2214⟩,⟨Z3522,Z7734,Z3522,Z3522⟩,Z4550⟩⟩⟩,⟨⟨⟨⟨(R (R Z87 u74 74) u82 82),Z4626,(R (R Z87 u74 74) u82 82),(R (R Z87 u74 74) u82 82)⟩,⟨Z1374,(R (R Z6987 u89 89) u118 118),Z1374,Z1374⟩,⟨Z2295,(R Z7390 u118 118),Z2295,Z2295⟩,⟨Z3615,Z7764,Z3615,Z3615⟩⟩,⟨⟨(R Z378 u40 40),Z6287,(R Z378 u40 40),(R Z378 u40 40)⟩,⟨(R u96 Z1557 96),(R Z7098 u83 83),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u116 (R (R Z2678 u114 114) u115 115) 116),(R (R Z7491 u82 82) u83 83),(R u116 (R (R Z2678 u114 114) u115 115) 116),(R u116 (R (R Z2678 u114 114) u115 115) 116)⟩,Z3870⟩,⟨⟨Z669,Z6790,Z669,Z669⟩,⟨(R (R Z1817 u67 67) u115 115),(R (R (R Z7203 u74 74) u82 82) u85 85),(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨Z3031,(R (R Z7569 u83 83) u85 85),Z3031,Z3031⟩,Z4150⟩,⟨⟨(R (R Z1142 u82 82) u85 85),(R Z6876 u118 118),(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨(R u112 (R u104 Z2070 104) 112),Z7300,(R u112 (R u104 Z2070 104) 112),(R u112 (R u104 Z2070 104) 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7657 u85 85),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩,Z4402⟩⟩,⟨⟨⟨Z161,Z4680,Z161,Z161⟩,⟨(R u32 Z1424 32),Z7018,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R (R Z2342 u110 110) u111 111),(R Z7410 u82 82),(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,⟨Z3671,Z7792,Z3671,Z3671⟩⟩,⟨⟨Z471,Z6722,Z471,Z471⟩,⟨(R u96 Z1599 96),(R Z7118 u89 89),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2807,(R (R Z7509 u82 82) u85 85),Z2807,Z2807⟩,Z3974⟩,⟨⟨Z735,(R Z6808 u83 83),Z735,Z735⟩,⟨Z1871,(R (R Z7223 u74 74) u83 83),Z1871,Z1871⟩,⟨Z3105,(R Z7590 u83 83),Z3105,Z3105⟩,Z4212⟩,⟨⟨Z1194,Z6899,Z1194,Z1194⟩,⟨Z2135,(R Z7318 u82 82),Z2135,Z2135⟩,⟨Z3415,(R Z7689 u89 89),Z3415,Z3415⟩,Z4458⟩⟩,⟨⟨⟨Z261,Z4734,Z261,Z261⟩,⟨Z1466,(R Z7057 u89 89),Z1466,Z1466⟩,⟨(R u48 Z2403 48),(R Z7432 u85 85),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3737⟩,⟨⟨Z557,Z6745,Z557,Z557⟩,⟨(R u32 Z1634 32),Z7141,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R (R Z2866 u40 40) u52 52),(R Z7527 u82 82),(R (R Z2866 u40 40) u52 52),(R (R Z2866 u40 40) u52 52)⟩,Z4034⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z6829 u89 89),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1941,(R (R Z7241 u74 74) u89 89),Z1941,Z1941⟩,⟨Z3157,(R Z7611 u83 83),Z3157,Z3157⟩,Z4274⟩,⟨⟨(R u96 Z1229 96),(R Z6941 u118 118),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2197,(R Z7336 u85 85),Z2197,Z2197⟩,⟨Z3460,(R Z7709 u89 89),Z3460,Z3460⟩,Z4510⟩⟩,⟨⟨⟨Z309,Z5537,Z309,Z309⟩,⟨(R (R Z1518 u85 85) u89 89),Z7078,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u113 Z2519 113),Z7454,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3829⟩,⟨⟨(R (R (R Z614 u74 74) u80 80) u108 108),(R Z6768 u89 89),(R (R (R Z614 u74 74) u80 80) u108 108),(R (R (R Z614 u74 74) u80 80) u108 108)⟩,⟨(R u50 Z1724 50),Z7169,(R u50 Z1724 50),(R u50 Z1724 50)⟩,⟨Z2965,(R Z7545 u82 82),Z2965,Z2965⟩,Z4086⟩,⟨⟨(R Z1014 u52 52),Z6848,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u104 Z2004 104),(R Z7270 u74 74),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z3232,(R (R Z7636 u85 85) u89 89),Z3232,Z3232⟩,Z4342⟩,⟨⟨Z1309,(R Z6962 u83 83),Z1309,Z1309⟩,⟨Z2235,Z7355,Z2235,Z2235⟩,⟨Z3540,Z7739,Z3540,Z3540⟩,Z4562⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4582,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1316,(R Z6970 u83 83),Z1316,Z1316⟩,⟨(R Z2241 u111 111),(R Z7365 u118 118),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3560,Z7745,Z3560,Z3560⟩⟩,⟨⟨Z335,Z5955,Z335,Z335⟩,⟨(R u32 Z1530 32),(R (R Z7084 u82 82) u89 89),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u50 (R u49 Z2529 49) 50),Z7464,(R u50 (R u49 Z2529 49) 50),(R u50 (R u49 Z2529 49) 50)⟩,Z3854⟩,⟨⟨Z622,(R Z6774 u118 118),Z622,Z622⟩,⟨Z1760,(R Z7181 u74 74),Z1760,Z1760⟩,⟨(R Z2993 u114 114),(R Z7551 u82 82),(R Z2993 u114 114),(R Z2993 u114 114)⟩,Z4106⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z6854,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨(R u104 Z2013 104),(R (R Z7284 u74 74) u118 118),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨Z3248,(R Z7643 u85 85),Z3248,Z3248⟩,Z4362⟩⟩,⟨⟨⟨(R u3 (R u1 Z99 1) 3),Z4642,(R u3 (R u1 Z99 1) 3),(R u3 (R u1 Z99 1) 3)⟩,⟨Z1396,(R Z6996 u118 118),Z1396,Z1396⟩,⟨Z2306,Z7395,Z2306,Z2306⟩,⟨Z3620,Z7773,Z3620,Z3620⟩⟩,⟨⟨(R u104 Z386 104),(R (R Z6401 u83 83) u85 85),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1570,(R Z7105 u83 83),Z1570,Z1570⟩,⟨(R u50 Z2746 50),(R (R Z7497 u82 82) u83 83),(R u50 Z2746 50),(R u50 Z2746 50)⟩,Z3876⟩,⟨⟨Z678,(R (R Z6795 u82 82) u89 89),Z678,Z678⟩,⟨(R (R Z1843 u40 40) u52 52),(R (R Z7208 u74 74) u82 82),(R (R Z1843 u40 40) u52 52),(R (R Z1843 u40 40) u52 52)⟩,⟨(R Z3047 u115 115),(R (R Z7578 u83 83) u89 89),(R Z3047 u115 115),(R Z3047 u115 115)⟩,Z4170⟩,⟨⟨Z1148,Z6883,Z1148,Z1148⟩,⟨(R u104 Z2079 104),Z7306,(R u104 Z2079 104),(R u104 Z2079 104)⟩,⟨Z3339,(R Z7663 u85 85),Z3339,Z3339⟩,Z4422⟩⟩,⟨⟨⟨(R Z188 u67 67),Z4694,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R u32 Z1432 32),Z7032,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2349 48),(R (R Z7418 u83 83) u118 118),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3699,(R Z7810 u118 118),Z3699,Z3699⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z6729,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u96 Z1604 96),(R Z7125 u89 89),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2822,(R (R Z7514 u82 82) u89 89),Z2822,Z2822⟩,Z3994⟩,⟨⟨Z749,(R Z6814 u83 83),Z749,Z749⟩,⟨Z1899,(R (R Z7228 u74 74) u85 85),Z1899,Z1899⟩,⟨(R (R Z3130 u53 53) u57 57),(R Z7596 u83 83),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩,Z4230⟩,⟨⟨Z1201,(R Z6907 u74 74),Z1201,Z1201⟩,⟨Z2146,(R Z7324 u83 83),Z2146,Z2146⟩,⟨Z3437,(R Z7696 u89 89),Z3437,Z3437⟩,Z4478⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z4929,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨Z1484,(R Z7063 u118 118),Z1484,Z1484⟩,⟨(R u48 Z2408 48),(R Z7437 u89 89),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3761⟩,⟨⟨(R Z564 u67 67),(R (R Z6753 u74 74) u89 89),(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u96 Z1645 96),(R Z7147 u118 118),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u113 Z2924 113),(R Z7532 u82 82),(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z4054⟩,⟨⟨(R u50 Z901 50),(R Z6835 u89 89),(R u50 Z901 50),(R u50 Z901 50)⟩,⟨(R u104 Z1954 104),(R (R Z7252 u74 74) u118 118),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z3181,(R Z7617 u83 83),Z3181,Z3181⟩,Z4298⟩,⟨⟨(R u96 Z1241 96),(R Z6949 u82 82),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2205,(R Z7342 u85 85),Z2205,Z2205⟩,⟨Z3467,(R Z7717 u89 89),Z3467,Z3467⟩,Z4530⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4598,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R (R Z1354 u74 74) u82 82) u89 89),(R Z6974 u85 85),(R (R (R Z1354 u74 74) u82 82) u89 89),(R (R (R Z1354 u74 74) u82 82) u89 89)⟩,⟨(R u48 Z2249 48),Z7370,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3579,Z7750,Z3579,Z3579⟩⟩,⟨⟨(R Z348 u67 67),(R Z6127 u89 89),(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u32 Z1534 32),(R Z7088 u82 82),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u116 Z2671 116),Z7473,(R u116 Z2671 116),(R u116 Z2671 116)⟩,Z3861⟩,⟨⟨(R (R Z644 u5 5) u9 9),(R Z6780 u83 83),(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨Z1765,(R Z7186 u74 74),Z1765,Z1765⟩,⟨Z2999,(R (R Z7560 u82 82) u118 118),Z2999,Z2999⟩,Z4122⟩,⟨⟨Z1098,Z6860,Z1098,Z1098⟩,⟨Z2022,(R Z7293 u82 82),Z2022,Z2022⟩,⟨(R (R Z3258 u111 111) u128 128),(R Z7648 u85 85),(R (R Z3258 u111 111) u128 128),(R (R Z3258 u111 111) u128 128)⟩,Z4378⟩⟩,⟨⟨⟨(R u3 (R u1 Z103 1) 3),Z4658,(R u3 (R u1 Z103 1) 3),(R u3 (R u1 Z103 1) 3)⟩,⟨(R (R Z1410 u83 83) u89 89),(R Z7004 u118 118),(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,⟨Z2315,(R Z7401 u82 82),Z2315,Z2315⟩,⟨Z3656,Z7778,Z3656,Z3656⟩⟩,⟨⟨(R u104 Z395 104),Z6613,(R u104 Z395 104),(R u104 Z395 104)⟩,⟨(R u32 Z1576 32),(R Z7109 u85 85),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2750,(R (R (R Z7501 u82 82) u85 85) u89 89),Z2750,Z2750⟩,Z3880⟩,⟨⟨Z697,(R Z6799 u82 82),Z697,Z697⟩,⟨(R u116 (R u104 Z1850 104) 116),(R (R Z7214 u74 74) u82 82),(R u116 (R u104 Z1850 104) 116),(R u116 (R u104 Z1850 104) 116)⟩,⟨Z3075,(R (R (R Z7583 u83 83) u89 89) u118 118),Z3075,Z3075⟩,Z4186⟩,⟨⟨Z1159,(R Z6889 u85 85),Z1159,Z1159⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z7310 u82 82),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3380,(R Z7670 u85 85),Z3380,Z3380⟩,Z4438⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4708,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u96 Z1446 96),(R Z7049 u74 74),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2359 48),(R (R Z7423 u85 85) u89 89),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3706,Z7832,Z3706,Z3706⟩⟩,⟨⟨Z522,(R Z6736 u85 85),Z522,Z522⟩,⟨(R u96 Z1608 96),Z7133,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R Z2834 u115 115),(R (R Z7519 u82 82) u89 89),(R Z2834 u115 115),(R Z2834 u115 115)⟩,Z4010⟩,⟨⟨Z767,(R Z6820 u85 85),Z767,Z767⟩,⟨Z1922,(R (R (R Z7233 u74 74) u85 85) u118 118),Z1922,Z1922⟩,⟨Z3134,(R Z7601 u83 83),Z3134,Z3134⟩,Z4246⟩,⟨⟨(R u32 Z1210 32),(R Z6913 u74 74),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R (R Z2183 u108 108) u110 110),(R Z7329 u83 83),(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,⟨Z3447,(R Z7701 u89 89),Z3447,Z3447⟩,Z4490⟩⟩,⟨⟨⟨Z293,Z5100,Z293,Z293⟩,⟨Z1489,(R Z7068 u82 82),Z1489,Z1489⟩,⟨(R u48 Z2456 48),(R Z7443 u89 89),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3820⟩,⟨⟨Z580,(R Z6761 u74 74),Z580,Z580⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),Z7154,(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,⟨(R u113 Z2936 113),(R Z7537 u82 82),(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z4066⟩,⟨⟨(R u3 Z944 3),Z6840,(R u3 Z944 3),(R u3 Z944 3)⟩,⟨Z1977,(R Z7258 u74 74),Z1977,Z1977⟩,⟨(R (R (R Z3205 u110 110) u118 118) u128 128),(R (R Z7626 u83 83) u118 118),(R (R (R Z3205 u110 110) u118 118) u128 128),(R (R (R Z3205 u110 110) u118 118) u128 128)⟩,Z4314⟩,⟨⟨(R u96 Z1247 96),(R (R Z6954 u82 82) u118 118),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2209,(R Z7346 u89 89),Z2209,Z2209⟩,⟨Z3517,(R Z7728 u89 89),Z3517,Z3517⟩,Z4538⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4614,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1360,(R Z6981 u85 85),Z1360,Z1360⟩,⟨(R u48 Z2259 48),Z7381,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3596,(R Z7759 u118 118),Z3596,Z3596⟩⟩,⟨⟨Z354,(R Z6243 u83 83),Z354,Z354⟩,⟨(R u96 Z1548 96),(R Z7094 u82 82),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u116 (R (R Z2675 u114 114) u115 115) 116),Z7485,(R u116 (R (R Z2675 u114 114) u115 115) 116),(R u116 (R (R Z2675 u114 114) u115 115) 116)⟩,Z3866⟩,⟨⟨Z660,Z6785,Z660,Z660⟩,⟨Z1796,(R Z7199 u74 74),Z1796,Z1796⟩,⟨Z3018,(R Z7565 u82 82),Z3018,Z3018⟩,Z4138⟩,⟨⟨Z1105,Z6867,Z1105,Z1105⟩,⟨(R u112 (R u104 Z2064 104) 112),Z7297,(R u112 (R u104 Z2064 104) 112),(R u112 (R u104 Z2064 104) 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7653 u85 85),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩,Z4392⟩⟩,⟨⟨⟨Z158,Z4674,Z158,Z158⟩,⟨(R u32 Z1418 32),(R Z7011 u118 118),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2338,(R (R Z7406 u82 82) u118 118),Z2338,Z2338⟩,⟨Z3666,(R Z7787 u118 118),Z3666,Z3666⟩⟩,⟨⟨(R u65 Z447 65),(R Z6719 u85 85),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u32 Z1580 32),(R Z7115 u85 85),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2795,(R (R Z7505 u82 82) u85 85),Z2795,Z2795⟩,Z3884⟩,⟨⟨(R (R Z721 u80 80) u110 110),(R Z6804 u82 82),(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨(R u104 Z1857 104),(R (R Z7219 u74 74) u83 83),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u116 Z3087 116),(R (R Z7587 u83 83) u89 89),(R u116 Z3087 116),(R u116 Z3087 116)⟩,Z4202⟩,⟨⟨Z1167,(R Z6896 u118 118),Z1167,Z1167⟩,⟨Z2131,(R (R Z7315 u82 82) u118 118),Z2131,Z2131⟩,⟨Z3395,(R Z7683 u85 85),Z3395,Z3395⟩,Z4448⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4722,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u96 Z1456 96),(R Z7054 u82 82),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2363 48),(R Z7427 u85 85),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3721⟩,⟨⟨Z544,Z6740,Z544,Z544⟩,⟨(R u32 Z1630 32),Z7137,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨Z2840,(R Z7523 u82 82),Z2840,Z2840⟩,Z4026⟩,⟨⟨(R (R Z775 u80 80) u111 111),(R Z6825 u85 85),(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨Z1931,(R (R Z7238 u74 74) u89 89),Z1931,Z1931⟩,⟨Z3152,(R (R Z7607 u83 83) u118 118),Z3152,Z3152⟩,Z4262⟩,⟨⟨(R u32 Z1218 32),(R Z6932 u82 82),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R (R (R Z2188 u74 74) u108 108) u110 110),(R Z7333 u85 85),(R (R (R Z2188 u74 74) u108 108) u110 110),(R (R (R Z2188 u74 74) u108 108) u110 110)⟩,⟨Z3454,(R Z7705 u89 89),Z3454,Z3454⟩,Z4498⟩⟩,⟨⟨⟨Z298,Z5176,Z298,Z298⟩,⟨(R (R Z1513 u85 85) u89 89),Z7073,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u113 Z2516 113),(R Z7448 u118 118),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3826⟩,⟨⟨Z599,(R Z6765 u82 82),Z599,Z599⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z7166 u118 118),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u50 Z2961 50),(R Z7542 u82 82),(R u50 Z2961 50),(R u50 Z2961 50)⟩,Z4078⟩,⟨⟨Z990,Z6845,Z990,Z990⟩,⟨Z1996,(R Z7265 u74 74),Z1996,Z1996⟩,⟨(R (R (R Z3210 u110 110) u118 118) u128 128),(R (R Z7633 u85 85) u89 89),(R (R (R Z3210 u110 110) u118 118) u128 128),(R (R (R Z3210 u110 110) u118 118) u128 128)⟩,Z4330⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R Z6959 u83 83) u85 85),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2229,(R Z7351 u89 89),Z2229,Z2229⟩,⟨Z3524,(R Z7736 u118 118),Z3524,Z3524⟩,Z4554⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z89 1) 3),Z4628,(R u3 (R u1 Z89 1) 3),(R u3 (R u1 Z89 1) 3)⟩,⟨Z1375,(R Z6989 u89 89),Z1375,Z1375⟩,⟨Z2300,(R Z7391 u118 118),Z2300,Z2300⟩,⟨Z3616,Z7765,Z3616,Z3616⟩⟩,⟨⟨(R Z379 u40 40),Z6315,(R Z379 u40 40),(R Z379 u40 40)⟩,⟨(R u96 Z1558 96),(R Z7099 u83 83),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u113 Z2718 113),(R (R Z7492 u82 82) u83 83),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3872⟩,⟨⟨Z670,Z6791,Z670,Z670⟩,⟨Z1818,(R (R (R Z7204 u74 74) u82 82) u89 89),Z1818,Z1818⟩,⟨Z3032,(R (R Z7570 u83 83) u85 85),Z3032,Z3032⟩,Z4154⟩,⟨⟨(R (R (R Z1143 u82 82) u85 85) u118 118),(R Z6877 u118 118),(R (R (R Z1143 u82 82) u85 85) u118 118),(R (R (R Z1143 u82 82) u85 85) u118 118)⟩,⟨(R u112 (R u104 Z2071 104) 112),(R Z7302 u118 118),(R u112 (R u104 Z2071 104) 112),(R u112 (R u104 Z2071 104) 112)⟩,⟨Z3328,(R Z7658 u85 85),Z3328,Z3328⟩,Z4406⟩⟩,⟨⟨⟨Z178,Z4682,Z178,Z178⟩,⟨(R u32 Z1425 32),(R Z7027 u118 118),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R (R Z2343 u110 110) u111 111),(R (R Z7412 u83 83) u89 89),(R (R Z2343 u110 110) u111 111),(R (R Z2343 u110 110) u111 111)⟩,⟨Z3672,Z7799,Z3672,Z3672⟩⟩,⟨⟨Z472,Z6723,Z472,Z472⟩,⟨(R u96 Z1600 96),(R Z7119 u89 89),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R (R Z2810 u51 51) u53 53),(R (R Z7510 u82 82) u85 85),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,Z3978⟩,⟨⟨Z745,(R Z6809 u83 83),Z745,Z745⟩,⟨Z1873,(R (R Z7224 u74 74) u83 83),Z1873,Z1873⟩,⟨Z3108,(R (R Z7592 u83 83) u118 118),Z3108,Z3108⟩,Z4214⟩,⟨⟨(R (R Z1195 u83 83) u85 85),(R (R Z6903 u74 74) u82 82),(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨Z2136,(R Z7319 u82 82),Z2136,Z2136⟩,⟨Z3418,(R Z7690 u89 89),Z3418,Z3418⟩,Z4462⟩⟩,⟨⟨⟨Z262,Z4737,Z262,Z262⟩,⟨Z1471,Z7058,Z1471,Z1471⟩,⟨(R u48 Z2404 48),(R Z7433 u85 85),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3756⟩,⟨⟨(R Z559 u67 67),Z6746,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u32 Z1639 32),Z7142,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u116 (R u104 Z2872 104) 116),(R Z7528 u82 82),(R u116 (R u104 Z2872 104) 116),(R u116 (R u104 Z2872 104) 116)⟩,Z4038⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z6830 u89 89),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1943,(R (R (R Z7243 u74 74) u89 89) u118 118),Z1943,Z1943⟩,⟨Z3158,(R (R Z7613 u83 83) u118 118),Z3158,Z3158⟩,Z4278⟩,⟨⟨(R u96 Z1232 96),Z6945,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2198,(R (R Z7338 u85 85) u118 118),Z2198,Z2198⟩,⟨Z3462,(R Z7710 u89 89),Z3462,Z3462⟩,Z4514⟩⟩,⟨⟨⟨Z310,Z5583,Z310,Z310⟩,⟨Z1519,Z7080,Z1519,Z1519⟩,⟨(R u113 Z2520 113),(R Z7456 u118 118),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3830⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z6769,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R (R Z1734 u2 2) u33 33),(R (R Z7175 u74 74) u83 83),(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨Z2984,(R (R Z7547 u82 82) u118 118),Z2984,Z2984⟩,Z4090⟩,⟨⟨(R u116 Z1034 116),Z6849,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u104 Z2006 104),(R (R Z7273 u74 74) u118 118),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z3233,(R (R (R Z7638 u85 85) u89 89) u118 118),Z3233,Z3233⟩,Z4346⟩,⟨⟨Z1312,(R Z6963 u83 83),Z1312,Z1312⟩,⟨(R (R Z2236 u108 108) u111 111),(R Z7357 u118 118),(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,⟨Z3553,Z7740,Z3553,Z3553⟩,Z4566⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4586,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1317,(R (R Z6971 u85 85) u89 89),Z1317,Z1317⟩,⟨(R u48 Z2243 48),Z7367,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3561,Z7746,Z3561,Z3561⟩⟩,⟨⟨Z336,(R Z6035 u74 74),Z336,Z336⟩,⟨(R u32 Z1531 32),(R Z7085 u82 82),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u50 (R u49 Z2530 49) 50),Z7466,(R u50 (R u49 Z2530 49) 50),(R u50 (R u49 Z2530 49) 50)⟩,Z3858⟩,⟨⟨Z628,Z6775,Z628,Z628⟩,⟨(R Z1761 u114 114),(R (R Z7183 u74 74) u118 118),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R Z2994 u114 114),(R (R Z7557 u82 82) u118 118),(R Z2994 u114 114),(R Z2994 u114 114)⟩,Z4110⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z6855,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨Z2015,(R (R Z7285 u74 74) u118 118),Z2015,Z2015⟩,⟨Z3250,(R Z7644 u85 85),Z3250,Z3250⟩,Z4366⟩⟩,⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z4646,(R u3 (R u1 Z100 1) 3),(R u3 (R u1 Z100 1) 3)⟩,⟨Z1405,Z6999,Z1405,Z1405⟩,⟨Z2312,(R (R Z7398 u82 82) u83 83),Z2312,Z2312⟩,⟨Z3639,Z7774,Z3639,Z3639⟩⟩,⟨⟨(R u104 Z389 104),(R Z6433 u83 83),(R u104 Z389 104),(R u104 Z389 104)⟩,⟨Z1572,(R Z7106 u83 83),Z1572,Z1572⟩,⟨(R u50 Z2747 50),(R (R Z7498 u82 82) u83 83),(R u50 Z2747 50),(R u50 Z2747 50)⟩,Z3877⟩,⟨⟨Z692,(R Z6796 u82 82),Z692,Z692⟩,⟨(R u104 Z1845 104),(R (R (R Z7210 u74 74) u82 82) u118 118),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R Z3049 u115 115),(R (R Z7579 u83 83) u89 89),(R Z3049 u115 115),(R Z3049 u115 115)⟩,Z4174⟩,⟨⟨Z1149,Z6886,Z1149,Z1149⟩,⟨Z2083,(R (R Z7307 u82 82) u83 83),Z2083,Z2083⟩,⟨Z3372,(R Z7665 u85 85),Z3372,Z3372⟩,Z4426⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4698,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u96 Z1440 96),(R (R Z7039 u74 74) u82 82),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2350 48),(R Z7419 u83 83),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3701,Z7813,Z3701,Z3701⟩⟩,⟨⟨Z512,Z6732,Z512,Z512⟩,⟨(R u96 Z1605 96),Z7128,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2823,(R (R Z7515 u82 82) u89 89),Z2823,Z2823⟩,Z3998⟩,⟨⟨Z761,(R Z6817 u83 83),Z761,Z761⟩,⟨Z1905,(R (R Z7229 u74 74) u85 85),Z1905,Z1905⟩,⟨(R (R Z3131 u53 53) u57 57),(R Z7597 u83 83),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩,Z4234⟩,⟨⟨(R u32 Z1203 32),(R Z6908 u74 74),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2156,(R Z7325 u83 83),Z2156,Z2156⟩,⟨Z3439,(R Z7697 u89 89),Z3439,Z3439⟩,Z4482⟩⟩,⟨⟨⟨Z284,Z4971,Z284,Z284⟩,⟨Z1485,Z7064,Z1485,Z1485⟩,⟨(R u48 Z2409 48),(R (R Z7439 u89 89) u118 118),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3762⟩,⟨⟨Z565,(R Z6754 u74 74),Z565,Z565⟩,⟨(R u96 Z1648 96),Z7148,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u113 Z2927 113),(R (R Z7534 u82 82) u118 118),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z4058⟩,⟨⟨(R (R Z904 u2 2) u17 17),(R Z6836 u89 89),(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨Z1957,(R Z7253 u74 74),Z1957,Z1957⟩,⟨Z3182,(R (R Z7623 u83 83) u118 118),Z3182,Z3182⟩,Z4302⟩,⟨⟨(R u96 Z1242 96),(R Z6950 u82 82),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2206,(R Z7343 u89 89),Z2206,Z2206⟩,⟨Z3488,(R (R Z7724 u89 89) u118 118),Z3488,Z3488⟩,Z4532⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4602,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1355 u82 82) u89 89),(R Z6975 u85 85),(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨(R u48 Z2253 48),(R Z7372 u118 118),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3589,Z7751,Z3589,Z3589⟩⟩,⟨⟨(R Z349 u67 67),Z6153,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u32 Z1535 32),(R (R Z7090 u82 82) u118 118),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u116 Z2672 116),(R Z7480 u118 118),(R u116 Z2672 116),(R u116 Z2672 116)⟩,Z3862⟩,⟨⟨Z647,(R Z6781 u85 85),Z647,Z647⟩,⟨Z1770,(R (R Z7190 u74 74) u85 85),Z1770,Z1770⟩,⟨Z3005,(R Z7561 u82 82),Z3005,Z3005⟩,Z4126⟩,⟨⟨Z1100,(R Z6864 u118 118),Z1100,Z1100⟩,⟨(R Z2029 u111 111),(R Z7294 u83 83),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R (R Z3260 u111 111) u128 128),(R Z7650 u85 85),(R (R Z3260 u111 111) u128 128),(R (R Z3260 u111 111) u128 128)⟩,Z4382⟩⟩,⟨⟨⟨(R u3 (R u1 Z104 1) 3),Z4662,(R u3 (R u1 Z104 1) 3),(R u3 (R u1 Z104 1) 3)⟩,⟨(R (R Z1412 u83 83) u89 89),Z7005,(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,⟨Z2316,(R Z7402 u82 82),Z2316,Z2316⟩,⟨Z3660,Z7779,Z3660,Z3660⟩⟩,⟨⟨(R u104 Z398 104),(R Z6714 u74 74),(R u104 Z398 104),(R u104 Z398 104)⟩,⟨(R u32 Z1577 32),(R Z7110 u85 85),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u50 Z2753 50),(R (R Z7502 u82 82) u85 85),(R u50 Z2753 50),(R u50 Z2753 50)⟩,Z3881⟩,⟨⟨Z705,(R (R Z6801 u82 82) u118 118),Z705,Z705⟩,⟨(R u104 Z1851 104),(R (R (R Z7216 u74 74) u83 83) u89 89),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R Z3077 u52 52),(R (R Z7584 u83 83) u89 89),(R Z3077 u52 52),(R Z3077 u52 52)⟩,Z4190⟩,⟨⟨Z1160,(R Z6890 u89 89),Z1160,Z1160⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z7311 u82 82),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3392,(R Z7672 u85 85),Z3392,Z3392⟩,Z4442⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4710,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u96 Z1450 96),(R Z7050 u74 74),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2360 48),(R Z7424 u85 85),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3707,(R Z7847 u118 118),Z3707,Z3707⟩⟩,⟨⟨(R u3 Z529 3),(R Z6737 u89 89),(R u3 Z529 3),(R u3 Z529 3)⟩,⟨Z1624,Z7134,Z1624,Z1624⟩,⟨(R Z2835 u115 115),(R (R Z7520 u82 82) u89 89),(R Z2835 u115 115),(R Z2835 u115 115)⟩,Z4014⟩,⟨⟨(R (R Z772 u80 80) u111 111),(R Z6821 u85 85),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨Z1923,(R (R Z7235 u74 74) u85 85),Z1923,Z1923⟩,⟨Z3135,(R Z7603 u83 83),Z3135,Z3135⟩,Z4250⟩,⟨⟨(R u32 Z1212 32),(R Z6914 u74 74),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R (R (R Z2184 u74 74) u108 108) u110 110),(R Z7330 u83 83),(R (R (R Z2184 u74 74) u108 108) u110 110),(R (R (R Z2184 u74 74) u108 108) u110 110)⟩,⟨Z3449,(R Z7702 u89 89),Z3449,Z3449⟩,Z4492⟩⟩,⟨⟨⟨Z294,Z5146,Z294,Z294⟩,⟨Z1490,(R Z7069 u83 83),Z1490,Z1490⟩,⟨(R u48 Z2460 48),Z7444,(R u48 Z2460 48),(R u48 Z2460 48)⟩,Z3823⟩,⟨⟨Z588,(R Z6762 u74 74),Z588,Z588⟩,⟨(R u113 (R u65 Z1695 65) 113),Z7157,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2946,(R Z7538 u82 82),Z2946,Z2946⟩,Z4068⟩,⟨⟨(R u3 Z953 3),Z6841,(R u3 Z953 3),(R u3 Z953 3)⟩,⟨Z1989,(R (R Z7260 u74 74) u118 118),Z1989,Z1989⟩,⟨(R (R Z3206 u118 118) u128 128),(R Z7628 u83 83),(R (R Z3206 u118 118) u128 128),(R (R Z3206 u118 118) u128 128)⟩,Z4318⟩,⟨⟨Z1250,(R Z6955 u82 82),Z1250,Z1250⟩,⟨Z2211,(R (R Z7348 u89 89) u118 118),Z2211,Z2211⟩,⟨Z3519,(R Z7730 u89 89),Z3519,Z3519⟩,Z4542⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4618,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1362,(R Z6982 u89 89),Z1362,Z1362⟩,⟨(R u48 Z2260 48),Z7382,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3613,(R Z7760 u118 118),Z3613,Z3613⟩⟩,⟨⟨(R Z375 u40 40),Z6255,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R u96 Z1549 96),(R (R Z7096 u83 83) u89 89),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u116 (R (R Z2676 u114 114) u115 115) 116),(R (R (R Z7489 u82 82) u83 83) u85 85),(R u116 (R (R Z2676 u114 114) u115 115) 116),(R u116 (R (R Z2676 u114 114) u115 115) 116)⟩,Z3868⟩,⟨⟨Z665,Z6786,Z665,Z665⟩,⟨(R (R Z1814 u67 67) u115 115),(R Z7201 u74 74),(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R (R Z7567 u83 83) u85 85) u89 89),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,Z4142⟩,⟨⟨Z1114,Z6868,Z1114,Z1114⟩,⟨(R u112 (R u104 Z2065 104) 112),Z7298,(R u112 (R u104 Z2065 104) 112),(R u112 (R u104 Z2065 104) 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7655 u85 85) u118 118),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩,Z4394⟩⟩,⟨⟨⟨Z159,Z4676,Z159,Z159⟩,⟨(R u32 Z1419 32),Z7012,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2340,(R Z7408 u82 82),Z2340,Z2340⟩,⟨Z3668,(R Z7788 u118 118),Z3668,Z3668⟩⟩,⟨⟨(R u65 Z450 65),(R Z6720 u89 89),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u32 Z1581 32),(R Z7116 u85 85),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2796,(R (R (R Z7507 u82 82) u85 85) u118 118),Z2796,Z2796⟩,Z3885⟩,⟨⟨(R (R (R Z723 u74 74) u80 80) u110 110),(R Z6805 u82 82),(R (R (R Z723 u74 74) u80 80) u110 110),(R (R (R Z723 u74 74) u80 80) u110 110)⟩,⟨(R u116 Z1860 116),(R (R Z7220 u74 74) u83 83),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u116 Z3093 116),(R Z7588 u83 83),(R u116 Z3093 116),(R u116 Z3093 116)⟩,Z4206⟩,⟨⟨Z1172,Z6897,Z1172,Z1172⟩,⟨Z2133,(R Z7316 u82 82),Z2133,Z2133⟩,⟨Z3397,(R Z7684 u85 85),Z3397,Z3397⟩,Z4450⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4726,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u96 Z1457 96),(R Z7055 u83 83),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2364 48),(R (R Z7429 u85 85) u118 118),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3733⟩,⟨⟨Z545,(R Z6743 u118 118),Z545,Z545⟩,⟨(R u32 Z1632 32),Z7138,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R Z2864 u40 40),(R Z7524 u82 82),(R Z2864 u40 40),(R Z2864 u40 40)⟩,Z4028⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z6827 u85 85),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1933,(R (R Z7239 u74 74) u89 89),Z1933,Z1933⟩,⟨Z3153,(R Z7608 u83 83),Z3153,Z3153⟩,Z4266⟩,⟨⟨(R u32 Z1219 32),(R Z6934 u85 85),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2189,(R Z7334 u85 85),Z2189,Z2189⟩,⟨Z3455,(R (R Z7707 u89 89) u118 118),Z3455,Z3455⟩,Z4502⟩⟩,⟨⟨⟨Z300,Z5432,Z300,Z300⟩,⟨(R (R Z1514 u85 85) u89 89),Z7074,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u113 Z2517 113),Z7452,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3827⟩,⟨⟨(R (R Z612 u74 74) u80 80),(R Z6766 u83 83),(R (R Z612 u74 74) u80 80),(R (R Z612 u74 74) u80 80)⟩,⟨Z1712,Z7167,Z1712,Z1712⟩,⟨Z2962,(R Z7543 u82 82),Z2962,Z2962⟩,Z4080⟩,⟨⟨Z992,Z6846,Z992,Z992⟩,⟨(R Z2001 u40 40),(R (R Z7267 u74 74) u118 118),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z3211,(R (R Z7634 u85 85) u89 89),Z3211,Z3211⟩,Z4334⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R Z6960 u83 83) u89 89),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2230,Z7353,Z2230,Z2230⟩,⟨Z3525,Z7737,Z3525,Z3525⟩,Z4556⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z90 1) 3),Z4630,(R u3 (R u1 Z90 1) 3),(R u3 (R u1 Z90 1) 3)⟩,⟨Z1376,(R Z6991 u89 89),Z1376,Z1376⟩,⟨Z2302,Z7392,Z2302,Z2302⟩,⟨Z3617,Z7768,Z3617,Z3617⟩⟩,⟨⟨Z380,(R Z6365 u82 82),Z380,Z380⟩,⟨(R u96 Z1559 96),(R (R Z7102 u83 83) u118 118),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u113 Z2719 113),(R (R Z7493 u82 82) u83 83),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3873⟩,⟨⟨Z671,Z6792,Z671,Z671⟩,⟨Z1822,(R (R Z7205 u74 74) u82 82),Z1822,Z1822⟩,⟨Z3035,(R (R Z7571 u83 83) u85 85),Z3035,Z3035⟩,Z4158⟩,⟨⟨(R (R (R Z1144 u82 82) u85 85) u118 118),Z6878,(R (R (R Z1144 u82 82) u85 85) u118 118),(R (R (R Z1144 u82 82) u85 85) u118 118)⟩,⟨(R u112 (R u104 Z2073 104) 112),Z7303,(R u112 (R u104 Z2073 104) 112),(R u112 (R u104 Z2073 104) 112)⟩,⟨Z3333,(R Z7659 u85 85),Z3333,Z3333⟩,Z4410⟩⟩,⟨⟨⟨Z184,Z4686,Z184,Z184⟩,⟨(R u32 Z1426 32),(R Z7028 u118 118),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R (R Z2344 u110 110) u111 111),(R Z7413 u83 83),(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,⟨Z3680,Z7801,Z3680,Z3680⟩⟩,⟨⟨Z475,Z6724,Z475,Z475⟩,⟨(R u96 Z1601 96),(R Z7120 u89 89),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R (R Z2813 u51 51) u53 53),(R (R Z7511 u82 82) u85 85),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,Z3982⟩,⟨⟨Z746,(R Z6810 u83 83),Z746,Z746⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R Z7225 u74 74) u83 83),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨Z3109,(R Z7593 u83 83),Z3109,Z3109⟩,Z4218⟩,⟨⟨(R (R Z1196 u83 83) u85 85),(R (R Z6904 u74 74) u83 83),(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,⟨Z2140,(R (R Z7321 u83 83) u89 89),Z2140,Z2140⟩,⟨Z3432,(R (R Z7692 u89 89) u118 118),Z3432,Z3432⟩,Z4466⟩⟩,⟨⟨⟨Z263,Z4743,Z263,Z263⟩,⟨Z1473,Z7059,Z1473,Z1473⟩,⟨(R u48 Z2405 48),(R Z7434 u89 89),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3758⟩,⟨⟨(R Z560 u67 67),(R Z6749 u74 74),(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u32 Z1642 32),Z7143,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u116 Z2873 116),(R Z7529 u82 82),(R u116 Z2873 116),(R u116 Z2873 116)⟩,Z4042⟩,⟨⟨Z894,(R Z6831 u89 89),Z894,Z894⟩,⟨(R Z1946 u40 40),(R (R Z7245 u74 74) u89 89),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z3163,(R Z7614 u83 83),Z3163,Z3163⟩,Z4282⟩,⟨⟨(R u96 Z1235 96),(R (R Z6946 u82 82) u83 83),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2199,(R Z7339 u85 85),Z2199,Z2199⟩,⟨Z3463,(R Z7711 u89 89),Z3463,Z3463⟩,Z4518⟩⟩,⟨⟨⟨(R u3 Z317 3),Z5606,(R u3 Z317 3),(R u3 Z317 3)⟩,⟨(R u32 Z1520 32),Z7081,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R (R (R u113 Z2521 113) u114 114) u115 115),Z7458,(R (R (R u113 Z2521 113) u114 114) u115 115),(R (R (R u113 Z2521 113) u114 114) u115 115)⟩,Z3831⟩,⟨⟨(R (R (R Z617 u74 74) u80 80) u108 108),Z6770,(R (R (R Z617 u74 74) u80 80) u108 108),(R (R (R Z617 u74 74) u80 80) u108 108)⟩,⟨Z1749,(R (R Z7176 u74 74) u85 85),Z1749,Z1749⟩,⟨Z2985,(R Z7548 u82 82),Z2985,Z2985⟩,Z4094⟩,⟨⟨(R (R Z1036 u82 82) u83 83),(R Z6851 u118 118),(R (R Z1036 u82 82) u83 83),(R (R Z1036 u82 82) u83 83)⟩,⟨(R u104 Z2007 104),(R Z7274 u74 74),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z3234,(R (R Z7639 u85 85) u89 89),Z3234,Z3234⟩,Z4350⟩,⟨⟨Z1313,(R (R Z6966 u83 83) u118 118),Z1313,Z1313⟩,⟨(R (R Z2237 u108 108) u111 111),Z7360,(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,⟨Z3555,Z7741,Z3555,Z3555⟩,Z4570⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z4590,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1327,(R Z6972 u85 85),Z1327,Z1327⟩,⟨(R u48 Z2247 48),Z7368,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3564,Z7747,Z3564,Z3564⟩⟩,⟨⟨Z346,Z6111,Z346,Z346⟩,⟨(R u32 Z1532 32),(R Z7086 u82 82),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u50 (R u49 Z2531 49) 50),Z7467,(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩,Z3859⟩,⟨⟨Z634,Z6778,Z634,Z634⟩,⟨(R Z1762 u114 114),(R Z7184 u74 74),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R Z2996 u114 114),(R (R Z7558 u82 82) u118 118),(R Z2996 u114 114),(R Z2996 u114 114)⟩,Z4114⟩,⟨⟨Z1095,(R Z6858 u118 118),Z1095,Z1095⟩,⟨Z2016,(R (R Z7286 u74 74) u118 118),Z2016,Z2016⟩,⟨Z3252,(R Z7645 u85 85),Z3252,Z3252⟩,Z4370⟩⟩,⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z4650,(R u3 (R u1 Z101 1) 3),(R u3 (R u1 Z101 1) 3)⟩,⟨(R (R Z1407 u83 83) u89 89),Z7001,(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨Z2313,(R (R Z7399 u82 82) u85 85),Z2313,Z2313⟩,⟨Z3644,Z7775,Z3644,Z3644⟩⟩,⟨⟨Z391,(R Z6525 u89 89),Z391,Z391⟩,⟨(R u32 Z1573 32),(R (R Z7107 u85 85) u89 89),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2748,(R (R Z7499 u82 82) u83 83),Z2748,Z2748⟩,Z3878⟩,⟨⟨Z694,(R Z6797 u82 82),Z694,Z694⟩,⟨(R u116 Z1847 116),(R (R Z7211 u74 74) u82 82),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R Z3051 u115 115),(R (R Z7580 u83 83) u89 89),(R Z3051 u115 115),(R Z3051 u115 115)⟩,Z4178⟩,⟨⟨Z1151,(R Z6887 u82 82),Z1151,Z1151⟩,⟨Z2084,(R (R Z7308 u82 82) u85 85),Z2084,Z2084⟩,⟨Z3375,(R Z7666 u85 85),Z3375,Z3375⟩,Z4430⟩⟩,⟨⟨⟨(R Z190 u67 67),Z4702,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨(R u96 Z1444 96),(R (R Z7042 u74 74) u89 89),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2351 48),(R Z7421 u83 83),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3703,Z7817,Z3703,Z3703⟩⟩,⟨⟨Z518,(R Z6734 u82 82),Z518,Z518⟩,⟨(R u96 Z1606 96),Z7129,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2827,(R (R (R Z7517 u82 82) u89 89) u118 118),Z2827,Z2827⟩,Z4002⟩,⟨⟨Z762,(R (R Z6818 u85 85) u89 89),Z762,Z762⟩,⟨Z1911,(R (R Z7230 u74 74) u85 85),Z1911,Z1911⟩,⟨Z3132,(R Z7598 u83 83),Z3132,Z3132⟩,Z4238⟩,⟨⟨(R u32 Z1206 32),(R Z6909 u74 74),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2159,(R (R Z7327 u83 83) u118 118),Z2159,Z2159⟩,⟨Z3445,(R Z7698 u89 89),Z3445,Z3445⟩,Z4484⟩⟩,⟨⟨⟨Z288,Z4996,Z288,Z288⟩,⟨Z1486,Z7066,Z1486,Z1486⟩,⟨(R u48 Z2410 48),(R Z7441 u89 89),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3763⟩,⟨⟨Z567,(R Z6755 u74 74),Z567,Z567⟩,⟨(R u96 Z1649 96),Z7151,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u113 Z2930 113),(R Z7535 u82 82),(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z4062⟩,⟨⟨Z941,(R Z6838 u89 89),Z941,Z941⟩,⟨(R u104 Z1963 104),(R Z7256 u74 74),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z3184,(R (R Z7624 u83 83) u118 118),Z3184,Z3184⟩,Z4306⟩,⟨⟨(R u96 Z1244 96),(R Z6951 u82 82),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2207,(R Z7344 u89 89),Z2207,Z2207⟩,⟨Z3500,(R (R Z7726 u89 89) u118 118),Z3500,Z3500⟩,Z4534⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4606,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R (R Z1357 u74 74) u82 82) u89 89),(R (R Z6977 u85 85) u118 118),(R (R (R Z1357 u74 74) u82 82) u89 89),(R (R (R Z1357 u74 74) u82 82) u89 89)⟩,⟨(R u48 Z2254 48),Z7376,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3591,Z7752,Z3591,Z3591⟩⟩,⟨⟨(R Z352 u67 67),Z6155,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u96 Z1546 96),(R Z7091 u82 82),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u116 Z2673 116),(R Z7482 u118 118),(R u116 Z2673 116),(R u116 Z2673 116)⟩,Z3863⟩,⟨⟨Z648,(R Z6782 u89 89),Z648,Z648⟩,⟨(R u3 Z1783 3),(R (R Z7191 u74 74) u89 89),(R u3 Z1783 3),(R u3 Z1783 3)⟩,⟨Z3006,(R Z7562 u82 82),Z3006,Z3006⟩,Z4130⟩,⟨⟨Z1101,Z6865,Z1101,Z1101⟩,⟨(R u112 (R u104 Z2058 104) 112),(R Z7295 u85 85),(R u112 (R u104 Z2058 104) 112),(R u112 (R u104 Z2058 104) 112)⟩,⟨(R (R Z3261 u111 111) u128 128),(R Z7651 u85 85),(R (R Z3261 u111 111) u128 128),(R (R Z3261 u111 111) u128 128)⟩,Z4386⟩⟩,⟨⟨⟨Z141,Z4666,Z141,Z141⟩,⟨Z1413,Z7006,Z1413,Z1413⟩,⟨Z2318,(R Z7403 u82 82),Z2318,Z2318⟩,⟨Z3661,Z7780,Z3661,Z3661⟩⟩,⟨⟨(R Z400 u80 80),(R Z6717 u82 82),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u32 Z1578 32),(R (R Z7113 u85 85) u118 118),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2754,(R (R Z7503 u82 82) u85 85),Z2754,Z2754⟩,Z3882⟩,⟨⟨(R (R (R Z719 u74 74) u80 80) u110 110),(R Z6802 u82 82),(R (R (R Z719 u74 74) u80 80) u110 110),(R (R (R Z719 u74 74) u80 80) u110 110)⟩,⟨(R u116 Z1854 116),(R (R Z7217 u74 74) u83 83),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R Z3078 u52 52),(R (R Z7585 u83 83) u89 89),(R Z3078 u52 52),(R Z3078 u52 52)⟩,Z4194⟩,⟨⟨Z1161,Z6891,Z1161,Z1161⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z7312 u82 82),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3393,(R (R Z7678 u85 85) u118 118),Z3393,Z3393⟩,Z4444⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4714,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u96 Z1451 96),(R Z7052 u74 74),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2361 48),(R Z7425 u85 85),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3716,Z7849,Z3716,Z3716⟩⟩,⟨⟨(R u3 Z530 3),Z6738,(R u3 Z530 3),(R u3 Z530 3)⟩,⟨(R u32 Z1627 32),Z7135,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R Z2836 u115 115),(R (R Z7521 u82 82) u89 89),(R Z2836 u115 115),(R Z2836 u115 115)⟩,Z4018⟩,⟨⟨(R (R Z773 u80 80) u111 111),(R Z6822 u85 85),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨Z1924,(R (R Z7236 u74 74) u85 85),Z1924,Z1924⟩,⟨Z3141,(R Z7604 u83 83),Z3141,Z3141⟩,Z4254⟩,⟨⟨(R u32 Z1215 32),Z6923,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R (R (R Z2185 u74 74) u108 108) u110 110),(R Z7331 u83 83),(R (R (R Z2185 u74 74) u108 108) u110 110),(R (R (R Z2185 u74 74) u108 108) u110 110)⟩,⟨Z3451,(R Z7703 u89 89),Z3451,Z3451⟩,Z4494⟩⟩,⟨⟨⟨Z295,Z5158,Z295,Z295⟩,⟨Z1502,(R Z7070 u85 85),Z1502,Z1502⟩,⟨(R u48 (R Z2471 u40 40) 48),Z7445,(R u48 (R Z2471 u40 40) 48),(R u48 (R Z2471 u40 40) 48)⟩,Z3824⟩,⟨⟨Z590,(R Z6763 u74 74),Z590,Z590⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z7163 u118 118),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2958,(R Z7539 u82 82),Z2958,Z2958⟩,Z4070⟩,⟨⟨(R (R Z958 u17 17) u51 51),(R Z6843 u118 118),(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1990,(R Z7262 u74 74),Z1990,Z1990⟩,⟨(R (R Z3207 u110 110) u128 128),(R Z7629 u83 83),(R (R Z3207 u110 110) u128 128),(R (R Z3207 u110 110) u128 128)⟩,Z4322⟩,⟨⟨Z1255,(R Z6956 u82 82),Z1255,Z1255⟩,⟨Z2212,(R Z7349 u89 89),Z2212,Z2212⟩,⟨Z3521,Z7733,Z3521,Z3521⟩,Z4546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4622,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1371,(R Z6983 u89 89),Z1371,Z1371⟩,⟨(R u48 Z2261 48),(R Z7389 u118 118),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3614,Z7763,Z3614,Z3614⟩⟩,⟨⟨(R Z377 u40 40),Z6285,(R Z377 u40 40),(R Z377 u40 40)⟩,⟨(R u96 Z1556 96),(R Z7097 u83 83),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u116 (R (R Z2677 u114 114) u115 115) 116),(R (R (R Z7490 u82 82) u83 83) u89 89),(R u116 (R (R Z2677 u114 114) u115 115) 116),(R u116 (R (R Z2677 u114 114) u115 115) 116)⟩,Z3869⟩,⟨⟨Z666,(R Z6788 u118 118),Z666,Z666⟩,⟨(R (R Z1815 u67 67) u115 115),(R (R (R Z7202 u74 74) u82 82) u83 83),(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R Z7568 u83 83) u85 85),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,Z4146⟩,⟨⟨Z1121,(R Z6875 u118 118),Z1121,Z1121⟩,⟨(R u112 (R u104 Z2067 104) 112),Z7299,(R u112 (R u104 Z2067 104) 112),(R u112 (R u104 Z2067 104) 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7656 u85 85),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩,Z4398⟩⟩,⟨⟨⟨Z160,Z4678,Z160,Z160⟩,⟨(R u32 Z1420 32),(R Z7017 u118 118),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2341,(R Z7409 u82 82),Z2341,Z2341⟩,⟨Z3670,(R Z7790 u118 118),Z3670,Z3670⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z6721,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R u32 Z1582 32),(R Z7117 u85 85),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2797,(R (R Z7508 u82 82) u85 85),Z2797,Z2797⟩,Z3886⟩,⟨⟨Z724,(R (R Z6807 u83 83) u89 89),Z724,Z724⟩,⟨(R u116 (R u104 Z1863 104) 116),(R (R (R Z7222 u74 74) u83 83) u118 118),(R u116 (R u104 Z1863 104) 116),(R u116 (R u104 Z1863 104) 116)⟩,⟨(R (R Z3101 u108 108) u128 128),(R Z7589 u83 83),(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩,Z4210⟩,⟨⟨Z1184,Z6898,Z1184,Z1184⟩,⟨Z2134,(R Z7317 u82 82),Z2134,Z2134⟩,⟨Z3399,(R Z7688 u89 89),Z3399,Z3399⟩,Z4454⟩⟩,⟨⟨⟨Z247,Z4730,Z247,Z247⟩,⟨(R u96 Z1458 96),(R Z7056 u85 85),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2402 48),(R Z7430 u85 85),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3735⟩,⟨⟨Z548,Z6744,Z548,Z548⟩,⟨(R u32 Z1633 32),(R Z7140 u118 118),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R (R Z2865 u40 40) u52 52),(R (R Z7526 u82 82) u118 118),(R (R Z2865 u40 40) u52 52),(R (R Z2865 u40 40) u52 52)⟩,Z4030⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z6828 u85 85),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1934,(R (R Z7240 u74 74) u89 89),Z1934,Z1934⟩,⟨Z3156,(R Z7609 u83 83),Z3156,Z3156⟩,Z4270⟩,⟨⟨(R u32 Z1221 32),(R Z6935 u89 89),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2191,(R Z7335 u85 85),Z2191,Z2191⟩,⟨Z3456,(R Z7708 u89 89),Z3456,Z3456⟩,Z4506⟩⟩,⟨⟨⟨Z308,Z5441,Z308,Z308⟩,⟨(R (R Z1517 u85 85) u89 89),(R Z7077 u118 118),(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u113 Z2518 113),Z7453,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3828⟩,⟨⟨(R (R (R Z613 u74 74) u80 80) u108 108),(R Z6767 u85 85),(R (R (R Z613 u74 74) u80 80) u108 108),(R (R (R Z613 u74 74) u80 80) u108 108)⟩,⟨Z1723,Z7168,Z1723,Z1723⟩,⟨(R u50 Z2964 50),(R Z7544 u82 82),(R u50 Z2964 50),(R u50 Z2964 50)⟩,Z4082⟩,⟨⟨(R Z1011 u52 52),Z6847,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R Z2002 u40 40),(R Z7268 u74 74),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z3222,(R (R Z7635 u85 85) u89 89),Z3222,Z3222⟩,Z4338⟩,⟨⟨Z1307,(R Z6961 u83 83),Z1307,Z1307⟩,⟨Z2231,Z7354,Z2231,Z2231⟩,⟨Z3531,Z7738,Z3531,Z3531⟩,Z4558⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z91 1) 3),Z4634,(R u3 (R u1 Z91 1) 3),(R u3 (R u1 Z91 1) 3)⟩,⟨Z1380,Z6992,Z1380,Z1380⟩,⟨Z2303,Z7393,Z2303,Z2303⟩,⟨Z3618,Z7769,Z3618,Z3618⟩⟩,⟨⟨Z382,(R Z6367 u82 82),Z382,Z382⟩,⟨(R u96 Z1560 96),(R Z7103 u83 83),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u113 Z2724 113),(R (R Z7494 u82 82) u83 83),(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3874⟩,⟨⟨Z676,(R (R Z6793 u82 82) u83 83),Z676,Z676⟩,⟨Z1827,(R (R Z7206 u74 74) u82 82),Z1827,Z1827⟩,⟨Z3044,(R (R (R Z7573 u83 83) u85 85) u118 118),Z3044,Z3044⟩,Z4162⟩,⟨⟨(R (R Z1145 u85 85) u118 118),Z6879,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨(R u112 (R u104 Z2074 104) 112),Z7304,(R u112 (R u104 Z2074 104) 112),(R u112 (R u104 Z2074 104) 112)⟩,⟨Z3335,(R Z7660 u85 85),Z3335,Z3335⟩,Z4414⟩⟩,⟨⟨⟨Z185,Z4690,Z185,Z185⟩,⟨(R u32 Z1430 32),(R Z7029 u118 118),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R (R Z2345 u110 110) u111 111),(R Z7415 u83 83),(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,⟨Z3683,(R Z7808 u118 118),Z3683,Z3683⟩⟩,⟨⟨Z478,(R Z6726 u118 118),Z478,Z478⟩,⟨(R u96 Z1602 96),(R (R Z7123 u89 89) u118 118),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2815,(R (R Z7512 u82 82) u89 89),Z2815,Z2815⟩,Z3986⟩,⟨⟨Z747,(R Z6811 u83 83),Z747,Z747⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R Z7226 u74 74) u83 83),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨Z3115,(R Z7594 u83 83),Z3115,Z3115⟩,Z4222⟩,⟨⟨(R (R Z1197 u83 83) u85 85),(R (R Z6905 u74 74) u85 85),(R (R Z1197 u83 83) u85 85),(R (R Z1197 u83 83) u85 85)⟩,⟨Z2144,(R Z7322 u83 83),Z2144,Z2144⟩,⟨Z3433,(R Z7693 u89 89),Z3433,Z3433⟩,Z4470⟩⟩,⟨⟨⟨Z267,Z4761,Z267,Z267⟩,⟨Z1477,Z7060,Z1477,Z1477⟩,⟨(R u48 Z2406 48),(R Z7435 u89 89),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3759⟩,⟨⟨(R Z562 u67 67),(R (R Z6750 u74 74) u82 82),(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u96 Z1643 96),Z7144,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u116 (R u104 Z2885 104) 116),(R Z7530 u82 82),(R u116 (R u104 Z2885 104) 116),(R u116 (R u104 Z2885 104) 116)⟩,Z4046⟩,⟨⟨(R u50 Z896 50),(R Z6832 u89 89),(R u50 Z896 50),(R u50 Z896 50)⟩,⟨(R Z1950 u40 40),(R Z7248 u74 74),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z3179,(R Z7615 u83 83),Z3179,Z3179⟩,Z4290⟩,⟨⟨(R u96 Z1236 96),(R (R Z6947 u82 82) u85 85),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2203,(R Z7340 u85 85),Z2203,Z2203⟩,⟨Z3464,(R (R Z7713 u89 89) u118 118),Z3464,Z3464⟩,Z4522⟩⟩,⟨⟨⟨Z320,Z5733,Z320,Z320⟩,⟨(R u32 Z1521 32),(R (R Z7082 u82 82) u83 83),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u50 (R u49 Z2527 49) 50),Z7459,(R u50 (R u49 Z2527 49) 50),(R u50 (R u49 Z2527 49) 50)⟩,Z3832⟩,⟨⟨Z618,Z6771,Z618,Z618⟩,⟨Z1756,(R Z7178 u74 74),Z1756,Z1756⟩,⟨Z2988,(R Z7549 u82 82),Z2988,Z2988⟩,Z4098⟩,⟨⟨Z1044,Z6852,Z1044,Z1044⟩,⟨(R u104 Z2009 104),(R Z7275 u74 74),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z3235,(R (R Z7640 u85 85) u89 89),Z3235,Z3235⟩,Z4354⟩,⟨⟨Z1314,(R Z6967 u83 83),Z1314,Z1314⟩,⟨(R (R Z2238 u108 108) u111 111),Z7361,(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,⟨Z3557,(R Z7743 u118 118),Z3557,Z3557⟩,Z4574⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31429 ok31429)
