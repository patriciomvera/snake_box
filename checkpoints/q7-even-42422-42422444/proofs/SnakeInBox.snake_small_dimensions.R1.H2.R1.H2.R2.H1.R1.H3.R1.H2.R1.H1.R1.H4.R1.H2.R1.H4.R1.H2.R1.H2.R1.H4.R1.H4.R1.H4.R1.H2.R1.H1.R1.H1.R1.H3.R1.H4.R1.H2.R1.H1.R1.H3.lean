import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1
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
private def s22647 : Store4 := (node (node (node (node (node (node (lf 319503) (lf 9150503904843137646664) (lf 319503) (lf 319503)) (node (lf 1056831) (lf 9224470993237368012814) (lf 1056831) (lf 1056831)) (lf 1621357445551554600) (lf 3260747)) (node (node (lf 14429905055) (lf 127554154201108) (lf 14429905055) (lf 14429905055)) (node (lf 119860593524939) (lf 91262820859930) (lf 119860593524939) (lf 119860593524939)) (lf 9445818464106941382832) (lf 3441023)) (node (node (lf 57728185999397) (lf 1098987171535028294) (lf 57728185999397) (lf 57728185999397)) (node (lf 1098999269854716100) (lf 7305793448880598712356) (lf 1098999269854716100) (lf 1098999269854716100)) (lf 67627146502203) (lf 7822257242551085383708)) (node (node (lf 1499191) (lf 9529671694) (lf 1499191) (lf 1499191)) (node (lf 14832853149) (lf 16509747282) (lf 14832853149) (lf 14832853149)) (lf 3490065) (lf 7822230229749414133804))) (node (node (node (lf 1207006483456327693) (lf 9372026966613175435342) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 9445588753034933305504) (lf 909817289648668692) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 876619) (lf 3408225)) (node (node (lf 51129237069845) (lf 137449758998554) (lf 51129237069845) (lf 51129237069845)) (node (lf 990906280989769868) (lf 5503336474) (lf 990906280989769868) (lf 990906280989769868)) (lf 139104933028069) (lf 9372080975723843518480)) (node (node (lf 846773498580074636) (lf 1157562558757945448) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14967038151) (lf 108862791794726) (lf 14967038151) (lf 14967038151)) (lf 8389615709) (lf 9298140883638609985564)) (node (node (lf 16711622839) (lf 9002749776382260445198) (lf 16711622839) (lf 16711622839)) (node (lf 17114587355) (lf 1098986069003108402) (lf 17114587355) (lf 17114587355)) (lf 3391773) (lf 8043618181331607306286))) (node (node (node (lf 113811198828687) (lf 9372081032898448162936) (lf 113811198828687) (lf 113811198828687)) (node (lf 5839069255) (lf 107756703334420) (lf 5839069255) (lf 5839069255)) (lf 7583932461) (lf 3211631)) (node (node (lf 10551960982613844549646) (lf 1318962) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 131405532717199) (lf 111056177938458) (lf 131405532717199) (lf 131405532717199)) (lf 136905775538391) (lf 6420178592157042720796)) (node (node (lf 8781505959783715618958) (lf 9395453964) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16711885013) (lf 13288128562) (lf 16711885013) (lf 16711885013)) (lf 115457138711701987074490430) (lf 9371765731446508404766)) (node (node (lf 16778772667) (lf 134149948997646) (lf 16778772667) (lf 16778772667)) (node (lf 1827033) (lf 909834882371895364) (lf 1827033) (lf 1827033)) (lf 3227955) (lf 9150539922645040398388))) (node (node (node (lf 46731190542357) (lf 1157552657113350158) (lf 46731190542357) (lf 46731190542357)) (node (lf 128107132035271) (lf 1099005860212703252) (lf 128107132035271) (lf 128107132035271)) (lf 140203907735727) (lf 3473785)) (node (node (lf 160532187676709) (lf 16778535034) (lf 160532187676709) (lf 160532187676709)) (node (lf 14027432137) (lf 11006263332) (lf 14027432137) (lf 14027432137)) (lf 66528306077753) (lf 6641602571436743295004)) (node (node (lf 168229171789875) (lf 8781695091172493295628) (lf 168229171789875) (lf 168229171789875)) (node (lf 122060556427466) (lf 111063962566726) (lf 122060556427466) (lf 122060556427466)) (lf 3252619) (lf 8855419026968287068190)) (node (node (lf 4228341815) (lf 891790797048430606) (lf 4228341815) (lf 4228341815)) (node (lf 1990891) (lf 9224471024023693590598) (lf 1990891) (lf 1990891)) (lf 3547567) (lf 9298086856935755857978)))) (node (node (node (node (lf 13490135185) (lf 8855392028460266979400) (lf 13490135185) (lf 13490135185)) (node (lf 1564833) (lf 3355656212) (lf 1564833) (lf 1564833)) (lf 136905372803273) (lf 3539279)) (node (node (lf 1261056277933719577) (lf 141303619682324) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 1679437) (lf 409626) (lf 1679437) (lf 1679437)) (lf 16846348531) (lf 5829873768000938803216)) (node (node (lf 11342766245) (lf 1044946175029739594) (lf 11342766245) (lf 11342766245)) (node (lf 134155184283844) (lf 7453376408669798318116) (lf 134155184283844) (lf 134155184283844)) (lf 140204713140443) (lf 9150422815860589019164)) (node (node (lf 12416639143) (lf 78070828711950) (lf 12416639143) (lf 12416639143)) (node (lf 14832738461) (lf 135255500439656) (lf 14832738461) (lf 14832738461)) (lf 3293461) (lf 9371783753541599313964))) (node (node (node (lf 112711552868493) (lf 9372026969911710318676) (lf 112711552868493) (lf 112711552868493)) (node (lf 178125984563269) (lf 1071947978161569812) (lf 178125984563269) (lf 178125984563269)) (lf 16846282987) (lf 3514795)) (node (node (lf 85837127663781805736230924) (lf 90170758414372) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 43435743043599) (lf 135247849472026) (lf 43435743043599) (lf 43435743043599)) (lf 139104664461525) (lf 6862900447727854010392)) (node (node (lf 103365704188044) (lf 1108019659557224564) (lf 103365704188044) (lf 103365704188044)) (node (lf 5973401685) (lf 130853024677926) (lf 5973401685) (lf 5973401685)) (lf 139105067245789) (lf 6862945487022662680606)) (node (node (lf 1531963) (lf 7453232281387094294542) (lf 1531963) (lf 1531963)) (node (lf 17114587343) (lf 111056177938482) (lf 17114587343) (lf 17114587343)) (lf 3178789) (lf 9298239972726016966702))) (node (node (node (lf 113261375897743) (lf 141302814277665) (lf 113261375897743) (lf 113261375897743)) (node (lf 117661570236615) (lf 134148203626516) (lf 117661570236615) (lf 117661570236615)) (lf 1639371844128178220) (lf 3482023)) (node (node (lf 270365) (lf 17248600134) (lf 270365) (lf 270365)) (node (lf 8781650092566125265038) (lf 1107996566926999578) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 140204310421719) (lf 7379409283991684235292)) (node (node (lf 3288702993) (lf 91268860657676) (lf 3288702993) (lf 3288702993)) (node (lf 67626206978075) (lf 15972810802) (lf 67626206978075) (lf 67626206978075)) (lf 9445881521099197104318) (lf 7822257243650597011486)) (node (node (lf 8389107771) (lf 891790796242960398) (lf 8389107771) (lf 8389107771)) (node (lf 1810641) (lf 1126007667170099268) (lf 1810641) (lf 1810641)) (lf 3391797) (lf 9297996782744185028662))) (node (node (node (lf 1243039680132481045) (lf 1125988427059118094) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 128107132035269) (lf 1126034055449444372) (lf 128107132035269) (lf 128107132035269)) (lf 131407411798191) (lf 3219847)) (node (node (lf 98967590600869) (lf 141302814277682) (lf 98967590600869) (lf 98967590600869)) (node (lf 185823505580115) (lf 11006525476) (lf 185823505580115) (lf 185823505580115)) (lf 113643749955258445145505848) (lf 6715398554930970476572)) (node (node (lf 64324987412517) (lf 747675606019375118) (lf 64324987412517) (lf 64324987412517)) (node (lf 137453853434058) (lf 134153707094086) (lf 137453853434058) (lf 137453853434058)) (lf 3416479) (lf 9372026940224896368670)) (node (node (lf 4228309023) (lf 909805195557945358) (lf 4228309023) (lf 4228309023)) (node (lf 15638241445) (lf 1071984262045827154) (lf 15638241445) (lf 15638241445)) (lf 3260741) (lf 9298122885732774887482)))) (node (node (node (node (lf 13423018128) (lf 8855365009061525962828) (lf 13423018128) (lf 13423018128)) (node (lf 1548449) (lf 127550328356884) (lf 1548449) (lf 1548449)) (lf 1117024664621449416) (lf 3277139)) (node (node (lf 50029859676187) (lf 2105370) (lf 50029859676187) (lf 50029859676187)) (node (lf 6241755211) (lf 671770) (lf 6241755211) (lf 6241755211)) (lf 66528305913909) (lf 6862900443329807499280)) (node (node (lf 11879653541) (lf 127554154201170) (lf 11879653541) (lf 11879653541)) (node (lf 52232641470535) (lf 9224263839749136498724) (lf 52232641470535) (lf 52232641470535)) (lf 9372081034555501134010) (lf 8043681221830785957916)) (node (node (lf 3825655833) (lf 90169483231246) (lf 3825655833) (lf 3825655833)) (node (lf 6376087583) (lf 137454926381166) (lf 6376087583) (lf 6376087583)) (lf 3424537) (lf 9371864818334892130348))) (node (node (node (lf 112161729937549) (lf 9372026971011221946454) (lf 112161729937549) (lf 112161729937549)) (node (lf 125907840344261) (lf 13288128532) (lf 125907840344261) (lf 125907840344261)) (lf 8389533803) (lf 3228003)) (node (node (lf 990895282853224588) (lf 1098968479837356068) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 100949364644900102929432590) (lf 107757643005978) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 9298276040563618513076) (lf 9371765728147973521432)) (node (node (lf 11142328850567662002190) (lf 6051171644292049518604) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 5973385241) (lf 909818389160411174) (lf 5973385241) (lf 5973385241)) (lf 2089087) (lf 9371720695450234617886)) (node (node (lf 67624193450011) (lf 9076545759876487626766) (lf 67624193450011) (lf 67624193450011)) (node (lf 778321) (lf 1126010965704917042) (lf 778321) (lf 778321)) (lf 3326245) (lf 8043618184630142189620))) (node (node (node (lf 82209907429036952849072140) (lf 1157552656979132428) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1646665) (lf 108857154650132) (lf 1646665) (lf 1646665)) (lf 69826572574767) (lf 3277173)) (node (node (lf 1319069) (lf 1056850) (lf 1319069) (lf 1319069)) (node (lf 7583965261) (lf 1071984262045827098) (lf 7583965261) (lf 7583965261)) (lf 1117028513516011702) (lf 7895918118056491204636)) (node (node (lf 11879702701) (lf 9395912716) (lf 11879702701) (lf 11879702701)) (node (lf 67626072694859) (lf 108864805060676) (lf 67626072694859) (lf 67626072694859)) (lf 1056893) (lf 9150422816960100646942)) (node (node (lf 8389107757) (lf 1071934784022134798) (lf 8389107757) (lf 8389107757)) (node (lf 2105561) (lf 8781560015069509140550) (lf 2105561) (lf 2105561)) (lf 3359035) (lf 9371927874227233570870))) (node (node (node (lf 1499289) (lf 10804936724) (lf 1499289) (lf 1499289)) (node (lf 1663051) (lf 891802890870751258) (lf 1663051) (lf 1663051)) (lf 1080995317913600174) (lf 3391869)) (node (node (lf 1368103) (lf 1157536168062566468) (lf 1368103) (lf 1368103)) (node (lf 46734814781461) (lf 135250937036836) (lf 46734814781461) (lf 46734814781461)) (lf 9445854497302812229816) (lf 7822230220953321111580)) (node (node (lf 134702591025317) (lf 891790796242714638) (lf 134702591025317) (lf 134702591025317)) (node (lf 8389369947) (lf 127556905664586) (lf 8389369947) (lf 8389369947)) (lf 3547567) (lf 7527172394363048755240)) (node (node (lf 8523341855) (lf 1071934784022396942) (lf 8523341855) (lf 8523341855)) (node (lf 1099005867796758692) (lf 9003083092232709718120) (lf 1099005867796758692) (lf 1099005867796758692)) (lf 3293511) (lf 9298140900131284402234)))) (node (node (node (node (lf 1155085) (lf 9372081008709192351820) (lf 1155085) (lf 1155085)) (node (lf 2105529) (lf 11006148628) (lf 2105529) (lf 2105529)) (lf 1117024664621220008) (lf 3359067)) (node (node (lf 1270064576834289691) (lf 17247649818) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 121509793849541) (lf 16509747226) (lf 121509793849541) (lf 121509793849541)) (lf 1675407238955171892) (lf 8043618164838932889616)) (node (node (lf 1417261) (lf 141304022384722) (lf 1417261) (lf 1417261)) (node (lf 135804250415303) (lf 9076870031144286797860) (lf 135804250415303) (lf 135804250415303)) (lf 9372076526007534436538) (lf 8043735265026314502172)) (node (node (lf 3825541145) (lf 7453223274187839537166) (lf 3825541145) (lf 3825541145)) (node (lf 6375989279) (lf 909834881834975282) (lf 6375989279) (lf 6375989279)) (lf 3244315) (lf 9298140892434703007788))) (node (node (node (lf 25840603766799) (lf 9298276025712291807322) (lf 25840603766799) (lf 25840603766799)) (node (lf 125358017413317) (lf 15972810772) (lf 125358017413317) (lf 125358017413317)) (lf 8389484589) (lf 3178857)) (node (node (lf 52231030431771) (lf 91270270304294) (lf 52231030431771) (lf 52231030431771)) (node (lf 122609439695047) (lf 108857154650138) (lf 122609439695047) (lf 122609439695047)) (lf 9298276040562678857908) (lf 9372026936926361485336)) (node (node (lf 131403384938639) (lf 738667307118788620) (lf 131403384938639) (lf 131403384938639)) (node (lf 14564384981) (lf 8781559997477323096102) (lf 14564384981) (lf 14564384981)) (lf 69826975227999) (lf 7822230222052832739358)) (node (node (lf 137451705696443) (lf 111060204470286) (lf 137451705696443) (lf 137451705696443)) (node (lf 1056857) (lf 1099009158747635762) (lf 1056857) (lf 1056857)) (lf 3522857) (lf 9371864822732938641460))) (node (node (node (lf 11879456909) (lf 738678859104550926) (lf 11879456909) (lf 11879456909)) (node (lf 12101532535098593321028) (lf 1098989367538040852) (lf 12101532535098593321028) (lf 12101532535098593321028)) (lf 13503521126143666798638) (lf 3375481)) (node (node (lf 29140078370853) (lf 15973228654) (lf 29140078370853) (lf 29140078370853)) (node (lf 14027448525) (lf 91270471270436) (lf 14027448525) (lf 14027448525)) (lf 66528440393833) (lf 9297870667660967264284)) (node (node (lf 16174686381) (lf 135249326424076) (lf 16174686381) (lf 16174686381)) (node (lf 104576584825608357357895706) (lf 130855037943876) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 2105597) (lf 8043699237328807100446)) (node (node (lf 12685058205) (lf 7305793436785970806798) (lf 12685058205) (lf 12685058205)) (node (lf 9445732885817342951584) (lf 1098987168514850886) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3440961) (lf 9372080996614564446262))) (node (node (node (lf 14429905049) (lf 108862456250388) (lf 14429905049) (lf 14429905049)) (node (lf 1486246157188972619) (lf 1098968476816801818) (lf 1486246157188972619) (lf 1486246157188972619)) (lf 7584211049) (lf 3539325)) (node (node (lf 12215238823) (lf 1157559257807093828) (lf 12215238823) (lf 12215238823)) (node (lf 64327135043605) (lf 909817289648783396) (lf 64327135043605) (lf 64327135043605)) (lf 69827377979483) (lf 8043600157037493141532)) (node (node (lf 134153036562613) (lf 1098956382188765198) (lf 134153036562613) (lf 134153036562613)) (node (lf 8389369885) (lf 137452510462026) (lf 8389369885) (lf 8389369885)) (lf 3293453) (lf 9298086847040151207976)) (node (node (lf 17114325167) (lf 9003056021156922195982) (lf 17114325167) (lf 17114325167)) (lf 62129453998121) (lf 3490121) (lf 9298276008120105762874))))) (node (node (node (node (node (lf 581647) (lf 9298077857433082495048) (lf 581647) (lf 581647)) (node (lf 466993) (lf 90162369609748) (lf 466993) (lf 466993)) (lf 136904835899593) (lf 3293515)) (node (node (lf 117659959279768) (lf 141302814277652) (lf 117659959279768) (lf 117659959279768)) (node (lf 128656686547147) (lf 909818389160312858) (lf 128656686547147) (lf 128656686547147)) (lf 1153054011328954544) (lf 3473791)) (node (node (lf 10920724719606218145828) (lf 1126008769299300422) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 120960776315076) (lf 882795692421578788) (lf 120960776315076) (lf 120960776315076)) (lf 13946297033705294348346) (lf 7896044218846057807900)) (node (node (lf 65424633258023) (lf 78068681228302) (lf 65424633258023) (lf 65424633258023)) (node (lf 14832804045) (lf 16778215506) (lf 14832804045) (lf 14832804045)) (lf 3522833) (lf 9297969755648862617644))) (node (node (node (lf 1207006484530167821) (lf 9298276019115222040654) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 1613893) (lf 1071946878649925652) (lf 1613893) (lf 1613893)) (lf 8255299691) (lf 3440993)) (node (node (lf 33537051025421) (lf 141304022384666) (lf 33537051025421) (lf 33537051025421)) (node (lf 990906280989720716) (lf 127550328553498) (lf 990906280989720716) (lf 990906280989720716)) (lf 139104933028053) (lf 5829873772398985314328)) (node (node (lf 103365905588388) (lf 1157560360137310318) (lf 103365905588388) (lf 103365905588388)) (node (lf 16577716439) (lf 111061815083046) (lf 16577716439) (lf 16577716439)) (lf 8389566557) (lf 9371927859933582409756)) (node (node (lf 12416622761) (lf 9076536752677232869390) (lf 12416622761) (lf 12416622761)) (node (lf 14967070879) (lf 1126007667169984562) (lf 14967070879) (lf 14967070879)) (lf 3359007) (lf 9297996778346138517550))) (node (node (node (lf 113260302041231) (lf 88520216551438) (lf 113260302041231) (lf 113260302041231)) (node (lf 5839118407) (lf 108856349179924) (lf 5839118407) (lf 5839118407)) (lf 8389238829) (lf 3244399)) (node (node (lf 999903581619609742) (lf 2105394) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 131405532684431) (lf 1044946171204288538) (lf 131405532684431) (lf 131405532684431)) (lf 140204444672215) (lf 6641539521041959993372)) (node (node (lf 3288719401) (lf 90169349013516) (lf 3288719401) (lf 3288719401)) (node (lf 14564368537) (lf 13556596786) (lf 14564368537) (lf 14564368537)) (lf 140204578889967) (lf 7379535385880762466334)) (node (node (lf 4094124085) (lf 135249460641806) (lf 4094124085) (lf 4094124085)) (node (lf 2105567) (lf 8781560013969997512772) (lf 2105567) (lf 2105567)) (lf 3277107) (lf 9372026952319524274228))) (node (node (node (lf 46732801155093) (lf 1157555955648282638) (lf 46732801155093) (lf 46732801155093)) (node (lf 128107668906183) (lf 1099009158747635732) (lf 128107668906183) (lf 128107668906183)) (lf 132507191861423) (lf 3506553)) (node (node (lf 99517413531813) (lf 16778272890) (lf 99517413531813) (lf 99517413531813)) (node (lf 16174948553) (lf 107763145932836) (lf 16174948553) (lf 16174948553)) (lf 113643749955258445950943320) (lf 6862963500321660567580)) (node (node (lf 168229171806259) (lf 9003056020057410568204) (lf 168229171806259) (lf 168229171806259)) (node (lf 137453853442267) (lf 13288226886) (lf 137453853442267) (lf 137453853442267)) (lf 3285391) (lf 9150566932148176764958)) (node (node (lf 4228341807) (lf 8781541969884674048014) (lf 4228341807) (lf 4228341807)) (node (lf 16242262244) (lf 1071967769371230282) (lf 16242262244) (lf 16242262244)) (lf 3178821) (lf 9371873833230728282170)))) (node (node (node (node (lf 13490266257) (lf 9298113886230101524552) (lf 13490266257) (lf 13490266257)) (node (lf 2105535) (lf 107756703137812) (lf 2105535) (lf 2105535)) (lf 136905372803241) (lf 3162451)) (node (node (lf 10330573028833030774804) (lf 135250735710228) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 5436448843) (lf 13153894426) (lf 5436448843) (lf 5436448843)) (lf 2007157) (lf 6862891436130552741904)) (node (node (lf 128104447402149) (lf 1157552661139882058) (lf 128104447402149) (lf 128104447402149)) (node (lf 1098999269854716100) (lf 891802891676336164) (lf 1098999269854716100) (lf 1098999269854716100)) (lf 139105067163835) (lf 9297996768450533867548)) (node (node (lf 12819292327) (lf 1107963581577773070) (lf 12819292327) (lf 12819292327)) (node (lf 6376087639) (lf 137454523727976) (lf 6376087639) (lf 6376087639)) (lf 3326229) (lf 7527172396562072010796))) (node (node (node (lf 112711552966797) (lf 9372081013107238862932) (lf 112711552966797) (lf 112711552966797)) (node (lf 178126521434181) (lf 1098969576328445972) (lf 178126521434181) (lf 178126521434181)) (lf 16040943819) (lf 3539297)) (node (node (lf 103364831715468) (lf 90170758676516) (lf 103364831715468) (lf 103364831715468)) (node (lf 61028197556239) (lf 137447141163034) (lf 61028197556239) (lf 61028197556239)) (lf 139104664461493) (lf 7822131139562495524888)) (node (node (lf 846773498580074636) (lf 1157560360539963508) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 8120901719) (lf 134151559610406) (lf 8120901719) (lf 8120901719)) (lf 139105067049149) (lf 8043537107742221467678)) (node (node (lf 33539064487963) (lf 747675608972312590) (lf 33539064487963) (lf 33539064487963)) (node (lf 14966972575) (lf 1044946171204288562) (lf 14966972575) (lf 14966972575)) (lf 3195173) (lf 9372080992216517935150))) (node (node (node (lf 1187857) (lf 137449759055994) (lf 1187857) (lf 1187857)) (node (lf 13826064583) (lf 891820483057057812) (lf 13826064583) (lf 13826064583)) (lf 1639378441197944876) (lf 3506545)) (node (node (lf 270361) (lf 13557309514) (lf 270361) (lf 270361)) (node (lf 5436465229) (lf 127550328815642) (lf 5436465229) (lf 5436465229)) (lf 140204310192311) (lf 7526983236581629083676)) (node (node (lf 3288670225) (lf 9395650572) (lf 3288670225) (lf 3288670225)) (node (lf 52232909905947) (lf 16375513138) (lf 52232909905947) (lf 52232909905947)) (lf 9445881518900173848766) (lf 7896044219945569435678)) (node (node (lf 4094074909) (lf 909805195020877838) (lf 4094074909) (lf 4094074909)) (node (lf 2105565) (lf 9224480030123436720196) (lf 2105565) (lf 2105565)) (lf 3359031) (lf 9371846809433940754486))) (node (node (node (lf 1243039680132513813) (lf 141298250317844) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 14564270277) (lf 11006148634) (lf 14564270277) (lf 14564270277)) (lf 140203773255855) (lf 3244411)) (node (node (lf 125355869667493) (lf 141303619682354) (lf 125355869667493) (lf 125355869667493)) (node (lf 185823505596499) (lf 127554355527716) (lf 185823505596499) (lf 185823505596499)) (lf 113643749955257345633878072) (lf 6862972507520915324956)) (node (node (lf 64324987412501) (lf 9529622542) (lf 64324987412501) (lf 64324987412501)) (node (lf 1810525) (lf 135253218738246) (lf 1810525) (lf 1810525)) (lf 3449251) (lf 9372080983420424912926)) (node (node (lf 8523341879) (lf 8781559984283183562766) (lf 8523341879) (lf 8523341879)) (node (lf 16443547845) (lf 1108016358136594514) (lf 16443547845) (lf 16443547845)) (lf 3293509) (lf 9371909862027747311674)))) (node (node (node (node (lf 13423149200) (lf 9298086866831360507980) (lf 13423149200) (lf 13423149200)) (node (lf 2105533) (lf 130849265893396) (lf 2105533) (lf 2105533)) (lf 1117024664621449384) (lf 3293523)) (node (node (lf 50031738724379) (lf 10804936730) (lf 50031738724379) (lf 50031738724379)) (node (lf 5167947789) (lf 15570108442) (lf 5167947789) (lf 5167947789)) (lf 68727329169461) (lf 8043492064049366286352)) (node (node (lf 12416524453) (lf 141302814277714) (lf 12416524453) (lf 12416524453)) (node (lf 65427317907539) (lf 9002920925262728740900) (lf 65427317907539) (lf 65427317907539)) (lf 9372081034555501002938) (lf 8043699236229295472668)) (node (node (lf 8120639543) (lf 738668407570071566) (lf 8120639543) (lf 8120639543)) (node (lf 8523604055) (lf 137455329034356) (lf 8523604055) (lf 8523604055)) (lf 3473689) (lf 8855364991469339918380))) (node (node (node (lf 112161730035853) (lf 9372081014206750490710) (lf 112161730035853) (lf 112161730035853)) (node (lf 125908377215173) (lf 13556596756) (lf 125908377215173) (lf 125908377215173)) (lf 7584178253) (lf 3260771)) (node (node (lf 990895282853224588) (lf 1157559255659610148) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 114912858300615) (lf 1098986069003108378) (lf 114912858300615) (lf 114912858300615)) (lf 9298276040563618382004) (lf 7822257240352062128152)) (node (node (lf 91277957943850287122137102) (lf 78074720927756) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8120901705) (lf 91264968441894) (lf 8120901705) (lf 8120901705)) (lf 69827243729007) (lf 6862972508620426952734)) (node (node (lf 67623924949019) (lf 9529868302) (lf 67623924949019) (lf 67623924949019)) (node (lf 761945) (lf 127550328815666) (lf 761945) (lf 761945)) (lf 3424553) (lf 7527172400960118521908))) (node (node (node (lf 10035389090458612408334) (lf 1157559254048997388) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 57729259987013) (lf 1044943972181000212) (lf 57729259987013) (lf 57729259987013)) (lf 62129856700463) (lf 3309941)) (node (node (lf 1319065) (lf 2105426) (lf 1319065) (lf 1319065)) (node (lf 7583965257) (lf 1108013059601661978) (lf 7583965257) (lf 7583965257)) (lf 1144050661371592886) (lf 8043492070646436053020)) (node (node (lf 11879702673) (lf 127552744914956) (lf 11879702673) (lf 11879702673)) (node (lf 50033349713947) (lf 111063828348996) (lf 50033349713947) (lf 50033349713947)) (lf 1056889) (lf 9297996769550045495326)) (node (node (lf 8389107741) (lf 1098956382189010958) (lf 8389107741) (lf 8389107741)) (node (lf 1777825) (lf 9224281872839343685702) (lf 1777825) (lf 1777825)) (lf 3350935) (lf 9372026953419035902006))) (node (node (node (lf 1761433) (lf 17247387668) (lf 1761433) (lf 1761433)) (node (lf 12175328519692063703115) (lf 909817289648668698) (lf 12175328519692063703115) (lf 12175328519692063703115)) (lf 1144046262788145326) (lf 3416479)) (node (node (lf 100617059377319) (lf 141300398178372) (lf 100617059377319) (lf 100617059377319)) (node (lf 64327135158293) (lf 137449960325156) (lf 64327135158293) (lf 64327135158293)) (lf 9445854497302006923448) (lf 8043591149838238384156)) (node (node (lf 134702859460773) (lf 78070828662798) (lf 134702859460773) (lf 134702859460773)) (node (lf 6241869853) (lf 130855440597066) (lf 6241869853) (lf 6241869853)) (lf 3383707) (lf 9371846801737359360040)) (node (node (lf 12819292335) (lf 1098956382189273102) (lf 12819292335) (lf 12819292335)) (node (lf 1908841) (lf 9076897093423981297774) (lf 1908841) (lf 1908841)) (lf 3375433) (lf 9371927876426256826426)))) (node (node (node (node (lf 24740957921293) (lf 8855392031758801862734) (lf 24740957921293) (lf 24740957921293)) (node (lf 1450145) (lf 90163309215764) (lf 1450145) (lf 1450145)) (lf 1925227) (lf 3391835)) (node (node (lf 1286173) (lf 141302814277658) (lf 1286173) (lf 1286173)) (node (lf 112713566560397) (lf 16778215450) (lf 112713566560397) (lf 112713566560397)) (lf 139104664576213) (lf 9371783738148436525072)) (node (node (lf 3020201997) (lf 1157559260223012968) (lf 3020201997) (lf 3020201997)) (node (lf 14564384967) (lf 9224480012531250675748) (lf 14564384967) (lf 14564384967)) (lf 2072701) (lf 8043744272225569259548)) (node (node (lf 8120639529) (lf 738668409717555214) (lf 8120639529) (lf 8120639529)) (node (lf 8523603999) (lf 107757643006002) (lf 8523603999) (lf 8523603999)) (lf 3277083) (lf 9371927868729675431980))) (node (node (node (lf 43432789811215) (lf 9372063002007264231514) (lf 43432789811215) (lf 43432789811215)) (node (lf 125358554284229) (lf 16375513108) (lf 125358554284229) (lf 125358554284229)) (lf 7181279277) (lf 3211625)) (node (node (lf 10551816850933027127310) (lf 1157555957258895398) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 131405532717255) (lf 1071965570347876378) (lf 131405532717255) (lf 131405532717255)) (lf 2023543) (lf 9372080980121890029592)) (node (node (lf 855780697969049742) (lf 9395404812) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14564384969) (lf 1071947978161930278) (lf 14564384969) (lf 14564384969)) (lf 115457138711704186634747966) (lf 8043591150937750011934)) (node (node (lf 137451705696443) (lf 9530130446) (lf 137451705696443) (lf 137451705696443)) (node (lf 729121) (lf 1126030756914511922) (lf 729121) (lf 729121)) (lf 3359023) (lf 8855364995867386429492))) (node (node (node (lf 14026940557) (lf 747686058359308302) (lf 14026940557) (lf 14026940557)) (node (lf 114912455614661) (lf 1126010965704917012) (lf 114912455614661) (lf 114912455614661)) (lf 140203907735787) (lf 3408249)) (node (node (lf 1315079681447624741) (lf 17248927854) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 14027448521) (lf 747687701452734500) (lf 14027448521) (lf 14027448521)) (lf 66528440393817) (lf 9371657643955939688476)) (node (node (lf 16174686377) (lf 137448349712396) (lf 16174686377) (lf 16174686377)) (node (lf 138003542139083) (lf 134153572876356) (lf 138003542139083) (lf 138003542139083)) (lf 2105593) (lf 8043708244528061857822)) (node (node (lf 16980091061) (lf 882783597793673230) (lf 16980091061) (lf 16980091061)) (node (lf 2900074) (lf 1126008766681727046) (lf 2900074) (lf 2900074)) (lf 3473729) (lf 8043681238323460374586))) (node (node (node (lf 1499295) (lf 141300532297748) (lf 1499295) (lf 1499295)) (node (lf 120410416455883) (lf 1107975676205760538) (lf 120410416455883) (lf 120410416455883)) (lf 111225898279995991730552880) (lf 3359103)) (node (node (lf 1384489) (lf 1157560357318737988) (lf 1384489) (lf 1384489)) (node (lf 102762974726248130400632852) (lf 90165456814116) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 69827377979451) (lf 9371765730346996776988)) (node (node (lf 134152768102564) (lf 1107963581577723918) (lf 134152768102564) (lf 134152768102564)) (node (lf 14832853205) (lf 15570108498) (lf 14832853205) (lf 14832853205)) (lf 3326221) (lf 9372026945722454507560)) (node (node (lf 17114325151) (lf 9003083042754686468110) (lf 17114325151) (lf 17114325151)) (lf 66527500509225) (lf 3539273) (lf 9372062984415078187066))))) (node (node (node (node (node (lf 581671) (lf 9371864833728054919240) (lf 581671) (lf 581671)) (node (lf 96718788214909369626001440) (lf 91262015455252) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 136904835899561) (lf 3342667)) (node (node (lf 1253401) (lf 130852689133588) (lf 1253401) (lf 1253401)) (node (lf 128657491853515) (lf 91264968343578) (lf 128657491853515) (lf 128657491853515)) (lf 16577896691) (lf 3506559)) (node (node (lf 10920940896786848227366) (lf 111061479604298) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 134155184308437) (lf 8781532974780047196196) (lf 134155184308437) (lf 134155184308437)) (lf 13946306040904549089338) (lf 8043618171436002656284)) (node (node (lf 11437512784544570728498) (lf 882783596853805070) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 14832803997) (lf 130857453863016) (lf 14832803997) (lf 14832803997)) (lf 3178773) (lf 9371765739143089799212))) (node (node (node (lf 95118293082253) (lf 9372081009808703979598) (lf 95118293082253) (lf 95118293082253)) (node (lf 46734412161093) (lf 1098968476816801812) (lf 46734412161093) (lf 46734412161093)) (lf 7449960523) (lf 3473761)) (node (node (lf 33537050976269) (lf 11007172644) (lf 33537050976269) (lf 33537050976269)) (node (lf 1695823) (lf 130849266090010) (lf 1695823) (lf 1695823)) (lf 139104933028021) (lf 6862891440528599253016)) (node (node (lf 96768634421388) (lf 1126030759531855982) (lf 96768634421388) (lf 96768634421388)) (node (lf 16577650887) (lf 11140743206) (lf 16577650887) (lf 16577650887)) (lf 8389566525) (lf 9372026939125384740892)) (node (node (lf 16711622837) (lf 91268994875406) (lf 16711622837) (lf 16711622837)) (node (lf 14967038159) (lf 909835981346619442) (lf 14967038159) (lf 14967038159)) (lf 3408159) (lf 9371783754641110941742))) (node (node (node (lf 113261375783055) (lf 10805583892) (lf 113261375783055) (lf 113261375783055)) (node (lf 1468220762757857351) (lf 111055640870932) (lf 1468220762757857351) (lf 1468220762757857351)) (lf 1639378441600843852) (lf 3285391)) (node (node (lf 1318945) (lf 13154656324) (lf 1318945) (lf 1318945)) (node (lf 8781650092566125297862) (lf 1071967769371164698) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 140204444672183) (lf 6715326497336932417564)) (node (node (lf 3288719377) (lf 8560027917512914272268) (lf 3288719377) (lf 3288719377)) (node (lf 16711885001) (lf 671794) (lf 16711885001) (lf 16711885001)) (lf 9445881521099734106334) (lf 7527109338470707314718)) (node (node (lf 4094124077) (lf 137448483930126) (lf 4094124077) (lf 4094124077)) (node (lf 1826977) (lf 9076707919149887209540) (lf 1826977) (lf 1826977)) (lf 3309875) (lf 9372080995515052818484))) (node (node (node (lf 46732801187861) (lf 1098966829294845966) (lf 46732801187861) (lf 46732801187861)) (node (lf 14564270279) (lf 1126030756914511892) (lf 14564270279) (lf 14564270279)) (lf 140203773485263) (lf 3539321)) (node (node (lf 125905692598437) (lf 17249026170) (lf 125905692598437) (lf 125905692598437)) (node (lf 1522266157846528083) (lf 108862657576996) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 113643749955258445950943288) (lf 8043555121041219354652)) (node (node (lf 1482805) (lf 78067070566414) (lf 1482805) (lf 1482805)) (node (lf 1126021967399051466) (lf 127556637229126) (lf 1126021967399051466) (lf 1126021967399051466)) (lf 3318163) (lf 9298140884738121613342)) (node (node (lf 4228341791) (lf 9002902898769591320590) (lf 4228341791) (lf 4228341791)) (node (lf 16443580645) (lf 9003083075740035301450) (lf 16443580645) (lf 16443580645)) (lf 3195205) (lf 8043735281518988918842)))) (node (node (node (node (lf 13490266265) (lf 9372026963314640552008) (lf 13490266265) (lf 13490266265)) (node (lf 1548473) (lf 111055640674324) (lf 1548473) (lf 1548473)) (lf 132506789159081) (lf 3195219)) (node (node (lf 1777817) (lf 90170758299674) (lf 1777817) (lf 1777817)) (node (lf 5167996997) (lf 13288128538) (lf 5167996997) (lf 5167996997)) (lf 68727597867093) (lf 7822122127965194256400)) (node (node (lf 128105521160359) (lf 1157559258209747018) (lf 128105521160359) (lf 128105521160359)) (node (lf 1761367) (lf 8781541981979301953572) (lf 1761367) (lf 1761367)) (lf 140204578857179) (lf 9371783744745506291740)) (node (node (lf 16577388711) (lf 1125977980355690510) (lf 16577388711) (lf 16577388711)) (node (lf 6376087631) (lf 134156391448686) (lf 6376087631) (lf 6376087631)) (lf 3375385) (lf 7822320301741961707564))) (node (node (node (lf 94568470151309) (lf 9298140915524447191126) (lf 94568470151309) (lf 94568470151309)) (node (lf 178126521466949) (lf 409620) (lf 178126521466949) (lf 178126521466949)) (lf 16846250187) (lf 3162467)) (node (node (lf 120957017759884) (lf 1157552658589745188) (lf 120957017759884) (lf 120957017759884)) (node (lf 61028197523471) (lf 891820483057057818) (lf 61028197523471) (lf 61028197523471)) (lf 139104664330421) (lf 8043492068447412797464)) (node (node (lf 1433647) (lf 1126035157578367094) (lf 1433647) (lf 1433647)) (node (lf 5973401625) (lf 135251071254566) (lf 5973401625) (lf 5973401625)) (lf 1153060609606779068) (lf 6862963501421172195358)) (node (node (lf 67624059232283) (lf 8781397854696597929998) (lf 67624059232283) (lf 67624059232283)) (node (lf 17114587295) (lf 1098989367538040882) (lf 17114587295) (lf 17114587295)) (lf 3260709) (lf 7822239241346715402292))) (node (node (node (lf 44531361898509) (lf 141296639623180) (lf 44531361898509) (lf 44531361898509)) (node (lf 14362935495) (lf 107757643005972) (lf 14362935495) (lf 14362935495)) (lf 1957999) (lf 3539313)) (node (node (lf 270353) (lf 17248632906) (lf 270353) (lf 270353)) (node (lf 7583965263) (lf 130849266352154) (lf 7583965263) (lf 7583965263)) (lf 1144050661371822294) (lf 7600770212876601507868)) (node (node (lf 7583703081) (lf 107761535320076) (lf 7583703081) (lf 7583703081)) (node (lf 52232909840411) (lf 16509747250) (lf 52232909840411) (lf 52232909840411)) (lf 2105473) (lf 8043618172535514284062)) (node (node (lf 8389107765) (lf 78070828908558) (lf 8389107765) (lf 8389107765)) (node (lf 1810593) (lf 909835981883523142) (lf 1810593) (lf 1810593)) (lf 3506487) (lf 9371864823832450269238))) (node (node (node (lf 10182981059645553180693) (lf 1318932) (lf 10182981059645553180693) (lf 10182981059645553180693)) (node (lf 15638012101) (lf 90163309215770) (lf 15638012101) (lf 15638012101)) (lf 1144046262788374734) (lf 3277179)) (node (node (lf 125356406538405) (lf 141303753916466) (lf 125356406538405) (lf 125356406538405)) (node (lf 1744981) (lf 130852890460196) (lf 1744981) (lf 1744981)) (lf 136905775554793) (lf 8043564128240474112028)) (node (node (lf 64324987297813) (lf 78068681179150) (lf 64324987297813) (lf 64324987297813)) (node (lf 6241869909) (lf 137452242026566) (lf 6241869909) (lf 6241869909)) (lf 3482023) (lf 9371765736944066543656)) (node (node (lf 4228243487) (lf 9002920913168100835342) (lf 4228243487) (lf 4228243487)) (node (lf 16443547813) (lf 1126030756914511954) (lf 16443547813) (lf 16443547813)) (lf 3342661) (lf 8855419042361449857082)))) (node (node (node (node (lf 13423149208) (lf 9372026965513663807564) (lf 13423149208) (lf 13423149208)) (node (lf 1515697) (lf 134148203429908) (lf 1515697) (lf 1515697)) (lf 1080992018976014504) (lf 3342675)) (node (node (lf 50031738740763) (lf 108862456250394) (lf 50031738740763) (lf 50031738740763)) (node (lf 114912724082885) (lf 15972810778) (lf 114912724082885) (lf 114912724082885)) (lf 1675407239156768820) (lf 7822230214356251344912)) (node (node (lf 15637749925) (lf 141303619682386) (lf 15637749925) (lf 15637749925)) (node (lf 65426781003847) (lf 1071946878650302500) (lf 65426781003847) (lf 65426781003847)) (lf 9372081034554964132026) (lf 9371864809538799108124)) (node (node (lf 3825639449) (lf 7231862345302922264590) (lf 3825639449) (lf 3825639449)) (node (lf 6376054815) (lf 137455463252086) (lf 6376054815) (lf 6376054815)) (lf 3490073) (lf 9298086849239174463532))) (node (node (node (lf 1171471) (lf 9298239996915272777818) (lf 1171471) (lf 1171471)) (node (lf 125908377247941) (lf 671764) (lf 125908377247941) (lf 125908377247941)) (lf 7584178221) (lf 3309923)) (node (node (lf 34636696870927) (lf 11141390374) (lf 34636696870927) (lf 34636696870927)) (node (lf 131405666967755) (lf 1107993268392067098) (lf 131405666967755) (lf 131405666967755)) (lf 9150688575524852891828) (lf 8043618169236979400728)) (node (node (lf 11142328850567594819598) (lf 8559928838321111941132) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 5973286937) (lf 1071947978161668134) (lf 5973286937) (lf 5973286937)) (lf 69827243663455) (lf 8043564129339985739806)) (node (node (lf 11585104751533025091610) (lf 107761669537806) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 761937) (lf 137447141425202) (lf 761937) (lf 761937)) (lf 3457321) (lf 7822320306140008218676))) (node (node (node (lf 10035389090458612408332) (lf 88520215658510) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 57730333745221) (lf 1098987168514752532) (lf 57730333745221) (lf 57730333745221)) (lf 69826438094895) (lf 3342709)) (node (node (lf 1319057) (lf 15570575464) (lf 1319057) (lf 1319057)) (node (lf 5436416017) (lf 1099009158747635738) (lf 5436416017) (lf 5436416017)) (lf 1144050111280234678) (lf 8855148809891132719132)) (node (node (lf 16174686383) (lf 130851279847436) (lf 16174686383) (lf 16174686383)) (node (lf 67626072694811) (lf 13154009156) (lf 67626072694811) (lf 67626072694811)) (lf 1056881) (lf 9371783745845017919518)) (node (node (lf 16980091067) (lf 1107963581577969678) (lf 16980091067) (lf 16980091067)) (node (lf 2105553) (lf 1044943972181098566) (lf 2105553) (lf 2105553)) (lf 3375425) (lf 9298276005921082507318))) (node (node (node (lf 12282224793) (lf 107762944606228) (lf 12282224793) (lf 12282224793)) (node (lf 1486246156383649867) (lf 90165456699418) (lf 1486246156383649867) (lf 1486246156383649867)) (lf 1144045712696787118) (lf 3473789)) (node (node (lf 11678318759) (lf 1157552660737228868) (lf 11678318759) (lf 11678318759)) (node (lf 48933972254741) (lf 882795691481907236) (lf 48933972254741) (lf 48933972254741)) (lf 9445854496202495295672) (lf 9371756723147742019612)) (node (node (lf 103366442524836) (lf 1044913185855012878) (lf 103366442524836) (lf 103366442524836)) (node (lf 8389369941) (lf 134153975529546) (lf 8389369941) (lf 8389369941)) (lf 3178765) (lf 9371864816135868874792)) (node (node (lf 17114325175) (lf 1107963581578231822) (lf 17114325175) (lf 17114325175)) (lf 66528037642313) (lf 3424585) (lf 9298239979323086733370)))) (node (node (node (node (lf 42333143965709) (lf 9150666037728258162766) (lf 42333143965709) (lf 42333143965709)) (node (lf 2105521) (lf 882795691481792532) (lf 2105521) (lf 2105521)) (lf 909419) (lf 3318163)) (node (node (lf 15944730714125) (lf 134151224066074) (lf 15944730714125) (lf 15944730714125)) (node (lf 121509793849485) (lf 107756703334426) (lf 121509793849485) (lf 121509793849485)) (lf 139104664576181) (lf 9371864802941729341456)) (node (node (lf 97318390243469) (lf 1157560359734657128) (lf 97318390243469) (lf 97318390243469)) (node (lf 16577667287) (lf 11140481062) (lf 16577667287) (lf 16577667287)) (lf 8389615733) (lf 8855419025868775440412)) (node (node (lf 8120639513) (lf 8560027918612425900046) (lf 8120639513) (lf 8120639513)) (node (lf 14967070935) (lf 1044942872669356082) (lf 14967070935) (lf 14967070935)) (lf 3293467) (lf 9372026947921477763116))) (node (node (node (lf 43433863553039) (lf 9372063014101892137072) (lf 43433863553039) (lf 43433863553039)) (node (lf 125358554316997) (lf 16509747220) (lf 125358554316997) (lf 125358554316997)) (lf 8389533773) (lf 3178861)) (node (node (lf 10551960966121102983182) (lf 1157560355305472038) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 113813078204559) (lf 1098987168514752538) (lf 113813078204559) (lf 113813078204559)) (lf 66528440148023) (lf 6198817663272125448220)) (node (node (lf 1071961176731410598) (lf 1044912086343385100) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 16711885015) (lf 9076870032243798425638) (lf 16711885015) (lf 16711885015)) (lf 115457138711704186634616894) (lf 6863008537417445982238)) (node (node (lf 137451705696443) (lf 127552879132686) (lf 137451705696443) (lf 137451705696443)) (node (lf 106390194915959185433296928) (lf 9002902928456405270596) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3506479) (lf 8043735278220454035508))) (node (node (node (lf 7674638256168252850316) (lf 17248141326) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 119310502125765) (lf 127550328815636) (lf 119310502125765) (lf 119310502125765)) (lf 132507192090799) (lf 3424633)) (node (node (lf 160531650773029) (lf 17248977012) (lf 160531650773029) (lf 160531650773029)) (node (lf 16174948559) (lf 8781397866791225835556) (lf 16174948559) (lf 16174948559)) (lf 66528440393785) (lf 6862945485923151052828)) (node (node (lf 32439284441139) (lf 909804095509250060) (lf 32439284441139) (lf 32439284441139)) (node (lf 138003676356811) (lf 135253084520516) (lf 138003676356811) (lf 138003676356811)) (lf 2105585) (lf 8043735266125826129950)) (node (node (lf 12684992669) (lf 9224254820455253835790) (lf 12684992669) (lf 12684992669)) (node (lf 1925349) (lf 9003083073541012045894) (lf 1925349) (lf 1925349)) (lf 3506497) (lf 8043699252721969889338))) (node (node (node (lf 1761439) (lf 111061479538708) (lf 1761439) (lf 1761439)) (node (lf 129206509478091) (lf 1125990074983677978) (lf 129206509478091) (lf 129206509478091)) (lf 1153054011731804368) (lf 3383707)) (node (node (lf 57727112241189) (lf 1157536168196784198) (lf 57727112241189) (lf 57727112241189)) (node (lf 134704738771141) (lf 1071946878650040356) (lf 134704738771141) (lf 134704738771141)) (lf 68727731871803) (lf 7527109337371195686940)) (node (node (lf 134153036538020) (lf 1125977980355641358) (lf 134153036538020) (lf 134153036538020)) (node (lf 14832853197) (lf 15972810834) (lf 14832853197) (lf 14832853197)) (lf 3440913) (lf 9372080988917983051816)) (node (node (lf 516153) (lf 9076870019049658892302) (lf 516153) (lf 516153)) (lf 1621361844068098120) (lf 3162443) (lf 9372080998813587701818))))) (node (node (node (node (node (lf 11342651537) (lf 8855365006862502707272) (lf 11342651537) (lf 11342651537)) (node (lf 1564861) (lf 213012) (lf 1564861) (lf 1564861)) (lf 128108474212521) (lf 3359055)) (node (node (lf 10330573028833030774804) (lf 134151224066068) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 128657491869899) (lf 1125991174495322138) (lf 128657491869899) (lf 128657491869899)) (lf 16846332147) (lf 3539327)) (node (node (lf 10920940896786848227364) (lf 141300800831562) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 134154915848388) (lf 9002893903664964468772) (lf 134154915848388) (lf 134154915848388)) (lf 140204713140459) (lf 8855274910680699322396)) (node (node (lf 11437512784544570728486) (lf 909805195020681230) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 16980353229) (lf 134155988795496) (lf 16980353229) (lf 16980353229)) (lf 3277077) (lf 8043618180232095678508))) (node (node (node (lf 112710479126669) (lf 9298239993616737894484) (lf 112710479126669) (lf 112710479126669)) (node (lf 1459212463857270853) (lf 11140382740) (lf 1459212463857270853) (lf 1459212463857270853)) (lf 8255266891) (lf 3490145)) (node (node (lf 85837127663781805736280076) (lf 17248321572) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 61028197556295) (lf 134148203626522) (lf 61028197556295) (lf 61028197556295)) (lf 136905641074869) (lf 8043483061248158040088)) (node (node (lf 103365905588364) (lf 1157562559160598638) (lf 103365905588364) (lf 103365905588364)) (node (lf 1108007568621101254) (lf 127554489745446) (lf 1108007568621101254) (lf 1108007568621101254)) (lf 114852675792889672658288700) (lf 9372080982320913285148)) (node (node (lf 16711622825) (lf 7305658328797149446158) (lf 16711622825) (lf 16711622825)) (node (lf 17114587351) (lf 108857154650162) (lf 17114587351) (lf 17114587351)) (lf 3490079) (lf 9298086850338686091310))) (node (node (node (lf 927837191354318991) (lf 2105377) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 118211393167559) (lf 5503336468) (lf 118211393167559) (lf 118211393167559)) (lf 1639378441600843820) (lf 3457393)) (node (node (lf 270367) (lf 17248583748) (lf 270367) (lf 270367)) (node (lf 8191291231262545068174) (lf 1098989367538040858) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 136905775308983) (lf 6862900449926877265948)) (node (node (lf 3288703017) (lf 8781388846397831544844) (lf 3288703017) (lf 3288703017)) (node (lf 1794139) (lf 15570108466) (lf 1794139) (lf 1794139)) (lf 9445881521099733975230) (lf 7600896314765679738910)) (node (node (lf 4094124061) (lf 882783596854001678) (lf 4094124061) (lf 4094124061)) (node (lf 1810649) (lf 9224281871739832057924) (lf 1810649) (lf 1810649)) (lf 3326259) (lf 8043618185729653817398))) (node (node (node (lf 1243039678521868309) (lf 1107974028549603342) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 15638012103) (lf 1108019656671526932) (lf 15638012103) (lf 15638012103)) (lf 140203773485231) (lf 3187075)) (node (node (lf 125906229502117) (lf 10805198898) (lf 125906229502117) (lf 125906229502117)) (node (lf 185823237144659) (lf 111061680865316) (lf 185823237144659) (lf 185823237144659)) (lf 113643749955258445950812216) (lf 9297933718055750565916)) (node (node (lf 29140480991253) (lf 738668406630416398) (lf 29140480991253) (lf 29140480991253)) (node (lf 137453719216330) (lf 130855172161606) (lf 137453719216330) (lf 137453719216330)) (lf 3350935) (lf 9371927861033094037534)) (node (node (lf 8523341883) (lf 9076689875064563744782) (lf 8523341883) (lf 8523341883)) (node (lf 15638241477) (lf 9076897073632771997770) (lf 15638241477) (lf 15638241477)) (lf 3227973) (lf 8043744288718243676218)))) (node (node (node (node (lf 11275534480) (lf 9372081006510169096264) (lf 11275534480) (lf 11275534480)) (node (lf 1548465) (lf 5503139860) (lf 1548465) (lf 1548465)) (lf 136904835670185) (lf 3227987)) (node (node (lf 32437673631771) (lf 1318938) (lf 32437673631771) (lf 32437673631771)) (node (lf 42336231399437) (lf 13556596762) (lf 42336231399437) (lf 42336231399437)) (lf 68727597867061) (lf 8043483056850111528976)) (node (node (lf 15637749927) (lf 1157562556744679498) (lf 15637749927) (lf 15637749927)) (node (lf 48934106587207) (lf 9002902910864219226148) (lf 48934106587207) (lf 48934106587207)) (lf 9372081034555501134042) (lf 7822320292945868685340)) (node (node (lf 1107989974287311014) (lf 6125057700878335901710) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 8523604059) (lf 135255903092846) (lf 8523604059) (lf 8523604059)) (lf 3408153) (lf 7600977387255553949740))) (node (node (node (lf 112160656195725) (lf 9371927891819419615318) (lf 112160656195725) (lf 112160656195725)) (node (lf 117111747322053) (lf 13153894420) (lf 117111747322053) (lf 117111747322053)) (lf 137454927306954) (lf 3195235)) (node (node (lf 120958896832669) (lf 1071946882073083940) (lf 120958896832669) (lf 120958896832669)) (node (lf 100948774286038799349235726) (lf 909834881834975258) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 9298276040563618513108) (lf 8855256894083166552088)) (node (node (lf 61026049777679) (lf 1157562559697469558) (lf 61026049777679) (lf 61026049777679)) (node (lf 8120901717) (lf 137450094542886) (lf 8120901717) (lf 8120901717)) (lf 1153060609204125884) (lf 8043555122140730982430)) (node (node (lf 34638576115739) (lf 9002758783581515202574) (lf 34638576115739) (lf 34638576115739)) (node (lf 778329) (lf 1107996566926999602) (lf 778329) (lf 778329)) (lf 3309861) (lf 9371765743541136310324))) (node (node (node (lf 10035389081661512728588) (lf 141296640081932) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 14362984647) (lf 909835981346619412) (lf 14362984647) (lf 14362984647)) (lf 69826572574799) (lf 3178869)) (node (node (lf 1319071) (lf 1318994) (lf 1319071) (lf 1319071)) (node (lf 5436465169) (lf 134148203888666) (lf 5436465169) (lf 5436465169)) (lf 1144050661371822262) (lf 7822131141761518780444)) (node (node (lf 7583703057) (lf 108861046964236) (lf 7583703057) (lf 7583703057)) (node (lf 67626341195803) (lf 16778215474) (lf 67626341195803) (lf 67626341195803)) (lf 1056895) (lf 8855274911780210950174)) (node (node (lf 4094009373) (lf 1044913185855258638) (lf 4094009373) (lf 4094009373)) (node (lf 1777873) (lf 8560199086184591867974) (lf 1777873) (lf 1777873)) (lf 3522871) (lf 9371900852629469298742))) (node (node (node (lf 1302681) (lf 2105364) (lf 1302681) (lf 1302681)) (node (lf 8560262142083443769540) (lf 882795691481792538) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 1144046262788374702) (lf 3375485)) (node (node (lf 125356406571173) (lf 1157533969039278148) (lf 125356406571173) (lf 125356406571173)) (node (lf 64327135158341) (lf 134151425392676) (lf 64327135158341) (lf 64327135158341)) (lf 136905775554777) (lf 6862999529118679597084)) (node (node (lf 93091568025198314593222676) (lf 882783596853755918) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 6241869901) (lf 13556662346) (lf 6241869901) (lf 6241869901)) (lf 3514795) (lf 8043618178033072422952)) (node (node (lf 8523341871) (lf 1044913185855520782) (lf 8523341871) (lf 8523341871)) (node (lf 15369543845) (lf 1108019656671526994) (lf 15369543845) (lf 15369543845)) (lf 3211591) (lf 9150566947541339553850)))) (node (node (node (node (lf 109962438312080) (lf 9372062994310682837068) (lf 109962438312080) (lf 109962438312080)) (node (lf 1515681) (lf 135247849275412) (lf 1515681) (lf 1515681)) (lf 1117020815994978472) (lf 3391829)) (node (node (lf 1270064576834273307) (lf 141300800765978) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 114912724082829) (lf 16375513114) (lf 114912724082829) (lf 114912724082829)) (lf 1675405039931916340) (lf 9371765723749927010320)) (node (node (lf 8560118009301034123428) (lf 141303753916498) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 65427317907527) (lf 9003083054849314373668) (lf 65427317907527) (lf 65427317907527)) (lf 9298289549712696230074) (lf 8043708243428550230044)) (node (node (lf 8120639541) (lf 7305649321597894688782) (lf 8120639541) (lf 8120639541)) (node (lf 8523604047) (lf 891820483057057842) (lf 8523604047) (lf 8523604047)) (lf 3522841) (lf 8855392013067104190508))) (node (node (node (lf 2080514063) (lf 9372026973210245202010) (lf 2080514063) (lf 2080514063)) (node (lf 116561924391109) (lf 15570108436) (lf 116561924391109) (lf 116561924391109)) (lf 8389484621) (lf 3342691)) (node (node (lf 52228882915343) (lf 17248337958) (lf 52228882915343) (lf 52228882915343)) (node (lf 114912858300559) (lf 1126007667169984538) (lf 114912858300559) (lf 114912858300559)) (lf 9298262528114529304756) (lf 9371864807339775852568)) (node (node (lf 131403519221903) (lf 76967558938636) (lf 131403519221903) (lf 131403519221903)) (node (lf 8120901657) (lf 7305793449980110340134) (lf 8120901657) (lf 8120901657)) (lf 69827243663423) (lf 6862999530218191224862)) (node (node (lf 12752224443) (lf 108861181181966) (lf 12752224443) (lf 12752224443)) (node (lf 729169) (lf 1071984262045827122) (lf 729169) (lf 729169)) (lf 3506473) (lf 7822338320538517733428))) (node (node (node (lf 9731956877) (lf 88520215707662) (lf 9731956877) (lf 9731956877)) (node (lf 12101532535098593321030) (lf 1044946171204288532) (lf 12101532535098593321030) (lf 12101532535098593321030)) (lf 13503584177088541573198) (lf 3252619)) (node (node (lf 1351717) (lf 17248878696) (lf 1351717) (lf 1351717)) (node (lf 7583965201) (lf 1108016358136594458) (lf 7583965201) (lf 7583965201)) (lf 2039929) (lf 9150296715071022415900)) (node (node (lf 11879686313) (lf 134149814779916) (lf 11879686313) (lf 11879686313)) (node (lf 67626072629275) (lf 127556503011396) (lf 67626072629275) (lf 67626072629275)) (lf 2105599) (lf 8043681222930297585694)) (node (node (lf 12685058221) (lf 1125977980355887118) (lf 12685058221) (lf 12685058221)) (node (lf 1712289) (lf 1071965570347974726) (lf 1712289) (lf 1712289)) (lf 3408193) (lf 9372062982216054931510))) (node (node (node (lf 14429708441) (lf 141300398063636) (lf 14429708441) (lf 14429708441)) (node (lf 1486246157188956235) (lf 1071946878649925658) (lf 1486246157188956235) (lf 1486246157188956235)) (lf 1974385) (lf 3506557)) (node (node (lf 12215189671) (lf 1098986072023400516) (lf 12215189671) (lf 12215189671)) (node (lf 64327672045637) (lf 891802890870865956) (lf 64327672045637) (lf 64327672045637)) (lf 2056315) (lf 6863008536317934354460)) (node (node (lf 1098981675520925860) (lf 1071934784021889038) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 6241820701) (lf 135253487173706) (lf 6241820701) (lf 6241820701)) (lf 3244301) (lf 8855364989270316662824)) (node (node (lf 12819226783) (lf 1125977980356149262) (lf 12819226783) (lf 12819226783)) (lf 66528037642281) (lf 3457353) (lf 9372026955618059157562)))) (node (node (node (node (lf 42334217707533) (lf 9298239990318203011150) (lf 42334217707533) (lf 42334217707533)) (node (lf 2105505) (lf 891802890870751252) (lf 2105505) (lf 2105505)) (lf 1007723) (lf 3375457)) (node (node (lf 33537051025429) (lf 141303753916442) (lf 33537051025429) (lf 33537051025429)) (node (lf 990906280989769924) (lf 111055640870938) (lf 990906280989769924) (lf 990906280989769924)) (lf 134706483601589) (lf 9372026932528314974224)) (node (node (lf 103915460010125) (lf 1126027460996972648) (lf 103915460010125) (lf 103915460010125)) (node (lf 135804653068487) (lf 107763280150566) (lf 135804653068487) (lf 135804653068487)) (lf 68727732084797) (lf 9150566931048665137180)) (node (node (lf 12416639157) (lf 8781388847497343172622) (lf 12416639157) (lf 12416639157)) (node (lf 14967070927) (lf 1071964470836232242) (lf 14967070927) (lf 14967070927)) (lf 3326235) (lf 9372080991117006307372))) (node (node (node (lf 113811198713999) (lf 9372081028500401651824) (lf 113811198713999) (lf 113811198713999)) (node (lf 1630279) (lf 16778215444) (lf 1630279) (lf 1630279)) (lf 8389533741) (lf 3244397)) (node (node (lf 10551960982613844549658) (lf 1125991177113255974) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 122609439694991) (lf 1126008766681628698) (lf 122609439694991) (lf 122609439694991)) (lf 69826975031351) (lf 6346391615862070296604)) (node (node (lf 1071961176731410574) (lf 1098955282677137420) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 14564368585) (lf 13153894450) (lf 14564368585) (lf 14564368585)) (lf 115457138711704186097745982) (lf 8043600158137004769310)) (node (node (lf 16778756283) (lf 130851414065166) (lf 16778756283) (lf 16778756283)) (node (lf 1827037) (lf 9224263857341322543172) (lf 1827037) (lf 1827037)) (lf 3162419) (lf 8855392017465150701620))) (node (node (node (lf 29139004497941) (lf 88520216166414) (lf 29139004497941) (lf 29139004497941)) (node (lf 13490512069) (lf 1071984262045827092) (lf 13490512069) (lf 13490512069)) (lf 140203907735759) (lf 3449251)) (node (node (lf 160532187643941) (lf 17248993398) (lf 160532187643941) (lf 160532187643941)) (node (lf 14027448465) (lf 9002758795676143108132) (lf 14027448465) (lf 14027448465)) (lf 66528306077785) (lf 8043537106642709839900)) (node (node (lf 168228903354419) (lf 8560181039900245147660) (lf 168228903354419) (lf 168228903354419)) (node (lf 1126021967399051466) (lf 137452107808836) (lf 1126021967399051466) (lf 1126021967399051466)) (lf 3187075) (lf 8043744273325080887326)) (node (node (lf 16980091037) (lf 7453376396575170412558) (lf 16980091037) (lf 16980091037)) (node (lf 1990885) (lf 9076897071433748742214) (lf 1990885) (lf 1990885)) (lf 3522881) (lf 8043708259921224646714))) (node (node (node (lf 1761463) (lf 17247649812) (lf 1761463) (lf 1761463)) (node (lf 129207314784459) (lf 11140382746) (lf 129207314784459) (lf 129207314784459)) (lf 1153054011731607728) (lf 3408255)) (node (node (lf 57727649128487) (lf 1157552660871446598) (lf 57727649128487) (lf 57727649128487)) (node (lf 134705007206597) (lf 1098968476816916516) (lf 134705007206597) (lf 134705007206597)) (lf 69827243499579) (lf 7600896313666168111132)) (node (node (lf 1098981675520925860) (lf 738668406630465550) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 16980353243) (lf 16375513170) (lf 16980353243) (lf 16980353243)) (lf 3457297) (lf 7527082324569524437036)) (node (node (lf 516145) (lf 9076897040647423164430) (lf 516145) (lf 516145)) (lf 1621361844068098088) (lf 3244363) (lf 8855355999663247949896))))))
set_option maxRecDepth 524288 in
private def p22647 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x246a0b7c5570ab6205c2ac88190aba20540b7880507ea10fc3c880e301ca1ee411c848f1936156c2ac83d107960c0c259416f8aae156440c855d102a1f4c2ab800d0d6e002c34e855b102e156440c848f0aae0f2c10f821302de017c057871482df156c2ab8817066e065c2ac8819039a033406b808b02de17242c747d78aae157440a85590fa220623e9c7b901c61f4621f87908f9f198427547cd87d215742ad810b08251f2e0c781830acd1ebe2f1822c8c5b18b41ed478587b62fd413a476d845217ac06e47418b4219cc2c746fb8ada191a37ac21d0426048a358c55d0ab6104c00684108bef15742ad891b1166045420c44b989d6096433086490bed12ce25c83df09651a5e03180610de9159e2b387410ad70f441e583048acf15742ad86b11962122c3a082ed0aae15743e9855b0fae1ac43e583f5066615643ec83d5079610fc21e87850f9a1f3c1518019005200ac34b86fb0ad6066c0cb876d0f5e038c2b347cf8aae15743e985590fb2156c3eb86b10f960fd421e87cd087e1e1424583330432084c1f58c9100320a6c014802b0fa21a5c37d84870ad612c40cd8cb50ed91d062ab855d0fa6156c3eb86b10f960fd42ac87d90f9e12343a0823b18e20fac48d47418aae1f3c1e583d50aae15643ec855d0fa61ac43e5843d0f9a0a8c00c855b0fae0fd410c8213087e1e14014802b0d2e1bec3a0819b032e1db43d78cb581c605d2658c3e5082132ae1f5823c8ad715642ab87d903a60de42ae87d305ae053c066855b0fae153410f856a8e8315642ab87d903a60de42ae87d305ae053c066855b0fae153410f848d065e15ae275865b0cba15a42b585a10afa188c0538051077a02dc01a8c8f0e811ac62ab855d0fa6156c3eb8cab07ee1db40058697001a1ac465a8cb11922155c2ae87d305ae156c3eb833701960064657c0550afa15ac2c8808899570f441e58cb7195632bc1814cb78aae156c65a87d69957155c2ad87d70f9e0cbc2ac87d9091a153427586610ada16d432e856b0afa15743e9843d0f9a10fc3c283d5079608741098cb119560a8c095823104da035c48d81070972038c3b64cab803200a434b80cd195532d60cd819d0eda00343584cb380ae0b22658c14d029e1db40058696995f155c2ae87d30ab21f64117843d0f9932b60a78cab85ae0152654c357120d329e065808a994b19cc3384ca385f6185c32d4ca187b6157c3164c9f844e32762f68c4f01c117ae2d785b18c3a17aa2b3c8ad11ea036c2d885670459326e208891a924315c42cb47d1921624842ab83cb07860d7c48983510fa1326627e88a2992f16842b4858f0115325611485e387b6178c333862c99270f2c10f8213016532462ab855d0fa615643ec821d042610fc09387848dcf084c105846f03751b8e0b680e083a307440e481c50dcd074637181d10e15323e10583c3018532361de853d0cf6187a0ecc1d9191703440574c8781a20e046434c89890e0f8a643c39f07b1321619f830498fb0b6c1cf8c8118fa0f6413d833f0479120e2ae82e30905320e2ae848299030dec1be823c98ff175c102445988f2116263ec2db18fa0f6263acc75040931f612e82c698f712242664c798ae218aa63bc56b0cb9189e1de85a10ce6188230bc6730c2d15be2b78627077931d62ea867b8cfa19ea2e4c6730b91166632b859898e706cc59f4c7187ce08ea0abc40f09e904860ab81d701c60482637c48907c531b607181d702ed31ae1c3852e98d3230c4608220916f22d445b822090df21b4437822098cf17fc3074c658a8613522e8c67d0ba115062a7854098c715441bc82050152175c630c6730b41317e2aa847b040a191c32485da98bb183c62dc6570cd531661f683e28acb184c24c85650ca518f6333863c98af18bc1ed4c558aba15642ab882508a2207a2f8c3d5043e0874014805c8b8718742f845678ace17b2237c0050b8610a42ab80f10aba0874105846d08de04ec16188c898a7121c2574c0588521f562ae855708d917fe32b85fe8b8715642ab8213041630143ea81b70a29158e2b185c298a30bbc61e4c4f8ace16c2626c28904591f563ea88c2987330142ac855707be30e22d4c29b0479157e2af85a901c1312e1748c49845a311e5ff860a8b0b199c2c24097813a025a622c30d05d5310e247848d1883058461882e8987f187430946338c660f6a61ec3db05d218ce31986118c8a18423eacc3d090e122446988dd187e03c41058219031e236c1a385630ab615642e1861102be1f541744c3f8306237a61ecc05187715642ab8c398426082c61bc1b70a21158e2b18c358c663032619c2eb02c630c6309861d0b8930be0c18c1787b6305c0b14c2d854e11e440847d58922124c3ea4c2b813a01aa614c18302c5309e31983da983b3074612c0e10b7e308e33385a89843307460fcc1707b530760b481608aeb199c2ba4bf597ea17fa60dc16b18330f6c0b08c178c66305632285c298270a246054c07980e09e2608c3db054e18d413c86038c3a180a607c631181b10741ed4c0b980e09da604c55f0bc608aa603c5610bfd30162ac855707c210b45fd851307960f0c1b04c03851a300613b822d0bfa2ffe33385e2808b015c0224bfd845e0a7a5fdc213041606da5fcc09d004517be33485ee8ac315845fbc63107b52fd632b863087f30b4c0a683f908f5) (ReplayFast.packedGroup 6 0x1522f8c5590aae0f441e184bb062a0c9c41944b985a60fd419984b88baf15642ab804d088220620bac3ed07d615642ad83d107960864109830302ea12ca2dac88311ea0bc448945a5901e0fd446b45a1890a15ce1f283e28ae301342ac8557087e006c3934569890a0f8a1fdc25f0029021e5fd808686570fac1f142cb85961c8c38680950db50b2e165875501221fca157c25f047102c6428889b013a220a043c3cb078602c41b183cb042615642ab83d5043a121c288842d010d02c605885590aae121c28940b18796084c10f80b10aae0f5410e83fb08de1fcc157805d191e1a6c3aa8091109a006c093832a855f155c23787f30796084c10f80b107f60abc4518569112e0d4444c45698ab615641ea83cb057a0a0414383dd07c2092c2578567845e0a8a157c0350aae15643fe81d306f21fcc245823f009a15342b389190a4e0d4c1a5866f121e15cc15e86070fc60b34157456786aa213c04e887e88df224447281b311850fee2ac85570e4e1c8c38684fd11c90cae2ac85570f3e1cc43cd846f0f110b2e049808f0ecd048612f823a817b097c008404d84260b2c1e5821f0aae157402680b30e4902ee1f7823a810f049c1508714809b155c2ae8087009a1f0c02f85710d71013602685690ce215642ab855d107e074c1bc854d117a122c29384f70ab2155c2ae883f07960f0c109820b03721fdc27e8c42810f087410c8213041621ba026c5570aba03242ad883d0b1e013435c8077866e0674044404d8cb60b2c2ab855b0aba20f42a6807710620cac043869f017a001c004877b0832066c428888309d2027402640878aae156c2ae883d00ee20c4043819b01761dea043c5570aba021c3e180771062196c10c85570ab6157441e832b0a9a084c2d081790916139a05dc5570ab6157441e832b0c42156441f837901921534006880d05aa0ef41ca806f0ed101de2ab855d0bae156441f81d30192156c41e854d00ee01e43b48567032607a410285570aba021c3e185a501920b2c2ad883d07aa087c10e83fb02421a7c003805d017a106401a888310a2027405d4121859615742ab814b02921dec090879c87f715742ab8009001a1a7c0a5877a810f16942c785570aba0324165855b107a0f5410f821d010e1ae42da83af065620c403b80790ed2159c0f480c1006a017434f85570aba156c41e85b50666203419588310b1e021c35c81970bae156441f81d30192153403b80790ed2159c0f48205029600343bd40bd800e00241fd404d8c4216942ac85570aba20fc1bc80c90596156c41e854d07aa087c10e84bd0ace01d43b48395077a02f401a804d00ba1a7a2d0c5570ab615742d0883c8b6b155c2ad855d107a065c2ac883f091e153432d84e70b1e021c35c85a180e601c441884bd0acd021e0cb80c9066e017c04342cb8ab2155c2ae883f0ab620f400c85710d72032c19b819d05961f0c5fa8696893f032c1bc805f015111be0488c9888d319242da42cb9052227c2b882190426003c45e805702ea0fac44f85570aba03ac01285f10e4a05bc655849f0ab2155c2ae883f03a60de42d0876908de156c41e85710d720cdc00c854d07960f0c10e820b01ea0f8c09f842b085211a41af82cb0c4e20da414c89f0aae15742ad883d0ae21ae40ce83370032156441f83d107960864109800f117a05d41f680eb004a1c941bc81d30fae018418188288faf032c3eb48bd8432084c0bc489f88de0864109810902e91b9e10280890bb2164632f85908b4301ec2d085668d2f1c941bc805f192e02a22e5c5d9040916862ab855b0aba20f42d084bd00fa20c22d0c46f01e2155c2ad855d107a15c435c819d066e156441f854d0796087c109820b0d2e02bc245872509ce0de40e986590cb615cc2b485cb0ce2061c29381e109ee06ec3fb446f8aba155c2ad883d0b421da403d807d0ace20c426984bd113e22f4476846f0dce24bc0d987f68b43155c2ae85710d72156c41e819d066e032c2d085690b1e02222d0c5590aae157441f82130796087c057872503a60de42b886b90d2e122c06580190a9a0f0c2d08671014e149c04884f718870d8c41b47158e2a05ba34bc5590aae157441f855b107a0f441e5821f0432084c0bc8305015e1f0c4148697091e22220bbc219042605da48bc0cb011601542e7c5910cbe15f22b8c55d0aae156441f855b107a15340378bf500e601c43b487251062159c269832b097a064c0f4889f122e23b4048808f18861fdc27386e70cca061c2b885ce992319f42e54bf58796087c10980ae8c4f032404883910c4e029a410c663102f18a42ca40a983a602a2165c55d0aae0b4416588208ee7065c27543fb8aba155c3b983f507f51dce2ae85570ee6203240ac8050c3d15b62b6857e900b19f42d147d781161d0405447d38366305a258c55b0ab2155c24284cd099e12c4186818102ca1f461738c3102bd1ee61738775848208aa38ac55d0ab2155c38a8775107d0fee1fd877a8f230fb4076477387ee1dca3bac4410f3d1c562ae8557087a110c3ce46f584da08e235bc22d0bd717ac06f469d8aba156c08784128b9315c42c1416f82de1bd43eb416f8aae156440c855d102a1f442ad8557102e157440a816f0eea0fdc46b855b0b92039c2ae816f082517262ad8557102e157440a816f0eea0fdc2ac88190f7203b424783ed07d2)) (q (ReplayFast.packedGroup 6 0x214c03283f700361f143be80e30f3d01f62ac855704260f2c10f802901661c9c026804b0ab62104407801307ea04540584029809a0b5c0a780cd001208fc2ac85570ab6210400c80550b0617842fd8029101e0fd419982568053002403a85590aae156c420804d07a20f2c12f8267061620ac014807712360fdc3be800d062501de2ac855700ea0f441e5830b105600a417984e311e500a6444887705de21fa012c29b005d00262ac85570ab62104026800907ea0fdc407877d029a003400586bb0d42032c0ce833705ae32bc2ab8559009a156c420800907ea203c1fb877d00161a8400686bb07aa0f441f9826f043e0f2c1098019004a00a405987270036017c3cf80e30f8900a600c85590aae156c420807519261c9c2b8801d0f3e2064071822f0f8a20ac2488888804b006402685570ab2156c420800907ea203c1fb877d001a1aec012802780ea15642ab8219042622240bf886b0f8a05a4439402580ea15642ab821f0796086410980b302fe1c9c02f87c4801315642ab855b108201f42f8807d029a01dc13682c70aae156400486a1019a0094314858100a60154014864d0bc216e432386490cc2156c420854d004e1df400681150d760cdc17b84ea8053006402685590aae15341ea83cb08f60ab405f88ee804f00642ac855707aa0f2c10e8213020e035c151812b1032007c3cf40258aae156400486a100fa01dc13682c7029a156c420804d0a9a16dc325847b089a0504078810f0efa066c082400980fa01dc136814d00ea15642ab855b1082087c1ea821d00ba002c00480190efa1aec0cd80cb066e009c014882b0bae1e7c012872700c20b3404581cb0b2a1f1431481770b6e035c083402980ea0f441e5830a804f15642ab855b10820cdc00c807507a20f2c01480270f3e1c9c0e784b9059b01841bb87d6858f01d42ac85570ab62104026821f07aa0f441e5821d076e0ed416b82d10d42206402e800b001200a401380190efa1aec3cf87270336073c3eb8061097101de03e814d009a15642ab854d043e0f541e883c3043a218413788ff055a01dc23d82d7059a0b4435088251032017414d82c680ef01f403a891b029a15642ab855b1082086410986470c9a19242f085b900ee1aec006877d0336041c06b8317910605fc0b687c480ef164c42485590aae156c03b8840829b01342ac8557029a053c3be800b0d4101f603a85590aae156c420804d0a9a203c169833300fa1aec18b891b10c223fc44184e304b217e4314864b055a11ec1fc814f0efa001c35042ad8ab2155c1ea83c3089a0ab4164882489c701d42ac855707a20f2c11182f909710c5e2ab855900fa1aec2ad8841101e0ccc02682d300ea15742a68219042610640878115000e05fc35087c5029e065c0a0844d08f6104432383e70c920bdc3e7414187aa0f0c10e820b028101f62ac85570ab621044078333009a0b4c2ae854d0196067404485950b2e18a42f086630bf613ac12c822300fa106408a82f780ea15642ab855b10820f441e58219042605fc18587c5092220aa03ec5590aae156c420854d033a203c19980cb01121654314866309d2013416985970bc217ec12b862b05ee0ef427183170ed601f441944e390c202dc44d42f7809a15642ab880f05a6156c42083330196067404485970bc217ec12c82230a9a1654314866309d601d41e883cb05ee12e6185882a82830b240a085590aae209402687ab08a615642ab88250aba1eac239803d10c505d63148580810f053c16b805080eb01d41f98175091615642ab855b108215742a6821f0796084c04384e501661c9c2d186bb033a0cdc275865d0cbe15f427180c9009a15642ab821d04261a84007814f05ae045425c45a380ea05d435844e580ea05d42ac855709ca1ac435d44e5803201d41f9848b0ab2155c2ad8841009a1534065819d066e13ac32e865f0afa139465686a089cb156c03a808702ea1574271c00b082501e62ad80788973015400d812b0f3d0c4e2ab85590d76087c1e883cb042602bc3938061060620aa043c55b00ea05d403cc55d082101d610983cb043e02bc03a85570ab21c9c064855b108201341ea83d100f2067419b831307ea0fdc407877d04de002c04386a10032053c16b8cae862715642ab855b108201e419b819d0c0e1c9a05fc2930546206203cc0750ab2155c2ad8841009a1aec05f800d0efa0fdc03c40bf8aae15642ad88410b4a013203cc5590aae0f441e583030b6a20aa03ac5570ab21c9c064848b0ab62104026854d0446139440782d307ea0ccc4418913097209640fe82030326066c0ce85f30bf217d43ec877d0d7619f4314865f000e168c331857d0d4201e403a84e300aa20cc3b5809d062602fa272c5570ab21c9c2ac85570ab6210427285f1833606743be800d0d75139612f848b0ab2155c2ad8841009a153427286bb066e189c1fb877d00161a840a782d70ce2139c34b8819045e20ac030887f0be221ea34bc0c9003a32ba338c04d05ae053c2ac85570ab6210419b80c90cba198c32f86290afa165402a808b003a018440c822f1055189e2ac85570ab6210427286bb066e181e064848b0a9a13ac33186290b2a0222272c25f019205d424585590aae156c420804d0a9a002400686a10efa053c16b83f7122623fc2f8891d09ca121432e84af0cbe08bc2be8819003a) (q (ReplayFast.packedGroup 6 0x204608580f4901f31d429f480d8bfe09da3c8c30d049109e61a98bf707b617fc61f82788c7318e4311417182e21e423fec5fd17fe18d23fbc2f90c691fae1f4811504ce10523f4c2e70fc70944186824c8fb30a2411e47d784da31c20eac5190a1e075429747cf83b614ba0d0c1a109e11f2e017815103ba048a32bc28d0cad1f1602f8ca68f8718f4316465787b616c438a82a50cad1eae5ff82288c1f0b9c307860b0bfe2ffc13a8647044d06262148572821b04340c480f68f3f0a9c3c2479d85ba11fa3cccc6705d11e3e214832a888f146c223477d88f210023bdc2f305cd15ce24385728ccf0d4c3334773847a1dae17682e88a2b096c12545138a2a0f842894769851201d23b3c2a704891d56133824a8e63169c102472784ce0932392c2ed0c6118760d4861c8e470a24176823c8e2b0a343c2470d82d2057a37ac25f04991b6e28d84448d77097c12546b983021ac607d80f68d43136424b46318c620f6a34fc10901ed1a6e08480ea8d2f0a341a98c0a8cfb05ac0af46738cb632942934671821203d2336c28d05e208b2335c18101f1036e07d80da84f3188c13c8639861a18e2334c35304960934152830d0ccf09e463386228cbf30fc2d7465d827203d232bc24b04a208a2328c2c30495193e0b386428c930bcc0b587d08c8f0944152824a8c530bc4314464582d2190e612815e8c8303ec09680f48657121c195463f8ade1a1231dc3ef047918e6152824e8c6f136417984968c6b0a341164631987e0b9a317c24504ea094414482388c57319c13b462998920b9a313c48718b118162e386048c4b0d4c13c462386a60baa30ec3470a31174e0648c6281170cc404540a9819202a20abc55b02ad13ae2a984ea89d3154c27440a78192029a29ec54f0a7914fe2a7853e8a77153c29d404f819a013a273c55309cd0156066805480a30334028408981960222293c5510a4d169e31485a68b8f174c2e3459f8ba6167a2c5c5d30b1515ee2e9857a8b3b18742ce45898c3a16222bcc61d0af117d632f85f48c3719cc30d46198cfa1862310c6450ca1166e322859a8b0f19142c3461f8cae18fa2bbc6570aed184e334863a8c0f199c32745fb8cce18e21edc63507b50ef631583bc8bf318941de45f78c460ef22eec6210779176e30f83bc840b177410240c78bb60812029c0cd00a5030606380c0810f033404345f38ab231aa2f8c1a318d9066e0cd8c5480bb035402e40ad81a202b2055c0d1015512062ae848088ff157423f447d8aba11f2297c5590a5d13d62ad84f48a97155c2a544f38ab613ca278c55b09e1030e06780c28a93155c2a445478aae151a2a2c5570a8914b62ac852c83b30e040ec45d9820a08142ec85b38cbe16ca2f0c51b0a2d177e10283bd18f2177a2eac5d50409175e10285e10bbd16ee02b80308b730b0c12742cd87b6305c31a86310c3a195c309866b059a0baa2dac67d0b75169618683168b470f6c31786690c821162189c55b0aae133c0c083128b2f14cc23c804c86270f6c31a8c170c3a0b1c189400b8ab2155c00545958a3a246a2c1c6450cd91606038800e8aff237c4698315119115c628e80088ad71094608456182ce3282272c4e519522262272c35506a2225a271c55d0ab2013441a84fb0fd9134e211851d181a140c62d863085a715642ab82d3058e1fac27c87e8897f195c32144b9884614cc23d449b84a203ec20c4491884e0d5c13c42d38ab2155c16987e688f7141422ac5610cd5114e1aa831687f3107416843338666134a1dbc21d0432084c1058005116d0ed62828c5d05d50cce0c08c16865f0c5418bc63305d50c4e30982ea85ef237c10e820b0432084c45b87cb18d10b86334864085a720b427d882e85a318dc1ed42cd897e1412163c4ff09fa0022156c2890f09095e1298228843f1e1c27d879883371154229804c82ef042445d414d807600f439a414186ae02fe2138c0a816705bc2ae85591022113c3c7843f1025022e06480610332022a058c49b09520f8a057c2e106fa0f6203ec55508f501e62ac81a5094a13c203ac3e70de900a61de88150181009e0b4816d148500262ac8557043e0f2c1098009015e1c9a005c4890a21002600480750ab2155c1e883cb0432084c185882b0016019403e400b80ea15642ab855b108208641098889004e20ac248807c80130024136800907ce01e2004c009006a01d42ac85570ab6210402682190426009c415832f00520fd41fb880f0efa002c006814d0d421aec06682d700a606742bf86490b26022c031807d82f21f12014c5570ab2009c415855b108201d448d8491117a1f12013c0750ad50026004807d04ce01f4014800900ea15642ab855b108201341e883cb0432084c0bf80b10f8a0fdc3be825f001a009c18586bb00c620aa03ec0290ab2155c2ad8841009a203c1fa807d016301d448d88ad0ab2155c10c8213062d01f602685590aae203c169855b10820ccc004823f07ea095c2fc86290cc600a403a855d0a9a0864109841107ce05fc17b87730f8901de0cd81068053035c00480750ab2155c2ad8841009a0f441e580290d4201f440783f50bee01dc18280ba80fb01d42ac85570ab62104026825f04ce002c03b877d07ee246a014c00900ea15642ab855b1082013410f83d10796084c01480b30e4e01f412f8267061601dc415891b1112) (ReplayFast.packedGroup 6 0x5042584571816610ac46d454d8bd608aa271c0b3085622f203ac29b00e90f0e15e828681670f0c05988e489c3015c016444b85e630f21e1c5590aae0f2c1e182130416112a26fc39b03e2323225fc16b10d5126e62b86130ef911ce3898759011e1f7222cc6bf0e5e024c396444b836e0d84289444980ae0042220c7b7087a1efa0b7c47302dd0d9612785e7054a20f2059c8cd084e234c1a880b3119a050461e82ed05a60a24146823d118d0b4e5fb85ff184e184413982a5188a093a059c8ef028202cc46b82d304160864109821d116d0b4e0a0869c837b1fc4047872082830b4c46681bd187222440a088e4837b0b4c2ae855907960f0c10e821304160a3423988c707de0fac09188dd1872239428e8365037a22441ab88350882087a1dbc35305d10d7e63b85f6862f30540af40e78f7e039c3cb42d387ba15742ab82d3117a11b4189c2c105522322169c2d311b50c06174860b0c222ffc613843b04590b4e46983dd083a0c4c180847917ee187c222828905a60a141a3849a85a70edc27b844d05a50c4e1db830109ee11341698479009a13e420e849a86030edc46b83e50602147446e4301876e002429983cb11ae0f941e883e706020c5c20e855d0ab20c4c49588fb05de209c316844106bd0c4e1db841d07be156c2ab821d0432084c10584cd061a0c4c63443d5801215742ac88730f4d0c5e1db831708e611641db8317009a11e4004851d089211cc1ef85570ab60f54266830d07ce0f9447c86291111112648983e512290c5e1db8317097e13dc20e83dd07960f0c225891308f2137c224444b876e0c5c25f84f7083a0f741e583c307ca245428e844b09bf0a241b18284897f187c607431787aa0c5c1db841d093613e43e1449b87be155c2ad85a509990c5e1ef85570ab60f54266830d083a0f741448285068e0c5a1eac3b707ba0f54144828509ee0f2c1e1836288e7013421e800887ab10742ae855b07aa14cc004851d08b20f9c1f283e911f222cc3168c2317fe037424d822888b3013423c841d0ab6156422c83eb07da23d4456862d18462ffc070822d02ca0bb42594459809a002423c859487ab1074316883f0c7a247422583e50a3a24aa1dbc5570ab20f7c1ee83b70a1e23921dbc3df07ba15642ab83cb0786084c1058c3706c50ed629983b486bf2ffc11642d391b62144169804d07ca11e446b42d391ca21442b888dc858b0a6c14142ad801e101c0084291824600b2145c5250bbd02ce05988c905160a44154c00310b90a462ab855d08e604e41db428b86be233421082d3054a0ab41e58177847a321411c41438a3a2392059c725119a138c1ea83cb07860b140bb82a111920874109812711b60a9c0a180b282ef0f541e182c50e4a0d7c46684e30ee22324144814302ee0aa4431805717ea00ba0bbc55b0ab20874109828b088210f43ca882302460fdc0bb8778851710842ae855b0ab2155c40e881f09b21474491892717ee315c24485ff0bde1334186862e82870a4414584210aba156c2ac854d043a084c23c82a7009a207440f84e109be110c24785250f261eec5fb8c570246038c25f85ef0eee11643b3814303de0e4c42385de8ee315743b888c9185a236a3b8c8c90aba156c2ac88db08f20a9c40e881f100e1234117881a8e4b0b4c46e435f89c60f541e5829f07a20fcc13782d3119a237441c855d0ab6156410e82130ffe200c400883b091e0fdc3c587710f650b4e46684210ab6156446982d3096212bc2bf872485a70f441e583c30426082c2428487064e15fc472835f03720b4a41dc55d0ab21ffc21f88028ff70c54318477191fe1dc2272c3470ab2155c5fd851289c713941a384e3042615642ab820b036e144c47244e58ff6094427282890472233441cc28d118d1fee21088cc89cb302c12883d50796139414f823b05da309c461890689cb138c487825107e6309c11c8611109e23c4126830d120e156c2ac82e511360bb4629890c89c713943fd804d09f213dc1e583c30426082c1b281bd09c513963fd84f70aba15641e583c306be139441a47fb90720fd43fd84f909ee084c10581b909ee0f2c1e1835f10751fee27b83cb0786084c10581b906be1fea41cc8cd07ea13dc2ad855907960f0c1af883906a2234a3e1c7c30895242e303862c91ff038c09148fd80de010a479c16d01bd230e30882e88963156c2ac8485095e0bb446984b1118520ee2ad8559107213ec3f747fb8ab6155c41d82c70ff523be00288c890a3214446d48ed82323282005c213041606dc00548bd8aba155c15d846c91770a2411448a385de18c244ccc3f0b62226244fc7e30455226e17782e491330bbc11588978fc60b92040c0810091220e65285dc90ff104446b487b8bc608aa43bc35105d521ce22787a890d7307c0af4861864a093a429c32504992146472853311bd1f3646f88d70a661f3417b484f921623f412988f082ef00140bb484d84a63252009c0570025080e235854a819b03342fc85f70ada16440298203194d21260aa847e908307dc061483f88f21f0c22444578a62115a335c12d0cd520f62ff8274906f0ea4162483384a20932418c527194a31fa417c18101ed1fae1f4811504ce1fac075824b02b21e72416c1d702a20882415c28d0c5120a608a83e901d5209617784989033060c0af481589b21252409c15908fd)))) (q (q (ReplayFast.packedGroup 6 0x1d84230873489a7113406a80cf0816023c349862f059e1d8422f875a8817113406a80d10d1e18bc167871d08be1c5a1eac3cd042213dc29680cf01a20d7c290872086bf023c1bc87648653033c06880d30d5a023c353421f8aa6067419b835f09d1033622680d5019e031406880d30e9a1a643f887050d6a1fbc2a88379033a0cdc27486610cc61bec31787ed08be1f7c1cc82cf0add013e1e6821109ee14b406a80cf018a03441eb821b01a60b2c2a784d309f21d3434c87f10e0a1ad41cd837909fe0ca40a4814f0296051410f87ed0ede0f544098c830816103423187ef0fb61f7c19b82d5007617e4066856d013a013a194c0d10e0a0f3410884f70a5a1fc41bc81d3019e1d341cd81f101a61ad406a86990a9e03141eb821b0652175c34386650a8212ec3e487ed19060fcc3e687ef08121f6c16a83350bbd1f361e6821109ee14b43f880d30d6a0cdc28e84ea8f9303142eb864d01a61ad406a869907a6085c16b862f0bbe0fcc19b84f30fdd0ca6067874d073607c406986b501aa1a642a783d3042e03140cc8191033a06543b787c70fde1ec439887ed05ae1f2427981a50976131c3f285410fce0ca431f47c987e6103c03e87db0c960cd42b7473187ae086c2058c8289ff0f3410884f70a5a033c06882cb09a613e438287f103a61d341cd81f101aa1a642a783d70436113423f87ed08a2053c16b83d501a61ad406a8699019e1d34062821b041204f409f803509f61f1c079876f0332031e029856d018d13ee0c887310181134e06780d109fe13ec26944f9819e034427c84b189621d4a3e1c3150ef51eee08f81428523086c10880d101aa0a421bfc24b049e094418685a48193032451282f1160d032617782f3143901b606580c904560dfc03647b38a8e06242a541a5834a129c27a42fd85fa0bfc0a147a9831a14da3d3c6e302da0f6c3d2c43909311e8e14282d9050d1e6e04981608f2f0bbc350479585360a020eac42d03a91e4e17882e88f171074316478988560a1a3bcc3d7079a0a7c06a80d1005d1dde24284d48ee3150c236475981aa034c008472f883a20fa1dac42307691cb617788868e4b035406780428e27035406786bf857a010a34ecca70b22172a321c1d30a4d18ee0e581cf0c8500fe16f803e833f068c0cf80f682530d541754125824a083c094462f829e0b5c03e45cf833a0cdc04485cf00a5187e01c81ed018117ae0ce84e68b9b0d54174411f867e0ce4126411d823a047c0a045a585ce165e623822a86270af414142e382aa0c4c171824a875b10ac160828286ff162c2f641fb85ba11f20a9c0ed0d3603dc0f9819f0011030e0fd83ad018501761bf852c807f054c01f805c83f307e410145958a261464243852e8aff11b423ac4750ae30554641455d87de18ec1428239067e0e7c1bd82db0285156e125824f06770e7419d45598a3a1262240c8830a4d0b8e17184808aaf04242724537827203e229ac3830285139607581d701d9138e1d4854884070ea4101449d84a608aa19dc33b015d097614c825d028511be174845d8b1618521ecc0d501a6042400743bb988e0ba2189c2dd08c6055424042c785c611f2154c3a5028509d62a184cc84430a3413a421d80ae16ec01781dd1915086621682848427131c0d0420d87660ee41dd84fb03ce20c20abc1a702ad065e0cb848f09cd082e1d381f50996151a103c40707c5070622e847e837f320c23f81b98a5a10a40c3c5730a5d05f624e81db07c610a42964009801220b2057c009015d05ee0048c7c82df0024643414380120f620a0c0090441036e0df8207038102ce0be820d02f50136046844880170c5412240098012139400480b311a6002c026857f11920bac3088c27083a236c60282c105510136004804d090e2374469820b0426086410e84e311b610741ed8c3f05d20bcc437404d816600242168c3a801702cc004842d00150026059816f07c2002445e83130fa9002646d88e5083e0b441ed8c4f187e050c0c38009009a156c2ac8479087e06e417684b302ca05bc24288e5028215742ad87cd11ae229c06d84128373061c0268009087e11e4109820b02de050c0dc848511a623942ab821d0f9a048c1748789068e0b1a199c347054a0a1a0a1c8dd030e050c004418791ca107c31988d302de214424288e5030e147447584f909f6107c2ad855705d60c34199418788de239446d85370a6a084c1058851037215742ac821d0fea114422787a30fc204f409f80f1006a01043a9818d0ab2156c3fc84bb0f92064c0c380c10b4e173224ac90b0929134e0de87648963024438543d58f461e9427c87a0858f155c16384fb0f350f4624c82e9079730fc329419b8cbe0ba20b7c16f03350bde20f8c18833715c40a083e282df239417b819b0a3a13e4026816f08f205042ae855b0ab20f441e588dd11ae12bc208822f0605066e47282f7058e15742ac8213041600240cd845103721fd20cdc44d001221440a0855d0ab6156410e820b07aa04f43d48479033621fa1eac44d00120f54428419b8aae156c266844d043a0864109820b027a22dc0cd8005048e23221eac8e505ee0b1c20f81410aba156c2ac85570426082c267818103721e8c3fa80f308f2104c60b88e88337066c1ea42f791ca0bdc23784d285ef113447281410962214446f82f70b2e1a7446b44b191ba) (ReplayFast.packedGroup 6 0x1d7c1c9853d0d0a15bc1af8397894a14ba03cc0cf01a2023c0e082cb01aa1a4c16b81c707a6085c062807909e606841af87650a260fcc245892d0a4e19d433b86fb0ade14e431741c187a60f1410b8209098a13cc3d981a081e7033404780cf009e03440e081e303c2079c39a873f059603cc1cb840d042e08240c7440d8a8623821cbc21b041204f21bac3d70436118423f41c1819a023c09880d5019e1a4c02780c501a208441eb83cd04360dd40a2814f0e6a1d840e0847f069e113423184610eae1d6c165859505aa0e5c296853f06be18fa1bac0cd011e04c406a80cf0d26071c194804f07a603142eb85cb040a19e42c8817506921d5c206873b06ea1d8c0ab848b094a0d7c209c5270ec90dd6066808f019e103439d832901aa1a4c0628131038e172c2c8820502ea0d243ab834f0ec2175c33c8211079a0dd429784ad08161d72206c0c5019a023c09881c70b9616443e28328881701846534375819a071c047804f019e0344108821b06be1d94293848f087e1cec47f8458869f0f5c10d840d19050d2616a8203994e079604e80548263033c2aa85530ec21cc43b140cd8652035406780c501a208441e686d30d1e079406687210a5e04c425284a30de61c640e1819500c60cc442281c50dbe1cc438e814f0d3907160a5869c82630f3410880d1019a1c84296852f090e033c36981e506520f5c10d871f033a0cdc0e28c830e3a0d24283813103861bcc25583e28263034406a868f05ae053c19b819d0aa6122c06786d3078a031410485d70baa081433285b502ea13ac2f583f709761b7c2a58375026200e401d86ed04061c5a098c44d019e034436980c509f604c437c834f0dd90dd606880d50d1e033c36980b700a50d3e10b821b01e6189c08b434981a2086c1eb80cd0e420ca438f819d066e0714641871d079a0844296852f090e146421482b191b211e446a41c581a21c7c2a983cd042214b4297848b019e1b4c0f280d50d1e03141eb821b07e606241f284eb08fe199438e814f0bae07140e186e50de623fc2094133878a082428385a10f65033606780d10da6079406a868f06520f5c28d81c9019a1c7c0ce83370692144c1a783f3026605240a2814f0dca1bb438e8461102504ce28d8513066e06742a880d101aa1a3c06786d3078a031410485d70baa1994304864d0b6a13a425d854b089a102c62f871d08be118438b86ed073200ec158800502650d3e28d819d066e0d24289855101a2035434783c5018a0f5c10d820919061c740a782d70bae08143328175102e0d3c2748c5f097611342a5434f8a36144c068821b07ae320c38e83f50e2219e433280d50d1e0b5c19b819d0aa2033c369804f018a10f42188473069e149c1de848d091e02dc1688087194e162c615434f866e0f4c1e280d107ae0f34104852306ea17ac38c84bb045e152c14f826f05761e221a4c55101a2035434780cf0da6013c1e280c507ae086c10483490a8e0b2c1cd834f07e6320c38e814f08f2203a1a7c0cf01a21b4c1cd855101aa1a3c062834f0e3a053c16b85d70bbe199429184ea869f033c06886d30736154406a868f018a0f5c10d847f089a14fc34086850d0e31dc2eb84eb028a148c376856f08c60b3c38b43498aa2034406a868f009e033c06283d709760d241f984e90cb2199433d85d7029205140a786e50dda1c744098461089a14ec16543498976013c2a880d101aa1a3c06283d70436320c48f871d029e0fdc21f85d70dbe1b9433284e7032e122c2f886f2819b07242a8851b019e034436981e501aa1a3c194804f07a6085c06283d70436033428982cb0402320c27984f5123e1c7425d848b08f2053c29d867f0d0e32942eb8527032a0dd437984a70e31080606a80d30eb2103c00741858e62102400b40cd8a360f4c1e28217041203342a5854709e210a42438516819b033c0698184809f0f14067820901a613dc0278547019a061626284c30105033602783cd042213dc29680cf01a203340c28095012613f436c418589ee0f1410485470976152406a80d1096206141a4820101221a2c16b82cf0e0e117c37f4349835a0cdc0ce83cd042213dc29683d50aa20d3c1a480d5018a03441eb821b043e15bc1f986631906139c28f85df072a0244345814f0e0d0e5606a80cf0d22053c3a74185879a084427b852d07aa06b41e282090a92151c25d8395030912c606780d10ea2024438443d5819e0344258439581aa0344100809103da1a2c37582d708c21c1a100c0d5019e1a4416b82cf0e9e117c3a341ad819e034406986a501221aa20c2c1fd04020d3c1a480c5066e15bc3318184819b13dc1e28209009e151c25d83cd042214b406a80cf018a0f5c10d80d3019a320c26981ad0e9a1a643f886b50fde1fb42a881d3033a0cdc0a783950b9224842eb80b50363021c04e8ca6835b035406780c5035a06c4194808f0ec61d9434983d50ec1134e06a80c501a2034c38287210e3e1a3c353871d035a06c41eac551033a0cdc0a785d7072b19940c2c51d09cd033627b83c50412013c2a384bb0a920f34108852d019e03441f980cd036606b40d883d5030a1c7c0478762830b0ca425d80d5018a03442a9819d066e13a432c86610cca324437d85d709a6087c27c808f07320e5434787170e3606140a2846b09961ba227cc44d01aa033c349862f028a)) (q (ReplayFast.packedGroup 6 0x10f421f874508b200ec3a480610e6e065424f83490032159c3a14061819e0354348806100f3006402a406184220f5c1e6821b02560a8c1f480e3045e105201dc0cf01a21b1c108821b00c2124c0548737003204ac06b80e30e5206640834039819e03443638211079a190c3a9852f094612943a48737032a102a014c01b035a035406780c501a208441e6809107221a2c01482cb0a9e00e438382d700f214b42978595091610b401d84b10946129438086ef06da0cc403185dd10fa185c1a982fa8077034400d809100721c1c1c880cf00520b2c2a783cd042201e4297848b0a5a165421681ad033a0cdc1ee808b00760ac2045c4d701aa0344345870705ae03141eb83cd07e6104427586630ade0dbc1b686fd17fa1c0203cc03b01aa034400d80910d1600e438382d7029e033c01482cb0a9e01e41c881ad009e03141ea851306e2249423c891f040212c40ce83370bbe15bc292866309d500ee06a80d10036024434580390e0e0b5c0a780cf00520b2c2a78079072206b402783d3042e031410883cd089a14fc34186850df601f41f980470a5a0f541b8856f066e12c401d84f4808f08441e684290b2900ee245867f194a1a1406280d106e2149c2b781cd06621bbc25387008073033c06880290596153c03c80d5003602441c881ad009e0f5c10d80d308fe320c22683f3014214fc1ea86810d0a1a1c1b88c7700720614258403981aa034434580c5033a0cdc275856f0a4a0b3c2eb86ff028a118c375402980f20354068801b01221a2c1c8804f07a6085c06780c507ae086c014870708fe320c1ba845f08b6028437586ff008e027c1ea814500720b3c43485510a86062443384f110ca12c426d84dd051500a600d80cf01a600a4045803b0961022e06a80d101221a2c37582d70aaa0e440d680c5066e022c2ed88050c3d022e0688211079a0dc438580b70a5900a603c801b01220f1406882090052152c2a484bb011612c405a83710e1602de283809e816b006c0d68337033a035406880910d160b5c0a7855500f20e440628211079a086c10f85df0ade0fdc33186dd09ce122c29783d503a2073447f86ee8117033c069803b8382031c041402981aa0344048868b05ae15541c881ad018a119c23586ff0076027c04584b1018e1c0c196802881170cdc045409f81a208441e6837106da1c2c38080b10a5d022e06a80d10d160b5c0a78555018a0ef42e4805280f30354068801b01221a2c0d680cf03fe07c405a81ed03d20b2c37586f706ea070438384b105ae173a00dc0cf01a2006c3a6809f0fda01e40f881ed05960dd43d0407981a2006c38280cf0e9a0f5c10d809f0fda11fc64180a1037a074c1bc844d01a61ad403c87ef066e067404580d50d32013c06280b705960e6c29f86850d0e15bc2eb82cf028a1f7c23187a0816f0f5c10d847f01aa1a64067874d018a0dd422f87a10fbe05141cc82cf0bbd028e33984ea814308441e681b8813f034c00d86b500f21fbc19b819d0116034438280d50d32033c3a680c5029e0b5c05b80a1013e028c48b40b781a61ad406a8699019e1d3405a85ce814302dc16b814f0bbe08140508817194d02de0a780b9016e08140ba8817036101e6045801b01a61ad4068870501aa1a64067874d009e0f4c10b80c504220f340bf8079033206440ca876f0f8e1ec439881c10fda0b2c16b839b019a14bc2788157037a12ec3ed8379066a137a066c0d30d6a034438280cf0e9a031424584a7094a1f940de837706621202045c01b019e1d3402780d104220f5c1e6821b0aaa153c2a8884b0fda0b2c0de8507030e320a03cc01b038a05fc03c80d30d6a034438280d50d32033c3a6804f07a6085c0628211079a086c1028c7f0b9605d440b80f3194a16cc3ed81310ede022c3f280cd0a5e13d40de83f30812041c3f680d705ae10fc02a8787003204aa098c01b038a05fc03c804f02610716067874d01a207c40f482cb03821f1a0bfc0d100361c14067874d04220f340e581d30f620e5c0de413181a61ad4068870501aa1a64067874d07a603141028c7f102e329407987db02ae03343f28331081503ce40b8175066a0d22066c48b094606f41bc852680f3035434c814b029e1dbc39887ec8037013c06a80cf018a034419480cd011e071c349801b075e0ee41d98331065a0cd419b875d0ebe1d5c3b18079018e0b2c07981310bae052c0a7872b069e1d82098c3d3019e06640ca872b0e76129c0ab40f387a6085c06786870cf214f425d84f10916128c20940c787a60f1410b8209098613cc3d984f080f3033c06881e103ce1cfc0e082ca8037033c066808f01aa1a4c0e38329009e085c06280d1042201e4395814b033203cc16580c70ec2155416b813103c21cfc0e0876307ee006c48b805500be15f439d8c770b6613ac03b848b029b035c0bf401b8332052c06780d10422086c00c801b013a1164653812b0b26035c2348076826306640a58205038a05d40f240c781aa033c34980c507ae086c23f845f06ea1d6c0238735059e05340f18843018d03ce194819901aa033c04786930296071c06283d70436153c0f381c50bae081404e868702ea01541d882d70a7e1d84226847e80f3033c066808f01aa1a4c194804f018a034410883cd026203cc0fe8191033a065439f87630e761cc43b082d703820b2c03c84bb098e) (q (ReplayFast.packedGroup 6 0xa4068801b003a025406a80cf01261a2400b86d505ae053c2aa80d30d46013c1e9821704220f5c1e6801f0a5e1b641b881c900760b2c28981e7124a10f422784790d961b3448f803d06620cb419a83370d9e1b4436486d7045e13c420184c1053e09f41f1403d819e034c06886a307a603142ed85df0cf606440ce853d0d8a1b5c25d81a08077034400d801d012a033c04983cd042214bc36c83710052035434480170daa0b5c0a78555078a03141eb82090a96152401c84890a2e17e4216856d087a1b2c03c82a08073034406780d30d460cb419b86d1018e1b5a00fc02901a2006c00e809501aa033c0498689002e1b5416b814f0aaa034c351804f018a122c00f86d906e2072429386770ade0cc419683370d9e1b4436b84a7018e1b0c16581950419007e245802901a2006c00e809501aa033c0498689002e1b5416b855501a61a8c062801f094a12b436b86cf033a0cdc1b685f718ee13ac1f982b0803f0f34108852d0052034400d801d012a035406780930d12005c36a814f0aaa034c351804f018a0f5c10d82090d86070c0ca8039059616540f3842d040a175c0ba86870a7e1144360813f006a021c00c82a1024e1b2c00f84588073034406786c3079a0844296848701aa1a2416b80d30d460f1406282090a96141c25d83e30162128436786d706da018c10f8479110900a600d801d012a0344067809301a61a8c1e28211079a08241c5838f069a0d2c36882cb0052152c2a484cb09922414362842d07c6145c29784a909561b3c361806302ba21c2014c0d1003600740498095019e08441e680290392070c36c86c30a5e12ac0be4029803a006c04a8093019e03441c782cb071a1b3423586c103c6113406986a307161b4406386d7033a035434480170daa0b5c0a7804f018a317c1fa86c9048e028c105890301f2001445f4017803600740498095019e03441eb821b08fe005c1c7838d0596117c36640178036007404a8093007200a406780d107ae086c23f8c8301421b640e483710aa20fcc06a80d3009e03142b785f70cee16dc2fa852700761b2412c8223007a1b5c3988016807b122c06780d107a60f34246830b0d9d00ee24580cf01a20f5c10d847f1906028436c83f301aa1a2410b821100760d3c36b86bd091e052c03b814d0d8500e606780d301a21a8c19a83370d9200ec36b4029803a033c00d8095012603441eb821b08fe320c05086d90392154422680d50d12034c351804f018a0ec416782d50d9a1b24045846300760b2c36086d703ce05140ce880e803b006c02780d5019e0314068821107ae0f3410d81ad00521b1c34880a9007212c40ce801d07620b5c167874f0e8e11fc0458463037e1134165873307aa07bc0a281d3101d007600d81ad007212c419b819d0152033c06880290d8e0dcc06a8691009e03141eb821b003a0b2c1c7856f077a1a1401e847f089a14fc0ff809e807b006c0d6803909620cdc06280cf01a200a4363837301520074165838f0171007600d81ad007212c419b819d0152033c06880290d8e0dcc06a8691018a0f5c10d8061077a007423f80b4803b02a400d81ad007212c419b80cf01a200a43638373018a01841de89210b9215bc331819d01aa1a441eb821b016e1d1c0668c8306ea0fcc050873309d60f540a2803d091a0d240288749003a1d0a066c0cf005202a400d81ad007212c419b80d10d8e0dcc062806101730ef40ce80d5016a1a4205bc0a9003606b401c84b1066e033c06880290d8e0dcc0628061077a067406a8691011602d61ca809f924217241014061803600e425880cf01a200a43638373035a013c1e28211079a086c104838b069a0d2c1c6874b0e8e022c3a78061013e119405a80a30a5a151c48f83d5087e13241fb845907c61ca407281228147150c05140b5819e091c15d874307ea2422051c3d3078a0c9a04fc337019e034436383c504220f34104854b0a9212ec2648905085a145c1f1852f0956122c25487370bd61d2402f8ca280c300a4067801b071a1d1c045839507161d2c0d6803909620cdc0ce80d50d22034436383c504220f5c1e6820907e601842a5854909761324274866301e61d0c1238837085a1684297851680c30fcc0148395019e1d3c00d81ad007212c419b819d01a21b1c1b980d50d22013c22680a10c5e0f5432581d302ea028c246848f087a10fc3a487370e8a018422c408b87ae086c22f847e807302a4067802900360344045809f00720e2c1c7874b018e0b2a054c0cf0052013c068821107ae0f3410d85550a9e1544425874f05961d4c64181330a5d027e067802901a21b1c00d81ad07a6085c198832d066a1d243a58743018e0b2c01d8395003a027c27984f5034a131c25187370e7a0f540e6805f032a07ac2e9409f80760e54067874f01160354348821b04120fcc2078729033201542be81750b66192c082807d01e21134228813d0e65007606780d50d22034436383d7079a006400e85670e8900ee1eb821b0075022e06780d50d220f5c10d82d705aa1d3c3a1803b8812320a01cc01b019e034401486c706e6035434881ad018a0f5c10d856f0bba0ef433b85b718c2172449080390e9e320c39884090e521d0c0a58199069100e600d80cf01a200a4363837301aa1a440d6804f07a6085c10883d7079a11dc0a78039091614bc27a83d507e6) (ReplayFast.packedGroup 6 0x10844dc41c38a3a140a0dfc3df04b906f60df81bd038507a61ef83dd050a145c14e87ce804f07a401342fb91da00ca0a6c29702990b9620e828d0f3d0aa614387a305510b760c684d085ab0604167c10f01ed01e61ee8079133e16c4150c41d07b505561238155054109d613a897902ce274a150c24708320b74231847e83fb037c0abc3170b5905560aa8418804f009c0ab899103fa217c4f983dd039227344f48169026206fc20e89f083fb07f443283dd039227b40988105083a27ea109cc4f0b8e084a0fec99104460fc40fe83dd054217b42f485b1020a313c31087a710aa04c416742a187ba08b4150828902da0a0c15d8105059f10744bb420d8c6a0a342f6820d0d6d0b2e17489cb06a6260a15ac16904250ac6186872685430f74116822b051209441428283068e0aec15988990b5e194c06f849701f6135c07a88490831055e0ab89ba853f094c145c3bb0455055e0ab89c0841b171c106415783fa088c0ab83f084fb25b44e7879304a6165a0abc9b7004e26441ee827502ae043c07b818102be17140e8c5b1187e032e11680cb05d1055e4b6817503a210740ab831513a2069c4ea427582d205b44b6425d8a86133a12dc35304ed09662d785c50427083406f403b82d20b9c01d860b18462ffc07084430459083607d882f02bd074631482e703a2182a105c4210bc619b20ffc10f002905d61ed85b102e9069e1ef818d0a86027c07b84cf063a10140d384f482eb0f740ba844a83cf150c091402783d2009a0bec41d137d009e013817d03fe082c0f3820d0426088620e81e2843f05fc1264213839227aa106c213041a07244f681c9037e05a44e54213800a278a106c425000a277a105c99f133626642128c3d06a625fa0ffc02703fe082c4f889f312e610740b681be841726fc20e810483ff266c0ff810482eb0d1c0ba41ff883a267a0bec1ff02f9081626b849683ff26ac0ff810484070dec1c1828483ff10744d64027804e07a60f480e513e507a617782f912e5009e01381fc83630d4c3c9417d839226a2013c1e907ba009c0be82bb050e0a0c2ad886505f221520bec9e505de2782013c1e9036205f4013830d136e0aec127413382d22062013c1ff07ba081409983dd004e080c4f2402787ba0b9c305861517fe171c116828905060aec0138819139108164f389f504070aec1438283068e0a2462482e483ff0f7442d8131134d07a60d8817d03d200140ff4201856a0a5c14141ff935e0bbc4d541e9800a07a20fec1c9137107be19982e483d326c44d789ab062a0b9c3058c3f1846181c3d38968836326840d881e905de266a0f1c3db0b6205fc0f141e983d2265c42c83dd026107ae2ad828683d307244cc41d58bda078a0bfc30d0c6105f60be817f04460fc40ea89ba83cf07244f441d581ca07520f2c4210d2d07560e481d483c720cc11541d593be099c42941d386120f1c18341d182da308c30386e3088620920e6c3650c69072e3cc82768393108414687ae838b06fc0e081c3845a17b42f48c4f0c421e9407041c1887610dc07081b9093106fe61382d10f5e18846278499088603820dec43b086e038441281b98c4216b20d8c005131d06b640685e6834b0d442138c3c82ff05fc4dd41a185761d520ccc0fd04a615320cbc41f13ed061e24b8185861a060426b84d082ff05f40c2854302460d1c0bf83dd05d2182c5ff822d05120a0c15d89b6830b05f4083810502ff0bbc4f282bb10c105f600289a482eb3134142412387be0f74091828482bb060429884d482af107c4eb414f83660d54619414d853a050a0a5c363002d05161e58496827b06cc1aa8c408267217c4f08131857604ae125824f05060cec1434123853a0752083c41f138904161ee80cc81e70a0c1438289068e312a072c2ef05e225e2066cc3d0f5e032e1a382890509031e03586e30136046401940c5883a168a01ec0cb007902e620e849a816f108438a407d870601f205ac25b04b902c62ae828280ab0b6402a40a9885231ba051c4210441011e19b8046814310a43b8409f89123192045c48904e9021e19e821280fb0c0c1e782a280f308b414482850c6a266203bc00307de2642031c0031321018606f816902ce25e202ac3c9079e0b6c11c823707d60c12028c369077e0d9a027c18d01f1011e0ce84e8807b0cdc0ce86e6807705a42b282e6807318b43038498805309bc008401f85821e2200bc017111d007601b885680370dc427e835880330f942768410802f0f4c10b80d5019e03140688211079a034c027801b003a025404986a30d12005c36a8555029e0b5c014801f089a0064165804703ce14b429f86d90cfe1a0c33d83710392329437d85db0a4e01f419b848b07e613d436b4019803e113401480d10036007404a80d5019e024c34480170daa0b5c2aa80c504220f3401c80190c5e192c2b7837106da1b64367852d0a5e141c05840198036007404a80930072007c01480d101aa033c34480170daa0b5c2aa804f07a6085c0628211079a0fcc00c84bb0a8614b436c8371039210fc2ee85f708b2329463b8527091613d436b83f7032e1af42f886c280330fcc01c80d101aa033c34482d7029e155406986a307a6085c27986d7033a0fd436480d101aa033c34480d30d4603141eb83cd0112164c2c8856d0bee01541b7836d00321b2c2b386ce803f))))) (q (q (q (ReplayFast.packedGroup 6 0x18840d48275868e07762f0849883b3024c03541b9854a115a03cc01b15c6006c59f81b907ca01e400d816700862d5c168886b189e060406f80fb01fa03dc58f4079805e009e11f8003004d00be11f8003005e01e401d41b9847e046400d8a2e800f000c00341a396ba069c58f41198536000c01d40e985e61e9a026c16704b1010e20e8b58803701341788271069a0a94074804304a608ac14585e50bda17a42d880030bde162c2e3862107b60914005830d061e0c4408c811702d601ac034816102be20940c880890126006c30d858e82330b044d9816b00d605840af8501012606044c5809f1319010e074804d069a0bc402183e9000605d408c8197883a2e1208cc3e9058226f2074c04d069a0a94178804307da03a4129822b051617945ff8003000a17bc00580c706aa04643c58b8c82330b044d789ff034e2802074c04d069a0bc402183ed07d20f7400189f905820d3c5f8404d87ba01341418289050e000c02183ed07d2065c02d825307da25e40d18a6301721cbc07d811901d2076427041a387da001451581090cb9065e02d8a60809b0a940018043009a094c0cb82ef000a08ac2f28bff0bde002c0d182c10f1628e20d1c96912f6063434f4197854a0fb44bc82c114c6031405c812d01f603d40028a2a809b000c02183ed07d20f74530888112ea0bbc16082bf14be10741ed8c3d0b620d1c1428289029a089c128804c826f107453140c787da2a5a021c23f0006010a04dc355083e30f2021c03b005e0f74021802700f2026c143834d026e0d1c14482290bd216c430883db05d60c541a38289045217a430882eb061a0f9420f841d14be05bc07e80c706ba2e420b7c2290bca184c1be876c826f094402b88fd0891026e03c82bf054a0a2404d82290bca2ffc2f7824500160c34002862d018f0f7c20e8291171e031c5944117883a2d22083c41d176d037617781690379010e01d802f004e0a241ee805700f20374143872500860e8c0a6804d04a208a41a68bff0f16288a06ec07905120a9415f809b000a08a42f285b10bde0914005830d07b610741ef88af15ba2c64063c14d09de0b7204dc2bf04a21d64026814c80f3015c1f28297053a0f7416082870e4a01141ba8571027204dc0a6836308da01340468509067e0d1400784b30346045a02dc2ef01e500ee017803387ba0dc2018c2ef007500be4db8007804e001c01783eb13b6009c003802f0512266c01882570bda313c2e389cd0066059c4b9403381be057c07d80fd030203dc4d2403187ca27ba017c297051200bc1f58033136a0f9402d80310bda171c00289b312d60bc40b386b702be1ae44d2405b87be0f744b3862905e20c3418a80791346150c04584a10a1d00ce1f589b507ca00c42d8810707b500c612b8331045900be144827b068e0fac018802f136a0f941a6897504ae17a45ff86110f160bac4bb831506d225ea018c967069a2652017c3eb0062271c017896e80630f941a6897512fa0c1c12b402f82ce26144ee802b83660bda003c9bb07ba0a141a3802707d60f940638007011a26d41ee8285068e00ac01781190066026c4b582f10f26059c22e806a805f0d1c01780fb002a094414582f112d500be06e85ab0b5e308c30985b1187e18b43c9897504a6095c2198400805725b4178827c800f009c1f283eb07ba0a141a38283018e00ac16f80d5073e016c0b7814300660d6c08c8007037100ae018802f03ba00aa003c0d307ba0a0c142839f068e009c1f282df000e05bc0a1803306b604640cb807101ee041c61e82f112ea03f44b4405b868e031c1cf805b02de09bc0198759002a04640a180fb06b6065c0dcc9c712de27740b3838c832f03742d78c23187e1e4c18e897c818f259c4ca899d00ef0bc414f405b80b60b6c008406f8366107c166406182d601a2013c3dd00de01844cb89e512e2009c4ec829b018e2782030c07701660f744cd8275071e0b1414d8285073e0a444e6805505920184176823704d6050c0b7835b0066065c476406193e60f74162805507ce27bc14d8285073e0bec1198203060a0d041b1808d0672022c00a89f501f61a840dc806085f708dc3db826b038205bc17d438f80ee009c4ed42ad8366107c610407787ba01bc03b8275004e0ab44b78979058a0a6c02a8285068e0e3c11b82ed07210e3e1cf829b10aa09ac0a1816f06b600cc1c7897c87230ba461e83d10c1610e42af42ad80de009c03b83dd055a0a6c06389c0871f04641c6c41f19410ab64da806f87ba015c1b8835f055a034c037808d00860afc0a6437180ae0a141b8821c80ef009c03b8994835b0a340d6866c87171084168438185e208aa1bec43508010dee210866686ef015c3e585ba86eb0f741d183a1009215c42364371870200ba1b7c355084630f21b6c41d16cd0da61f280a187ba150c23a80a086cf0f7c1ee82850a1e0a2436d436581f619721afc29b07e1031e1798285068e0ba43058585184605b4063434f883a03321a6c2f101e70f74079434b86a6112a1a4c2f30c610cd61798353084230f2199cbff04ad0cc617889748057322c0158381050900b601680310712322a0aac755021e03d407b808702a90cb62d88c3f06531fa4115431d883e18b218bc28705060e741be83628617099c00a4309833e0502183c41f0bc500e628e841f0071072e1a981ca84bb) (ReplayFast.packedGroup 6 0xce01980ab08420a3406383db0b621fdc1f483db0b62095c50840c7818e00ca074c2ef039100ce535803301d2037450782f9039103a600380dd158100ce0558067006502ae0038a8e80cf1084146884c8067001c03380330416281a033cac707ca2b0a00dc3e516e9001e00d8b450036019c00383ef16a9001e003801b15d1019e07480ab0036019c1298a3505f205ac11585ed0b1630ac5484067800e006c03340ab8036001c57483ed16fd019e57483e916f5008e53a83ed159d001e00d8b4501d2035c00d800700ce122c0b48a3501662a4404e8005164a01342bc81250236008c65086e1086e02ac0ef878280cf019c074801b16fe0fac5aa8a350526046c0b38c9d04ad019e07480d70036001c081848b02d22dec03383e7024a074c0598a3502360be43c0410380362dfc1f28b7a81d3001c00d895080cf2dec1f38b5480672b2c1f28ace803700cc033801b07de2b82019c01b00662cfa033c01b145a001c00d8033167e0fac4a58b4b02da0bcc0338c2b0b12014a033c01b1511014e32985af01d100ce00d805307d20f9451682f1169600cc570405380360f740b78a2d05e22d1c129822b0bca179c2f685e90bde184c2bb858b0c22000c0028197061e2a2404e8c2b00ce1e4c0ca834701120a142c982890ada11a401180210292014c16b840101b2040a0cbc1ef048905be00d80071295048e160811680ef046c371405b85261eba00dc07707ce0f941f4801b000e250c5778ae30526016c177822d000616c44c883db058203ce20e8aec815b01c407b407d86aa06cc20f8455038501de00d8077038201f41f683ef145e00145ad816b05e602b45458c2b0136161c2c48b5f184e194c02186a1034502b6003894c80fb01dc00d807d14322b8c1f580b3000a0fac577816b05e62b64001899114d630ac0f485870b8a30d40af812315d901f600d8007128501de056822300ee0fb40e9807d0142094c1118007047e0f7414982570bd216c430883db05ba0ba2050c2f1014101f603b83ed00fa03cc001807d170e28dc4de8175014b0b040cb407d85e20bbc530407784460fc400d80ad15d6094c003829304ae17a42d8861107b6107c50c848b044609c411f83dd05e218a43c98311068e0a143d1807d05460dac1e38387071209bc387880b013a029403b8526815b006c0568253000e0a2c1f6893902de0bc4604878a8517006c05682530446001c11f83dd03a60a7c11585b105160f6c16ec347050a1e8c15183c7070e09bc405843908621e34404815919050a7e17882ef127d05be003894712720d341608003126102b6003816f12c6016c177893d02ea000c20e80ac83832bac1f78b5682df0fb41f28944815b258416089348037006c06b800702de15e40e083eb016608d4092829f03d20bcc4ab809d023600ac01186e119422e4c21b80ab015a14ac3c1429f846a000c49d896b1476046c3228ca1000a060420e8a270a6e28e20e0c005000e006c0b781c102ce000c61f85b10b12035c14f848b05e61f0c05981d3185601ac1748959129224cc4a68091009e0d340208738853f0b744ab83e5053d0b760b38c2b05e226d458f811b0c9e32840c0853700850a7e4a9894d052f094c1c041c1987e16c449d8a2f038228ec17787b883830f9451b829304ad05be00385af02de0fac1f382350382038406f80fd0236254a11ac16902ce28ea0b7c005000e05bc0b381c082df0f6c003893b144e28bc12c816914760f9451b800304a60a4c20e896b02de0d9451c41e9987e0f7417482e7068e0a1411a823103cf09043da41c585de12720e0c5af04b203840dcc11b1291006e06b800700360fac0598a0702ce04944a08a9702360bcc6508781038208d43bf40778cde18641ac401b81ae001c00d83e50166074c0dc8a8b02ce035c1788941024a01da0dcc01b07ca285406e8a0a81430bbc51d407782361e0200dc3dd00360a141a380a1152601dc54540a187ba006c1418007142224dc505811b05261cbc50980030582259200dc0070512281c0b38a9312822a2c17882530236327a003c00707d60fbc1f3801a8133026401dc59d0b89009e19f83430891006e001823f06be00ea003c00700362d52003c003000e006c0138005139a2ccc08480f700ae1602003c003004e001c1f480a08247060429b40a180362dec4dd8253152228d45bd83dd05f205ac115802b0bd22ffc5c186210f161a845be8b8104020b040504007800e006c5bf4027800e009a08ccc4f0185025617c803382da0712017c2f90389001e04a802f00362d541f6801b000e00cc14482570b620a845be40c382ce037a04ac3e500362dea003c23f000d00be1f6802e80f3107c3e9401b80f20fbc1f683e900360f7404a804307b618b462b8c3f0c7a0b840618a41173e2e8454e8b9d08f20bcc22585cd068e2e8c14381b906cd030e021862d0c0e0f6c61f83df07ba28bc5ad82f302d6112c3e18c1b0c6221ac24c8497068e06a418681810a36147426b851709a22f2a04ac07907de006c59f807907de0fb40e983e9003628bc5ad82f302d62a2c04d8095188205841a385c516be079c61f87c316b902561ef83dd03522d5c5af8095068e0ba41e8860b0a36181c28886a10a862d7204ac1a907be0f74143828503d2048c28b82c10f7a030c2f981df012a024c3674079847e046403c802684fb)) (q (ReplayFast.packedGroup 6 0x11e055822306660d341a2821f008e0acc15d858b0b8e194c1b5836907da0fa423e837105e205ac412816100d6024c3c9860b17fe08b4221843d01cd0dc61068b8c86d70d142e38c4f0b160bc40b3830181c20584035809306010da61a682bb041a2bb2199c0ab06d20dac09d83e907da2df45928b7f16f61074199816b054a21ac33580c486d70f7411181c515d22df420e810316490d661ac804e86d302ac16b8367800226ea055ca3306ce0fa45b88b6f043e194c1a285c705e20834055816b0cfa1e5c09e84970302135c5bc8b73037e2dda055c0ab06cf2dbc1b38b2305f62b9a1b3c2f106fe00040f7c1f503de0b0c12e400d831a0c94006885286cb0bac62382288517000414540e584420004072435f917204c459d4359831a0c9442982b91082003607b800d01050d161788244868300044b5412f825e031219ac24f054a02da199c3dd07b204aa198c6470ef9028e3fe80a2856b313c2e382b4865b1094168432985f228d212cc25914fd0c76611878a863310840f741e9884207a2188c4210cad0bd65ec83e517a9095612a82f50455040e0b381028607059c181430787ba0712181c41d02050bde1a9842505ed026604c816285f7087c02642ab884a0aac60342f785c230fc31c8c0685c310941ed42df86aa30f216ec9b705820db2113c28d06a6096c2fe860117fe184444b822685af0f7400d42cb85de073614681cc820b10740f381048547107451c415582aa1c9a0e6c60f061a073214fc2670cd10a4612d86690bfa09443d5428b92f20f944ba427d8f1618c45ff889e82770fa41ee82bb0262095c125820904361c4c241813b08e109be1ee81d104b1098e0c0816510d5006e389801a84af0f6409842458c2a17b4194421f85e20cb2106c41d03eb0bc40cb8251043d02062dc81390a6e0b0c04041e785da1e2c31e85fb184611e405c83ff01be089426b816503ce11120f5c1b316d9079e28d84b2838b0aec0988283079a0f5c14882a283872da41f28b6480cf0f7403341bd89a207d4271418584f6156a08fc26301d30c64126406784061eea023c3dd0406047c181401b86260af40f540078036011c1f780671736001c00d804707de019c5cc8a9d06a629041f6842108962e82017c421005d019e02383e90036001c0748ba900ce2eca074c04707da0fa400d800701d20614210828d0cda06c44268aa281d329140748a48836317a430881b0835b0bcc1744047808e006c0038af9084229b450d8afb06a6112c57f83eb035a2bd2017c28d005d011e0f381c303be011c1f580070036070c0de8bad02da0bcc0298589187e000c61580690f860b2c4ae8085175e0014598804f089208c41bb41bd800e006c0e181df1489011e00d8007008e2e642108a9d02de2e6a023c047037a108414681c5005e079e00d8b44838b006c0748aa0837b001c023801b17522914177816d0379011e0c2828d0842070c00d80471689070e00d8a88808f006c1a982770bfa0ccc02341858036001c5a14047968e0f945a5401b830a011c00d81a387de2ba200dc18500362d520c2c047000e06141f781a303be2b9a0d1c185008e006c00381c5038506160c281a2838b0fbc210804703ce280c22581c506a229f20f3c3eb07de29e20c2c18503bf10840b741858842011c00d83df14160f6c6138c3f0c42077c179816b089607143e18631092e21ac1a881851795077e53783ed156507160b582f307be0f74613844b04fa306a0e1caaf07de29ca023c1c3008e28d40b4800716de108408180051649040e168886b189e040a023c1c3000e011c0e2833502d20bcc09e848b16f2014c1c88589187e01ac3e1809316ee306c002841d1646069c5b941c5808e070c0b48007146610841a9807d07b621ac6038c3f03020a9c311830d062a28f451f809f1471011e02383e7000e281c5478421038a2a4c53f80fd0233046416841c5800e070c02383e7140e2a3c179848b009a30fc3e182e906a22a4c54d8a99034e013c54a812d054e0312023c01b038a070c00d8007008e28bc179804d187e0ba41a98b52808f035c0e1848b07e205a400d8a0b05e6013405981d30b1230fc03587c305ce0ba41b981e7009a1624035806907e6100c20387c101ee011c0c0865b0c9e18ec630811b014d070e0e181df07d6001459541df8386006c0e2c005163d070e10681c507d603c40e1842103bd071600d820d01e2070c21081c4841b08341f58a3a841b006c51741ef883a2dca0f4c41d1671077e0b382d110d6313c0c080c30d622caa0e2c16705a221ac627818101861ac458f41c3800e068c1f58b748347006c0038b5283332ffc0e2419785e221ea0cac047104202220b7c35307b6301c61f80338486188a00dc16f07d2006c14684210066082c4268b7a82df006c146842100662134002820b15d22dec592816707ca083417c8b7e806700cc00d828d0842302c1a98a34805f0d4c31582ef076d006e00d8033000e0f7c1ee802f07d22dc41298a3305f205ac115802b0bda17a45ff8b790b8e18843c5816109321a845b981a90a362ddc2a18510805f006c0038ae702d200bc519414982d600ba00dc007003602ae1f68b748037001c00d80aa82071ae406140ab8156001c5b740ab800e02ac178810304a608ac2d88ae702ce01340cc8b228207001c5b840c7810a1122055c0071465) (q (ReplayFast.packedGroup 6 0x3645b8811f09da12bc283852918f60c7c0a182610032092a0b2c2ef05da04c41f0841b0046056c5b9842d17220d540d9818b171a140c28d84b702ca00aa0c5c41b08a9056e2158a3282630d4c098405d82b62814506842b1426017409fc41b04f901762158a13085a0f84004802305da0bbc54b80d9142203fc09f84ed095e076c296805d0315036617683e10836008c23c878b03ce0b4431e821302ca036422384b682b728140e481af05de008c09883510342056c1a38009152e28fc0de8a11023e006427681ab048e0ea463d41bd851a106c41f832d03ce036410941af82620d440d0828d0496094411485b105c106ae17782ed07c2008c54b8a3f142213b413084af0a1614a400b81428343284c0adc429147d04c6146841b02620a9413985fd0c022ffc30882290fc60baa098c24b049e0944186836481ff0f8400c84ed048e06f4266401989da006420b815b0f39011e1aa8046801303fc20e800903ea068207fc0ff044604c40ba8aec834304c450c417588560712098c0ff026200240d0817502a60aec1068b28834304c40ba8a26833f10b4143418b870e0a0207fc0ff02ea002409880ff0316067c1058a04833f002409880ff01ca062e5918175804604161ec80e681ff002408280fe82a310a4644410580120bc40828ae682630024098815102ea062c0ceca3910da041a0c5c153057600044df4175857a1c4c0838a3902a70bc41bf415182a208341a04151883a0af4125824f04a20c34613862d0c222ffc175834711760a020a4c42d18dd04fe27684b4826300240988a0704160bc4106837f158a0b0c0008986826300240728a3300020bc41bf803f03dd042618b824e81ff2884210828d05a60d4c50140b786ae09da004c109001202ac05b80ff03421faa084cae9089a00243f58b7a81ff2fa4488810681cf155c33881090d3603dc076815103e60c2205cc2c30ea901fe085807e809f20440858152807b05ac2ac4009946a00f40278009083a04c456640b79156041c58a4009817200f453a8023021203b407580f701ea02dc0cf81f3001102e602780b9089a041c215835f0e26000442f40b9809e00f453a8a85017200044c440b98c5a17ec5ff8023057a092c128822904560a2417682f906260a041f0842d159a2b3c23c80b907fa03ec26b84e500ba12ba027c04f01cd03be0b980ee81cf00f4073407f81da03ac27280f701ea067c0a8812703e61de408e400991ce002201ec0ab01fe00f2020c04100fd03fe07f8131919e041a07fc41d16f900f6055803d089a041c21587131156217c12b800106bd00f65a28023007a2ba408480b680ff0d64430403d8c5a17ec05583f311a22c945be800108f226ec15e88610496093c5c08251058e01cc03f8c2f030602e41fe81ab035e1abc07f803c815702ac027c42116dd0036006804f008221841d58840815718b45ff80ab16dd041e215813081cf195c56040b781da098c07b40a78a36029a055c28d0452191c05b40a782ca12da023c1b30971008e0038047004628c2023c00700462a34003804700462d02023c0470046001c05380ab01ba070a055c023000e052417a40a78046001c57283e916c9024e0b58b0e808f008c00383dd008e024c0b38b6305e209bc0e88b210b5e02aa049c09305e2001c01180a707da039c083816b021203dc0c0818d0cfa2dac09dc5bf0c0e1a82083c3ed0046001c5b440e78046001c5b48b21069a0bc4011800702ea000416e40a7800e008c5724047808e108414680710127008c0038b6280e30bc41a98c00808f001c0118b60807f0d4c2108c028047008c516803f0046011c54f8aa107ba224c098820d1549011e011803f008e2a82020c861001a0104027403f81ce00fc06b80230446024c0ce8307022e07d202cc3250b7100fe0118a2d00460f7401f8aa114da224c1f68aa7041a2a9409880a7153d00fe01180e705e2024c01f837f00b20fa45d582bb020e07d202cc02301ce024c1ee88a915f204c41068afc807f039c178802304460fcc1bf813b09160fc410681c705ae0aec4e88001166a19c408480f700e2062c007803f00b204fa0e3c093033b008c5a1413b81ce0bc4049837f004604ec10682bb17720fb457e413b975a0fb457c40e780462d12023c42103e9008e0238023140d029e21082ca8047011c0118167014e0bc41a2821f0b16313c03480c3010a039c06180fb06162a4a073c0fd04b1029e0238a908047008c1788105033a008c10f865305e2039c0b5849709ae0d142e3867d03020dfc023812b014e04ea0cec023043e194c17880e702d6125c41283450b8e19f425e81f5086e18a209dca7b07d22b4a053c16b014e1e5c56482bb15ad04ae1ef832509a1041621081cc81cf008c1058023008e08341ee80e707da227456a8131158d039e4468a73026229da011c04714ea0fa4565802305f2029c566813b03922b02053c16b05f210743c58c1b0b0a2ffc303806b00d2095411684970932071c1bc819d052602243a080a681cb10841468290815703f4061409388420bc41134047862202ac023809301ca0fb409d8a3914760bbc11040e5943203741ee8223038a28e450c80e5144e039c51b83e51475039e20e83dd0446071416b83f304420fc40f380fb01ea03dc09681f3018a04fc152821b0255039616b828b01fa04140724093946a) (ReplayFast.packedGroup 6 0x66036842d0082055c00a80310006006409189b280830054516403180122d0400ac023002a0414020803105e2013c01f80051645013e02081a50061010600a803105e201b4011842d00de055c0208c6f009e026c0a38003003202944de409b9712094c0cb8003083a270c1608b8e808300c4178806f0082042c04d8005028e2c9a085c06d085a008c0548019083a00145944041806201b42168157004631bc00c841d00822cb45c780010582270a027c04f0216043410880ed0c4e05e2020c03100da10b40ab82a500de00541788315000a000c31482e7116a2694144860d057e0adc14285ef06b6002c08a814304a2010204dc005165901be00a806f0046035c004809a80df0024590803100da10b40ab800900020b7400c401580de005401882f1007e2b9a037c02300da10b4637806f002a00c41788199028e2bc20ccc06d085a066400a803115d615cc57782d5034106660378015000a2b620c8c31515e101be00a800915c900560da819100620bc4036806f002a0c540e781b10ee90056018816703320bc400a41cf8046106c0e6cc6f16ed01be0b382d10b8e01ba00ac2e70b4a182c1288585002906d60188191034b00240e6419985e216bc2d68589187e3054035879b0f250646018816705e201b421681d103c616bc2e2858b060100c60ea806d006210b4519841b02dd0406212816e806301b401886270201051e12983150b4904060ea810103220c5451d8147146d064601880e70046289c436804e806300c450c414785de0b9c0cc860a806301b40118031191228ea018c1d502020c54018410180da008c6378a3c81cf00140ea40cb8c2a17b417780ca813704145724089804631ba036c09b034a008c0368a7d03b22a1c45080e680db076404d81a5155628fc0b38009157e0bc40f7830f048201b4115854d0bda04042c58c4f0b8e01a403580e102c2057c04481cf03c216342e881b480db059c120822b00da15342f6858b189e171c034806b01c205840af8191039e051c0f088e30bb107be04d81a5147e2aac17882e70c16161461181ee83b3026c0d28009000a2afa026c1d1009906960f981a50836076417881c8841b29ac4478a93009e29fa0f9c09b03b7002454641a583b60764178809b034a2a3a0edc1db03b107be5ff822b04a200520edc41f003100560b380c300d203ec042801483b3026c5034175862a0b9a04dc1750836026c5a7802305a2076c5978a3f0296041457941758136076451f82f103b62cbc0f78b79036208ac0018253138a05d45c5810f0cba2e420f7c09b147e07640ab81ef17220b0400189c483df026c51f841d0031079e17782b503c717b430a80ca83b700140ec406f80de05820ecc09b00122db20ddc42b0ad1026e0ec809b0376106c213842303b506ee0ec8355037628b20edca2d16862d240ab82c1000626ca0ecc41f03b2076c01181e283cb0c541da41e383660d5416681d31479076e0ec835518a228ea0ecc2f105bd026e04d81d5801228c20e9c485187a0bb461380a7982a160c0b080a70a050736178803f16c1026e178809a839318b43188bff0ee9071e5b6842716c1071618a8129084e18ca0e1c3a70a8906f600089b2837718cc3c941af827619f20d5c42516f906861788223091605ac33e81d3016617143d68589187e01ec035879301221ce20cec0011321062e2128a3882eb0d4c2128c3c82af0bc40ab828282cb0bc415e831302af0a1c144834702ad056e216862682af31243c940ff8b8e03fa039c727022a01cc185415386c2005a0a5c167042504fe5c1842316f904c65b78427170504265bc842316e503fe177824481cb280c0828a04815705a406e405d84120f3410881bb0295014e15e886080330bc406640098156039402e8b450156017409880190012008c17881f5013603fc20e8bbb07c6074424380531771039600480d7044605d2055c05d02622d0c0728b4480df0b442c582f103b230f202ec0ab00de0064098800902ce035c011822302ea04245928b7d083a21ac015818300b90426004813106d60062055c10900de02ac00481310032059c0f2834516ee2c8c2e38818821300240988019064a0cd40b3802316de0bc4106813d16e602a45bc406f821200640048167042601bc06b822302ea0fe45be410980de04245b741319522036400c8153057600641068a94823f055c061410988420024081801881b3036454840dd84260b4206cc01904162a3a037c00905f6006600c8a2c80bb2e0c0a48b80808f0af41274019803228d2020c08d0029006650380190012008c07280410306037403c804707c6047c51d848702120af4000897c808f01bc5194041940e00640118041008e01741f180d9090e28fa06cc0d90011047e52c848714b5017600c8a070082011c02e806f885a28fa02eca0701ca28ca020ca0701ca0064011804107c628cc0378487023e298c02e8a28823f041c15d872d06fd01be08482bb14ca0d540374019803228f4004802307c6121406cc0dd1475017617780d8803328f400c805d01ff106c0f1405d8012106c503813100460bbc519819d00ba28dc51d842d085603fc430405d947603f40f3401980ba289c00c8131027e010206cc00902d200c4109830d03a901060ad8a388033059422682ef02620064020842e8033113417683e10012008c21688cb16ea)))) (q (q (ReplayFast.packedGroup 6 0xd4c15541cf85e6073a095c023000e2d440bf812b0442008c545808105ee2d62095c12b00462c7a095c17f03fe08842108279025608840f8820d0842008c07e8119153907c611081f1040e0894106842105e60ac4318422583e20f940118ab2840f07cc110412b84421084112820700462a7453783ed05a2309c2e38621044e008c559820d02d604ec33e82f3092e2ad40c084d70255089e01180071559089611084210046001c1a9827916020fb45de844b041908860ff82d7043f008c5a9421d84ba09e210bc0c30419085601189b4839f10743c586310bf60c34126824f04a20a940e7877c82ab008c59f40c98046001c0f883e907ca03240aa8b008193085406481f107ca0834011817f042e2cfc0ff80d102ce084c30a802316b62d4c10dc3530359085e0118b58842b008c545421184260fe2103c1f107d2008c53740c983e20f941f4820d004603240c08207160e107425f8af4840f03240f883e5041a008c103841d02062e82103c1810046001c1038b97041f0f940aa4207889a008c3868c150086309a0bfc02316a903261ef83dd03e203dc10380c901f60f94106802316b60c7447940c983e20f941f48023000e2c04581841d049a03240bf420d804628ba104c2f3040212643df843f01c108062d68c150b5e162417980e781ce01aa0ffc023000e2d420f9c42104f107c60118b5683df0a240e541e780462b8a05ac24b07ba093c14380b50505078e00089b482af1bd412f819902ad04ee179813a83370bcc0cd406d86ba01b2060c1f10181078608d895481830e6c060419583060652049c09302ce05a452a40938126287a0edc005157102ee0b4811b1839004613580bb068600420ecc28507ba08f20cdc19b0dc5069e0d380a8814305a424a406f80de02845bf41d5852a020a0c2c42d058a01fc2d482db030907461598514839f190406240e985e605b41e840b185320a5415c80b101d2020a0e4c2b7050506de14d8284805f2d845b18a8d16d200bc5a8411f87ce1c9c3eb82af0eaa0ce41c183a5023e020a0dac41b01b906c6117821c834b0a6c15741a1885a0caa0ccc0550a29065e19082b9049104ee0b5813b1031063e0b682e70c161614611806911e6021604280fb07f5061621680cf045e0d74142404184da0102027c60b187e308c027417b885a32220bcc90b092d051e216814682af0c8400b415395ca046c4a7414d8856052e14d80ae828f0d6c142406f80de2d541798a2e814302845ad414394b2059c5d64141841e08540bc4123800e0f8a08fc2d904d208e208ec41f08422de2086c005021700044db409b885a006a036c06d06b6020a00bc0170135041e00b82a881ab005c0c24067802e019a069c0170299034600b8106819f005c17e40bd802e047205ac017067502c600b80b4815f005c0584091802e02ba047c01702f5020e00b814280cb005c0a0405f854e124202ec48909a100de0b481fc805310943124017802e230200ec167023d005e00b801d000e043402e40178422082400b801d047e034c06783d3078a0c9c041818100ca00a41a383d9119e00dc30a85c702be08d4452403785d60ba418a892905e6222a014c03700ba017c014406587a60f1410b80cf0412034c193818f0105017e01f810a80530f4c00e823f01aa0f5c0698028803b233c00e8037002a231201bc12300b90076467801d10f203540698015017a21d200ec211042e05e41e683d3060a233c06a80cf006e225444e816b05e61a5439c810b0e26007201bc3cd07a60c1446780cf04220824069809102d6240401b805f00ca1aac04781b70d6500de0b5816711620f341e98305042208240a38037068e005e0db8016806f034406786cf01aa1a341e283cd0e320d84389803710c9051e1e683d3060a0bc447b825f01750246108821702f20f341e9830501aa034c04882f105e623dc05e89008123033c06886f10e7202440478c4082470cac216810a80bb0f1402e410d8292042e1e28211079a08240db815280630fa401840ed85e611bc61540e78f360ba2072c0e501ce0d4c1aa8bc681cf2f241ab8bc081cb2adc5588351155d02b66408362814b108461340a381f607f204dc23b04720ce429a40898006269203fc29b047101be177832880db10ac100404f8ca61e9a026c267082d00fe2168572806304540764015802a00fc50482f100122d040188a9f00da013455483151055013601180a9154a0a9c051403f809e082c02782f100de013401f8031002a2b0c0a38ac8809f005401f804d00de00c40368023141a284450b8315028e013c1778a1302a22852037c06f0446008c00a8031007e0134178820b15920c541738615000a2a0c0a5807f14e501be026803f006200540368a0d142e0c540278a130312285421088a2809f109415383db0c62170c3b382250f090136011806d015231bc00a8031007e0134178841b0391013650682e5142500c6004801500622d0450482f100da10b40448aa9062a1694128825315460014540804183fe043c0564031809a035c01882f100da10b4011803f008231bc078801500462a640a3820c809b010400a8a6b00da10b401882f100990106020801514fd0106002803f802a076a018c015004600c407380e4806301b421680150046039c50281e707c6121c50a4019800a28c200ac019002a0104178803f1685) (q (ReplayFast.packedGroup 6 0x2965448a970306029460a870c826f0bcc0b581ae802f097c1268199063e005a097c41f16d904b61d485448183169c0604127800a2a3207cc26b004503de216804e81eb06cc0b04023856e008a079c3bf07820c12074c5331789037e5a080dd83d62a3206ac1410193075c09340c582b2106205ac007047502ce1f5818481630a640ea40a382362542049c41f170502165af8c731515020e499811b132101f6210810880cf0c542294055800e0692027c0070b5201fc1628203067e008e15f8082800f008c06483e7009e0704003804f01920fbc02a8a6d15f601f420e806704f22be203ec0b3009e03241f78afc80cf001c05a82a505ae013c06483ef00aa2bec05883eb15fe028c4c940558192013c1f78ae90166013c06483ef01e602c402780c907d60fbc02a816b15dd0156058804f01920fbc03380070166013c06483eb07de2c5c53c82f700aa2c4c56f82d7016a03544d04067984e30540b081a90c42184417986a100ce1264042851d1635001e05980b1009e03241f583ef000e29c45878b0d083a2c2c57b807d05e630d40498b111836184431081a9010902ce00380b301920fbc0278ae48167034402780c907de2b9c02780c907de29ac0f9804f03460322058c04f01920fbc50c40a3839e04bc56d406787be05ac17984bf030e1dea027c067009e001c5a0407980f21bd2033c067009e2a2203cc30d00f1019e02780c907d6019c0518b4b08422d141a982f3033603a422181ca8147019c138804f0161019e0278a2d018a013c5a1816d01920fbc1f580b3009e0f9c06881d1016a0ae403380a3168e2d2423c87bf05e62d12062c04f01920fac5a540b1948e28240f98a4480f30bcc0c7407791e6197c3bd405980b22ed41ab8ba880b30d4c1aa8bb080ab10743c5886b0bf6060407c80f7025a03ec19880c4809f001c02c8a3100b2013c02a80fd00f205a400380c30b5e30fc546820116c5016602a8079009e05a407e81fd0306000406f8c230f1618b4210807713722dcc02c8b7680ef032406882d7040e27f2027c0b101920f9c1ee804f14ba01dc06e830d04be092c15283a506f6295c0e88067046e0c6c14c827b020d01de06483e7000e294a027c0c907ce2dec03c804f0ef60c3403b404f85e6013a03bc0b100f205a406483e7000e0f7410081ad043601dc1a380dd179e06dc4af40b181920f9c549407980f203241f583e7170d01e602a80c907d6001c07e80790162046455e841d08422b540688ac680f301e409b80c901fa097c07a413781920fac0038bd881eb03241f5885317de060c00e8a3481ab0a94097407981fa03241f5800700f203540c0818301ea29545ef8119083a107c5ee809f17c103d607e807901bb1bd406440d580f203241f58007003a1bd452a407981920fac00380d5030601e400e8a6914aa0664190831b01060374435827902860a640a340dd81920fac0038a55084204dc0688a5881ab0c3406483eb07de001c1ef83dd01aa024c52a8bdf0232030c20e841f0b5e16b45ee8be1187e30542a182eb0c3a058206ac0c907d60c945338119083a10845f980d117cd02860c1801c810b0f7c1ee827505d1015604280c907d608d402a80a1042228e2051c2c703f6092a02ac30302ce028406483eb00aa028c06e8be4814703241f783eb0166059c10986150caa028402a80d507ce028c17180f505e61dec24c830d049a08c4119844081eb0e2c5f140d582ce084c30a800717a22aec10d8bd680ab02840bf81670426195405080c907ce001c02a8abb15a22b3400682f30d422b5a02ac0a101ea015406a40f5800e0b5c5b3405580aa028e0b380f901ea060405140d5800e02d45b3405582ce084c32a8615014203241f783eb01660f9c00381fb00aa03541df83c105720c141048bd681ab03241f381fb02ce084c32a861507be0f741648067001a08245f581f917d2205412f8237055a146c06a850f17d905fe06483eb000e2f740e880b50572019c12f86f5046e0c6c14c8082816303241f58a14814302c406880c907ce02840b383eb04261954006838b16e22dd45b7863716ed02c6050816704261954058800701920fac5b483e716ca069c5b1863716d502c600380c907d62da40b38b6d0a3a12641798b628143001c51880c907d60f9c1ef83dd01620a940bf8421146e28ec0068a3d09b2308460380a103520d1c28d851d0a2e28fa06ec42101b905fe0688a3281631aec0644085944e03241f783eb016605fc0ff808501920f9c5934085841a02c4127830d164a1dec17980850c2902c60b3820d01920f9c0fd80b103ce074415c806703b21efa0f3c1e7041902c623c80b103cf07a40f381d985e62c92058c1670192074415c806716760bcc04286150caa06b43508347167a02c40ec417f82fe08360038b20840f0c9437a417f964a05fc0ffc0c907d62caa0bfc17f08420bcc0f3c2d1010b059c064858b189e01a404280c282ff03445914155830600da0a2c2f3013e06fc18684d7028a1dea095c4210c4903260ff812b0192008c5458b5516b20aec0f9821e825705fc0ff80b5043e07fc01181f3151503260bf8023151604ac064802302aa081c5ad83ed03cd081e0ff812b039e08320aac1ff02aa0bdc20e82d1189e04ac0ff8023040e04b406282a5016a2d4a103c0f501f6085a095c023163e04ac000821483e3) (ReplayFast.packedGroup 6 0x1fcc0d3816d01d22f0a00dc033008e0c3400d841b00b2005403184531515018e00a8b5e80b3042c019c063002a00cc0338b51002a2d4c59f8b5f084e021404c8a2e8067019c01985370cba060407d8059168201ee00e8a3080b300cc0338063014a01ec07e8059028e2d0a03dc0a50a6e0604003807b06aa053c0d9831502c617143018c3f05d20bb411e8289016e1ea45bb407b8a6e2de40c6817f172900ce033806300fa00cc03d40ad82ce28c203dc087168100ce0338063006601ec0318a8f00fa001c059409986a2059c0b0810f0b8901ee5b6806300fa019c0b780a480cf2b9403180bf0a6e060457980a515c2066c0c8814e80c701ec0248015000e019c5ac8b3f16be2d442118085151630841aa806316b6074c5ae406780ce01ec003804f0b52106c17681950836026416f8a888133106c61e810306aa281a033c07b0092005404c806716b22cfc055c423020628ba033c04900f6026400380c100ce2a244a5811b06aa2fdc61e8a2d0aee0662033c04900f602640608067128225544a7806312b20ab40784067809201ec04c80c1024a036c0038067151a054c5b380df06aa1e1c05d84b9015a2da45b5839d090a0572033c07b00920264060812501b6001c03380ab152a046c1aa81b30f0e02ec0568b8d06460e840c687768157012403d8099018202ac078cc35020618445038a3b02520d54242830d02b90306211818680cf030454a8067171d030608d82d1189e03840b38a0700c628f204ccb9112b62d3c20e8a3f0236158203dc0bf009304e429b82c100f6012201ac537030204e4226803501e22e0c5a28b6f036602641ab81630f4217040f68c5b026a141406085bc834f05b45e341a580522c2a07ec0fd168504262b180f4807703d401d8096806706941aa8109006615ac51c40338066171407a82e1169100ce3018c3f006612420d2cb7902022e420b7c16f1762040c52d419b8f5200a20bfc3150c4618542e38181038a28fc0bf8b4e83330bb43ec8bf88213042451981031685003e02b800e82bb309c60a81b302c6057423d4195947e040c5a74187883e2e42043c1031461013622680bf030e2ba420e8ae303ea286201fc04d0e4e00fc04382ce830f042c05f40f98216002457140bf80522b92059c351017e1c8c61e406386aa06cc0f2402980522b8c00a8ae880532bb40318ae715d20a84301802914d5018e0318aec8047008c0cf4063883a2b8450c806301f22bbc1f580b30b522bcc57482ed05be29aa07cc29b083a30d43108ae9089600f41a3821915e5018e5708a19030e2bbc1f58943083a2ba41508c3f032a2bcc216856915e2018c18a87fb05d60bb41a3823d0476067c14c80f8832b2b8457482a10b3a29ac0c9c1b303170d5404b4187928605ac61a858715d20bcc6158a6a807b0bcc01e416d84e205560b680d702aa02920b6c0091516055608581548233122408c415580122d4c08581f306222d52096cbf70b32025a088c1c3025a093a075c11101d50136107804c828328cc0b58b7481eb059c07a409983660d5c04c40fd884e2d3a06bc3ef02ad02de21380b6805f035c01740a183260502017c0fd014200bc5bd40fd814228d405080f701fa2dba08cc41b07c503f60aa80fd023105560508b44828f001c0a140a1828e03f40c380a101ee02940aa8119884204620aac353002a001c5178143084a062c0cd815102aa28ea0a3c005014200bc0b68a93000e06545b2814704be10943288b84832b00545ab418781ee02840c380a50313001c1a98421028506161a98143828630f20a8c00702a102860c480f7030a03f451980a10232106c00381cc8313001407b8ba5002a042c5cc4185805e03dc5b8413394a20024526402f800a03dc05280f702da06140178133023e2d8a099c02f01732d8c0048b54805f00bc08f8007017206240548a3116d20bcc099402f802a00bc5ac819516a102d612880b4830f005459f4185800a03dc0c2811f16c106160c280f7030d061607b8005002a06120c3c199178103660028b508173088c06c8186805f062405c802e834700145a040d9884a03643b481ca833b00145b0416d81ee05b4052419b800e28e40548a3c80530a9c01440b585da02d20ccc01500122f32099c35305d230c40994195884a0a7a0c7c2890ee5061e5b3811f16b106165b0811f16a505b6002836701ee00044dc816d136d051e1578147024105b607b821c828f0bb40f7413396822da40998b6a81db05b407640e782ce039a083c00516c5027e0028ba680db0604036408f811e01fa048c265012101ae0b582f300d501b621680a9013e06fc19e806d050a0a7408340f7800a051c216801b01ee2b9202dc2f100b5051e07b819c81a710b40a38283050e0d740694147857e008c069814681ef00140c280f70136042c00a81e28217001c0ab404f8536072402740f7830a042c0c3842d002a2d4414d81c901ed061e2168153000e0f8c0a4848716d22d04322818316d506165b1809b06cd050e176814282b31e3c0d340a5951e29ac54480a50842049e0818a06821f301c61f824310ed0136087804c814b29fc0938159040e0292053c6110ed6029a0bfc16702bd05665458015156200240ed4143982608f2052c0a514fd050619b819481b30bb43eb40a5953229ac06c8a8f014a0fac0ab812681b32a2c53f80d9024d))) (q (ReplayFast.packedGroup 6 0x1401a80cb0b8e206433e806d16d500a601881a30002009402480d8804b068c01d800d004a00f4014801516fd009601881a3000200ec1f7829b0b5202bc0bb80f300720f24012402982d60be40198028807700c40d1800108560534037803d007601f40668b7e8077068c0188001029a01bc0b5803a807b2d7c5ad803d16a900ee0028028806705ac01d403180662dd4519803f16a60be45a1814100622dbc031831900960fa45b8813b16ee05140c0815f0fa216fc1868607040a022a025c033168605045198b6f00c60c6401f8b7516a60be401880a9000a2ddc02c80ff103100ee17c862d097e05e443d858504a6028403440338066055400c4033806601dc01f806f0c5a2ffc31a803f03c600ce01f80330076002403d4033807e00cc027862d17fe012c5ad866d16fd012e3168bff0b0a01bc025822b00c20944063404b80962d52019c033007f0fbc01f8b4302822dd45198b6f05e600c4031807b02322ddc09d811f00f1018e5ba82f3006212fc1a481790302060c18684d700ba2dda01fc16d07de01ec002803f16c5016e002807b00c5013e00081550345012e5ad8a2f06962a2a01cc27f190205da012c3850f2a32cc012403196ea00e45bc402980722db2008c065017a03aa000c0070022042c000401b832e033a000c011000200244a6400180220554068823f003610b400080b900860a8c0b280668003006c0088155047e008c1ed8c3f000202e4014805b136900a621682bd07860c4c1a3835d01221e44175401b80220554068801b002208fc01182d10b3e002405c8a8b16be02140c54023801228ba008c005002200dc010804f16ca28c45b1812f06da02a45b58183026e00a2008c037009e01c4002801080430454414803104da1f5c06a80c9094e0312008c42d1462253c546809d05a215ec08680af05120a640108023009600440584071800a01c2041c355014d01c6518894f151a2d8c06f8b6d06aa04b201bc005006d013e03d8071000a013a038c07b000a2d44518894f16c22a34147807116c5006e00d8015027d02060028b68807b107c485803c806b00d45b1407d883e2e4a03dc00500b1007608b80d1003901e62108b7080ef000412e4067800205f2031c3ef009d01662108b60809f2d8c01f8b6080470f040114049885a052a01ac0d116f9002e02780348007002c001401b96b2108c5af40038036000c4c8404188422b9a00dc00313760054001801b136900ee2108b528037000c00d89b2803b10845a1401b800626ec00e801b04e2077c052401b8006006c4dc80350836040c4b5401b800626ec001801b13020074499896b02ce00ec10989c50c2a1e3c0ac89c10f86270a00dc003010626fc00d816712d5000e001801d803a2b9407c801d808200745a0403b86aa06cc01d401d8082012400e81c7010d012602480411462016401b405f97b600545df405982ce06d401a4051826600545254049803a01045b6841f02a602b4650404180822d1400a8b3f02ae0fac5a58079145901060aa810b01a20074020800916b1010600480ab16bd007600e8b41003a042c019cb3f002a2d1200ec01d01f22b9200ec033003a00de5a8801516c500764db801d16c22d8c003803716d602a45b381f1151900de01b800716ce109401fc14306a62a3200ec01d16c500d600382c50536023c142401d800e09c400e8b6b006a00de0a88b6902d2084c32a816914620bcc02086a116c900d61b680868067042c0aa8009000e05ec5ad816916aa084c32a8149145e0bcc01f8b5716ba1a845ad402983422da200ec14916c1003620e81868017002c006809b02a9004e17f81b08017002c5a2800d0026054432e80fb0a6e0604005803315d1004e00581a516c600345be801316de06ac0818a34802710b40098b7f02d200745aa80951469007602780a30037157c3c54013885a121c091400b801a002c0098b410cba03ec00380a902a22b845a58b4d062a01dc51640138016197407d85370302004c03d8ae48027001c00680a902a2197407d85370302012400980a5003a28cc51e83150c4618542e3870d1475004e5778af1062a192450c400b801a002c0148b491682045c0098b4302022a22009c015167e001c216804f18de252c5a6811b0f161fec2ba8a2d03322a22005c0bf0016004c5b38b61084a00545a88007030a02fc0058a8d002700540098b59002a2d4c21282a717ee17fc09580a480270c645fb83db0bfe30fc0938035020628ca005c0bf002a0034216800b16ce2d4402781530f16308c05680e08017001c006842d18de02fc00a801b16ba005402183db0c5a170c6118a2f0016030c0b3825101f60384009811b1299006e003800d085a31bc05f8051054610b4027803702ce10745c7895503c20c5407085af0af230fc00d8bf880a3001c2168c6f07b6170c0818a3d001602d43fd4037806e107454a403787b6170c61f8a9902ea02d40054035800e096c1a9818e80170cbc0058347054a067a019c03716fd00a60148af680470d74011401b85d60a241a38218801b006c11f8033001a02e2019c10b0037003406d801b014a04c40288033006a2d1451a8b8316c62df45b780f50c0a017a019c00d15d1006e0068049034a2d145be8b83146a0424548400d80b200cc040801b001901360268b04801b00540728051010a036c00680150222) (q (ReplayFast.packedGroup 5 0x5459f8155002a002c00380d1001a0214000804d0036171c0b08167145d002e0018016800f004c00f8011001e00540018007163e2c7451381df1646059c00c800b0372161c60a86110b520bb40734013803e000c00a8b1f0022004c0c48b228027008400f8013003e00440018a27002a2c7c0038023029a01242d48b29165e0bb41b74023802a2c7c4a4809d0016161c2cd8193165e06840358b2a8043007c0018b1c803f00140074011801e00140018a7e801f2a3400a8003001e2e5c0288b370002004400e8b00801f000c00f8ae51682000c0078355004228c40d9800702ce03d409e85c505da16742d48097129d0086001802103122c245918ba5149e00bc0b3802b17a50086001801f80022c8200ec01d01e9002e0058c26803b002c60f401b80160b4200cc00b1941003e0078b20802f005458f400d800203da005c00b0002003407b802f0081003608e800b001a0344002841f001d002e00580038006001c082400b802e002c58f80151649002e59280191642002c20f8b2e8033034400c400b801600662108b2280171e3c595841b0016252404483ad003e0b040918295068e143453f857f0042289c0768ad88017106c0054017883a2ca2009c00315b100460008b01005e2efa007c00115ca00bc5b64001800201cc0074001801e00640008075006d003e007801116ae00140048b6480230064000800f000a01545b2400f801e106c00e86270022003c00a8092801f00440048019003a056c00d8011001e0f6c16885b10b8e004c00280dd1851004e51e8b6b052e2e02008c0190002004c008805503c5004600e801900020044009c10d01b2006400e800107da004a008c2bd00ae004402281f70d7d004601183ed017a03bc008400f803a00641f6800f002e002402981e2801f04340d18019003a0fb40dd8001090a015c007801d003200041f68013001a309c0128015020d00965458b55004a2d7a007c0d309de009c25a8173005a0234071800e802716a4009807e804b06cc04140018002006e0d1801b00122cfa00dc01d07da00640e8812104be006a00cc155004a0062014c00514a100960aa819d00b600145b1820b16a1008e0898170803b009400e80d70045007601280d7003a00245ad401d8062007401280d700de0344004816b007a010c5aa8179097e0d2426b84bd03020c3402e8b5c803b00940188b4b168a00741a4830d008e06f2012c0190062068c0008025085a0124014806f00662d6c5bf834f171900ce2168033000a0db40668b62806705ac0218b5516a21fec2258c1b0c5a2d741a381a90c0e12240ee4029810200c40d18001004a1134216816b0052) (ReplayFast.packedGroup 2 0x38a91001600040018007000a2e6c5268b03005e059c0158bc8800b002c0038009005200240058007013e002400580010006001c0028b0b005e007402f4005800a002a001c003000e2c94002810b000e2d8a005c003164a001e003810b000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22647 : (runProg 6 (evenMask 217) (s22647,get4 s22647 0) p22647).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1.H3 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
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
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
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
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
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
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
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
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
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
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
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
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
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
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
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
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5906 := (m.poolC false [20] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6491 := (m.poolC false [20, 60] [63] 0 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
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
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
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
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  intro h3 h9 h21 h50 h51 h54 h57 h68 h73 h75 h85 h115 h118
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u66 := (R u73 (R u65 Z21 65) 73)
  have u67 := (R u73 (R u65 Z25 65) 73)
  have u69 := (R u73 (R u65 Z28 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u4 := (R u68 Z141 68)
  have u74 := (R u75 (R u73 (R u65 Z434 65) 73) 75)
  have u77 := (R u75 (R u73 (R u65 Z443 65) 73) 75)
  have u89 := (R u75 (R u73 (R u65 Z446 65) 73) 75)
  have u105 := (R u75 (R u73 (R u65 Z447 65) 73) 75)
  have u11 := (R u75 Z512 75)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s22647 := ⟨⟨⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z5758,(R u3 (R u1 Z100 1) 3),(R u3 (R u1 Z100 1) 3)⟩,⟨(R u32 Z1631 32),Z7171,(R u32 Z1631 32),(R u32 Z1631 32)⟩,(R (R Z2651 u50 50) u51 51),Z3666⟩,⟨⟨(R u75 Z557 75),(R Z6210 u74 74),(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R (R Z1919 u69 69) u97 97),(R (R Z7412 u77 77) u89 89),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,Z2891,Z3883⟩,⟨⟨Z1004,Z6590,Z1004,Z1004⟩,⟨(R Z2183 u105 105),Z7522,(R Z2183 u105 105),(R Z2183 u105 105)⟩,Z3125,Z5141⟩,⟨⟨Z1360,(R (R (R Z7070 u21 21) u77 77) u85 85),Z1360,Z1360⟩,⟨(R u112 Z2378 112),(R (R (R Z7671 u21 21) u85 85) u105 105),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3397,Z5436⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z5834,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨(R u96 Z1658 96),(R Z7207 u74 74),(R u96 Z1658 96),(R u96 Z1658 96)⟩,(R u54 (R u49 Z2687 49) 54),Z3759⟩,⟨⟨Z678,(R Z6346 u77 77),Z678,Z678⟩,⟨(R Z1974 u118 118),(R (R (R Z7437 u77 77) u89 89) u105 105),(R Z1974 u118 118),(R Z1974 u118 118)⟩,Z2983,Z4903⟩,⟨⟨(R Z1142 u85 85),Z6672,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u75 Z2233 75),(R (R Z7569 u21 21) u85 85),(R u75 Z2233 75),(R u75 Z2233 75)⟩,(R u54 Z3166 54),Z5185⟩,⟨⟨(R u96 Z1446 96),Z7092,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2430 112),(R Z7694 u89 89),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3452,Z5537⟩⟩,⟨⟨⟨Z346,Z5872,Z346,Z346⟩,⟨(R u3 Z1774 3),(R (R Z7238 u74 74) u89 89),(R u3 Z1774 3),(R u3 Z1774 3)⟩,(R u54 Z2750 54),Z3820⟩,⟨⟨(R Z749 u11 11),(R (R (R Z6450 u21 21) u85 85) u89 89),(R Z749 u11 11),(R Z749 u11 11)⟩,⟨Z2019,(R (R Z7461 u77 77) u105 105),Z2019,Z2019⟩,Z3028,Z5059⟩,⟨⟨Z1199,(R (R (R Z6934 u21 21) u77 77) u85 85),Z1199,Z1199⟩,⟨(R u112 Z2280 112),(R (R (R Z7634 u21 21) u85 85) u89 89),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3236,Z5257⟩,⟨⟨(R (R (R Z1518 u77 77) u85 85) u89 89),(R (R Z7115 u21 21) u85 85),(R (R (R Z1518 u77 77) u85 85) u89 89),(R (R (R Z1518 u77 77) u85 85) u89 89)⟩,⟨(R u112 Z2473 112),(R Z7741 u105 105),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3557,Z5635⟩⟩,⟨⟨⟨Z472,Z6148,Z472,Z472⟩,⟨Z1850,(R Z7280 u74 74),Z1850,Z1850⟩,Z2822,Z3862⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R (R Z6490 u21 21) u85 85),(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u112 Z2067 112),(R (R (R Z7501 u21 21) u85 85) u89 89),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3067,Z5089⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z7023,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R (R Z2343 u77 77) u105 105),(R (R Z7652 u21 21) u85 85),(R (R Z2343 u77 77) u105 105),(R (R Z2343 u77 77) u105 105)⟩,Z3322,Z5303⟩,⟨⟨(R u32 Z1573 32),(R Z7138 u105 105),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u113 Z2515 113),Z7795,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3620,Z5730⟩⟩⟩,⟨⟨⟨⟨(R u68 Z185 68),Z5770,(R u68 Z185 68),(R u68 Z185 68)⟩,⟨(R u96 Z1646 96),(R (R (R Z7191 u74 74) u77 77) u89 89),(R u96 Z1646 96),(R u96 Z1646 96)⟩,Z2671,Z3688⟩,⟨⟨(R (R Z590 u4 4) u11 11),(R Z6224 u74 74),(R (R Z590 u4 4) u11 11),(R (R Z590 u4 4) u11 11)⟩,⟨Z1924,(R (R (R (R Z7423 u21 21) u77 77) u85 85) u89 89),Z1924,Z1924⟩,(R u113 Z2930 113),Z4751⟩,⟨⟨(R u68 Z1018 68),Z6606,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨(R (R Z2187 u74 74) u105 105),Z7531,(R (R Z2187 u74 74) u105 105),(R (R Z2187 u74 74) u105 105)⟩,Z3134,Z5145⟩,⟨⟨(R u75 Z1394 75),(R (R Z7075 u77 77) u105 105),(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨(R u112 Z2389 112),(R (R Z7676 u21 21) u85 85),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3418,Z5463⟩⟩,⟨⟨⟨Z289,Z5849,Z289,Z289⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R Z7223 u74 74),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,(R u113 Z2718 113),Z3763⟩,⟨⟨Z697,(R Z6358 u89 89),Z697,Z697⟩,⟨Z1990,(R (R Z7442 u77 77) u89 89),Z1990,Z1990⟩,Z2989,Z4926⟩,⟨⟨(R (R Z1146 u85 85) u118 118),Z6702,(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,⟨(R u48 Z2243 48),(R (R Z7574 u21 21) u85 85),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3190,Z5197⟩,⟨⟨Z1466,Z7099,Z1466,Z1466⟩,⟨(R u112 Z2435 112),(R (R Z7705 u89 89) u105 105),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3488,Z5582⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z5930,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R (R Z1812 u97 97) u115 115),(R (R Z7245 u74 74) u89 89),(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,(R u54 (R Z2757 u50 50) 54),Z3830⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R (R Z6460 u21 21) u85 85),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z2028,(R Z7466 u77 77),Z2028,Z2028⟩,Z3037,Z5063⟩,⟨⟨(R u32 Z1215 32),(R (R Z6959 u21 21) u85 85),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2305,(R (R (R Z7639 u21 21) u85 85) u89 89),Z2305,Z2305⟩,Z3261,Z5261⟩,⟨⟨(R u32 Z1523 32),(R Z7119 u89 89),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2478 112),(R Z7753 u105 105),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3564,Z5661⟩⟩,⟨⟨⟨(R (R Z483 u2 2) u9 9),Z6166,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨Z1856,(R Z7291 u74 74),Z1856,Z1856⟩,Z2829,Z3868⟩,⟨⟨(R (R Z930 u66 66) u81 81),(R Z6512 u89 89),(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z7505 u21 21) u85 85) u105 105),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,Z3077,Z5103⟩,⟨⟨Z1316,(R Z7040 u74 74),Z1316,Z1316⟩,⟨(R (R Z2347 u77 77) u105 105),(R (R Z7657 u21 21) u85 85),(R (R Z2347 u77 77) u105 105),(R (R Z2347 u77 77) u105 105)⟩,Z3331,Z5309⟩,⟨⟨(R u32 Z1578 32),(R Z7145 u105 105),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u113 Z2552 113),(R Z7819 u105 105),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3637,Z5741⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z189 u66 66) u67 67) 68),Z5792,(R u68 (R (R Z189 u66 66) u67 67) 68),(R u68 (R (R Z189 u66 66) u67 67) 68)⟩,⟨(R u96 Z1650 96),(R (R Z7196 u74 74) u77 77),(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R Z2675 u115 115),Z3703⟩,⟨⟨Z622,(R (R (R Z6304 u21 21) u77 77) u85 85),Z622,Z622⟩,⟨(R u54 Z1932 54),(R (R (R (R Z7427 u21 21) u77 77) u85 85) u105 105),(R u54 Z1932 54),(R u54 Z1932 54)⟩,Z2962,Z4773⟩,⟨⟨(R u68 Z1027 68),(R Z6630 u105 105),(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨Z2200,Z7538,Z2200,Z2200⟩,Z3153,Z5152⟩,⟨⟨(R u32 Z1419 32),(R (R Z7083 u21 21) u85 85),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2405 48),(R (R Z7684 u21 21) u85 85),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3434,Z5480⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z5859,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨Z1750,(R (R (R Z7229 u21 21) u74 74) u85 85),Z1750,Z1750⟩,(R u54 Z2736 54),Z3769⟩,⟨⟨(R Z721 u77 77),Z6390,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨Z2002,(R (R Z7446 u77 77) u105 105),Z2002,Z2002⟩,Z2994,Z5001⟩,⟨⟨(R Z1172 u21 21),Z6887,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨(R u48 Z2255 48),(R Z7580 u89 89),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3211,Z5221⟩,⟨⟨Z1482,Z7105,Z1482,Z1482⟩,⟨(R u48 Z2458 48),(R Z7711 u89 89),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3496,Z5603⟩⟩,⟨⟨⟨Z377,Z6080,Z377,Z377⟩,⟨Z1818,(R (R Z7258 u74 74) u105 105),Z1818,Z1818⟩,Z2796,Z3847⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R (R (R Z6467 u21 21) u85 85) u105 105),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u48 Z2044 48),(R Z7475 u77 77),(R u48 Z2044 48),(R u48 Z2044 48)⟩,(R Z3049 u115 115),Z5067⟩,⟨⟨(R u96 Z1229 96),(R (R (R Z6975 u21 21) u85 85) u105 105),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2312,(R (R Z7643 u21 21) u85 85),Z2312,Z2312⟩,(R u48 (R u32 Z3280 32) 48),Z5265⟩,⟨⟨(R u32 Z1534 32),(R Z7124 u89 89),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2482 112),Z7772,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3589,Z5701⟩⟩,⟨⟨⟨(R u75 (R u73 Z541 73) 75),(R (R Z6190 u74 74) u89 89),(R u75 (R u73 Z541 73) 75),(R u75 (R u73 Z541 73) 75)⟩,⟨Z1871,(R Z7402 u77 77),Z1871,Z1871⟩,(R Z2836 u115 115),Z3874⟩,⟨⟨Z936,Z6540,Z936,Z936⟩,⟨Z2145,(R (R Z7510 u21 21) u85 85),Z2145,Z2145⟩,Z3101,Z5120⟩,⟨⟨Z1348,(R Z7044 u74 74),Z1348,Z1348⟩,⟨(R u48 Z2351 48),(R (R Z7661 u21 21) u85 85),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3339,Z5373⟩,⟨⟨(R u32 Z1582 32),(R Z7154 u105 105),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R Z2574 u118 118),Z7837,(R Z2574 u118 118),(R Z2574 u118 118)⟩,Z3649,Z5745⟩⟩⟩,⟨⟨⟨⟨Z247,Z5816,Z247,Z247⟩,⟨(R u96 Z1654 96),(R (R (R Z7203 u21 21) u74 74) u85 85),(R u96 Z1654 96),(R u96 Z1654 96)⟩,(R Z2679 u115 115),Z3733⟩,⟨⟨(R (R Z644 u5 5) u9 9),(R (R Z6324 u77 77) u105 105),(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨Z1955,(R (R (R Z7432 u21 21) u77 77) u85 85),Z1955,Z1955⟩,(R (R Z2971 u50 50) u57 57),Z4854⟩,⟨⟨Z1095,(R Z6652 u105 105),Z1095,Z1095⟩,⟨Z2223,Z7562,Z2223,Z2223⟩,Z3157,Z5173⟩,⟨⟨(R u32 Z1430 32),Z7087,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2410 48),(R Z7689 u89 89),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3445,Z5501⟩⟩,⟨⟨⟨Z308,Z5866,Z308,Z308⟩,⟨(R (R Z1761 u66 66) u97 97),(R (R (R Z7234 u21 21) u74 74) u85 85),(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,(R u54 Z2743 54),Z3793⟩,⟨⟨Z740,(R Z6422 u105 105),Z740,Z740⟩,⟨Z2014,(R (R Z7454 u77 77) u105 105),Z2014,Z2014⟩,Z2998,Z5053⟩,⟨⟨Z1193,(R Z6903 u74 74),Z1193,Z1193⟩,⟨(R u112 Z2269 112),Z7608,(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3228,Z5240⟩,⟨⟨(R (R Z1514 u85 85) u89 89),(R (R Z7110 u21 21) u85 85),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u48 Z2466 48),(R Z7727 u89 89),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3515,Z5624⟩⟩,⟨⟨⟨(R u68 Z391 68),Z6114,(R u68 Z391 68),(R u68 Z391 68)⟩,⟨(R Z1844 u4 4),(R Z7269 u74 74),(R Z1844 u4 4),(R Z1844 u4 4)⟩,(R Z2810 u51 51),Z3858⟩,⟨⟨Z894,(R (R Z6478 u21 21) u85 85),Z894,Z894⟩,⟨(R u112 Z2058 112),(R (R Z7489 u21 21) u85 85),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3054,Z5071⟩,⟨⟨(R u96 Z1242 96),(R (R Z6980 u21 21) u85 85),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2319,(R (R Z7648 u21 21) u85 85),Z2319,Z2319⟩,(R u112 (R u96 Z3306 96) 112),Z5280⟩,⟨⟨(R u96 Z1557 96),Z7128,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2487 112),(R Z7779 u105 105),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3616,Z5707⟩⟩,⟨⟨⟨(R u75 Z548 75),(R Z6198 u74 74),(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R (R Z1897 u5 5) u33 33),(R Z7408 u77 77),(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,(R u54 Z2841 54),Z3879⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z6560,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z2156,(R Z7514 u89 89),Z2156,Z2156⟩,Z3108,Z5133⟩,⟨⟨(R (R Z1356 u74 74) u89 89),(R Z7050 u74 74),(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R u48 Z2364 48),(R (R Z7666 u21 21) u85 85),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3378,Z5395⟩,⟨⟨(R u96 Z1607 96),Z7160,(R u96 Z1607 96),(R u96 Z1607 96)⟩,Z2647,Z3658,Z5750⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z5759,(R u3 (R u1 Z101 1) 3),(R u3 (R u1 Z101 1) 3)⟩,⟨(R u32 Z1636 32),(R (R Z7188 u74 74) u77 77),(R u32 Z1636 32),(R u32 Z1636 32)⟩,Z2668,Z3668⟩,⟨⟨(R u75 (R Z563 u67 67) 75),(R Z6212 u74 74),(R u75 (R Z563 u67 67) 75),(R u75 (R Z563 u67 67) 75)⟩,⟨(R (R Z1920 u69 69) u97 97),(R Z7415 u77 77),(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,(R Z2892 u118 118),Z3884⟩,⟨⟨(R Z1010 u4 4),Z6598,(R Z1010 u4 4),(R Z1010 u4 4)⟩,⟨(R (R Z2184 u74 74) u105 105),(R Z7524 u105 105),(R (R Z2184 u74 74) u105 105),(R (R Z2184 u74 74) u105 105)⟩,(R Z3130 u57 57),Z5142⟩,⟨⟨Z1375,(R (R Z7071 u77 77) u89 89),Z1375,Z1375⟩,⟨(R u112 Z2385 112),(R (R (R Z7672 u21 21) u85 85) u105 105),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3399,Z5441⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z5835,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨Z1712,(R Z7211 u74 74),Z1712,Z1712⟩,(R u49 Z2692 49),Z3760⟩,⟨⟨Z679,(R Z6348 u77 77),Z679,Z679⟩,⟨(R Z1976 u118 118),(R (R Z7438 u77 77) u89 89),(R Z1976 u118 118),(R Z1976 u118 118)⟩,Z2984,Z4904⟩,⟨⟨(R (R Z1143 u85 85) u118 118),Z6696,(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨(R u75 Z2234 75),(R (R Z7570 u21 21) u85 85),(R u75 Z2234 75),(R u75 Z2234 75)⟩,(R u54 Z3175 54),Z5186⟩,⟨⟨(R u96 Z1450 96),Z7093,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2431 112),(R Z7696 u89 89),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3460,Z5540⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z5883,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u3 Z1783 3),(R (R Z7239 u74 74) u89 89),(R u3 Z1783 3),(R u3 Z1783 3)⟩,(R u54 Z2754 54),Z3821⟩,⟨⟨(R Z774 u77 77),(R (R (R Z6452 u21 21) u85 85) u89 89),(R Z774 u77 77),(R Z774 u77 77)⟩,⟨Z2022,(R Z7462 u77 77),Z2022,Z2022⟩,Z3031,Z5060⟩,⟨⟨(R u32 Z1206 32),(R (R Z6947 u21 21) u85 85),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u112 Z2281 112),(R (R (R Z7635 u21 21) u85 85) u89 89),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3248,Z5258⟩,⟨⟨(R u32 Z1520 32),(R (R Z7116 u21 21) u85 85),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2475 112),Z7744,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3559,Z5649⟩⟩,⟨⟨⟨Z475,Z6156,Z475,Z475⟩,⟨Z1852,(R Z7287 u74 74),Z1852,Z1852⟩,Z2823,Z3863⟩,⟨⟨Z920,(R (R Z6491 u21 21) u85 85),Z920,Z920⟩,⟨(R u112 Z2073 112),(R (R Z7502 u21 21) u85 85),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3073,Z5091⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z7024,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R (R Z2344 u77 77) u105 105),(R (R (R Z7653 u21 21) u85 85) u105 105),(R (R Z2344 u77 77) u105 105),(R (R Z2344 u77 77) u105 105)⟩,Z3324,Z5304⟩,⟨⟨(R u32 Z1574 32),Z7141,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),(R Z7799 u105 105),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115)⟩,Z3632,Z5731⟩⟩⟩,⟨⟨⟨⟨(R u68 Z186 68),Z5772,(R u68 Z186 68),(R u68 Z186 68)⟩,⟨(R u96 Z1647 96),(R (R Z7192 u74 74) u77 77),(R u96 Z1647 96),(R u96 Z1647 96)⟩,Z2672,Z3697⟩,⟨⟨(R Z591 u4 4),(R Z6226 u74 74),(R Z591 u4 4),(R Z591 u4 4)⟩,⟨(R u54 Z1927 54),(R (R (R Z7424 u21 21) u77 77) u85 85),(R u54 Z1927 54),(R u54 Z1927 54)⟩,Z2946,Z4757⟩,⟨⟨Z1019,Z6608,Z1019,Z1019⟩,⟨(R Z2188 u74 74),(R Z7532 u105 105),(R Z2188 u74 74),(R Z2188 u74 74)⟩,Z3140,Z5146⟩,⟨⟨(R u75 Z1403 75),(R Z7080 u77 77),(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨(R u48 Z2402 48),(R (R Z7677 u21 21) u85 85),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3420,Z5464⟩⟩,⟨⟨⟨Z293,Z5852,Z293,Z293⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R Z7224 u74 74),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,(R u113 Z2719 113),Z3764⟩,⟨⟨(R (R Z718 u74 74) u77 77),(R Z6374 u105 105),(R (R Z718 u74 74) u77 77),(R (R Z718 u74 74) u77 77)⟩,⟨Z1993,(R (R Z7443 u77 77) u89 89),Z1993,Z1993⟩,Z2990,Z4930⟩,⟨⟨(R Z1147 u118 118),Z6704,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R u48 Z2248 48),(R (R Z7575 u21 21) u85 85),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3194,Z5203⟩,⟨⟨Z1472,(R Z7100 u105 105),Z1472,Z1472⟩,⟨(R u112 Z2436 112),(R Z7706 u89 89),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3489,Z5586⟩⟩,⟨⟨⟨Z353,Z5951,Z353,Z353⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),(R Z7248 u74 74),(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,(R u54 (R Z2759 u50 50) 54),Z3831⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R (R Z6462 u21 21) u85 85),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u48 Z2032 48),(R (R Z7468 u77 77) u105 105),(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z3044,Z5064⟩,⟨⟨(R u32 Z1218 32),(R (R (R Z6971 u21 21) u85 85) u89 89),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2308,(R (R (R Z7640 u21 21) u85 85) u89 89),Z2308,Z2308⟩,Z3262,Z5262⟩,⟨⟨(R u32 Z1531 32),(R Z7120 u89 89),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2479 112),Z7768,(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3572,Z5671⟩⟩,⟨⟨⟨(R (R Z484 u2 2) u9 9),(R Z6180 u74 74),(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u68 Z1859 68),(R (R (R Z7399 u21 21) u77 77) u85 85),(R u68 Z1859 68),(R u68 Z1859 68)⟩,Z2833,Z3869⟩,⟨⟨(R (R Z932 u66 66) u81 81),(R Z6524 u89 89),(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R Z7506 u21 21) u85 85),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,Z3078,Z5104⟩,⟨⟨Z1317,(R (R (R Z7041 u21 21) u74 74) u85 85),Z1317,Z1317⟩,⟨Z2348,(R (R Z7658 u21 21) u85 85),Z2348,Z2348⟩,Z3333,Z5312⟩,⟨⟨(R u32 Z1579 32),Z7148,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u113 Z2556 113),(R Z7828 u105 105),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3639,Z5742⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z190 u66 66) u67 67) 68),Z5794,(R u68 (R (R Z190 u66 66) u67 67) 68),(R u68 (R (R Z190 u66 66) u67 67) 68)⟩,⟨(R u96 Z1651 96),(R (R Z7198 u74 74) u77 77),(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R Z2676 u115 115),Z3704⟩,⟨⟨Z628,(R (R Z6306 u77 77) u89 89),Z628,Z628⟩,⟨(R u54 Z1943 54),(R (R (R Z7428 u21 21) u77 77) u85 85),(R u54 Z1943 54),(R u54 Z1943 54)⟩,Z2965,Z4779⟩,⟨⟨(R u68 Z1029 68),(R Z6632 u105 105),(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨Z2201,Z7543,Z2201,Z2201⟩,Z3154,Z5160⟩,⟨⟨(R u32 Z1420 32),(R Z7084 u89 89),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2407 48),(R (R Z7686 u21 21) u85 85),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3436,Z5484⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z5862,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨Z1752,(R (R (R Z7230 u21 21) u74 74) u85 85),Z1752,Z1752⟩,(R u54 Z2737 54),Z3771⟩,⟨⟨(R Z723 u74 74),Z6392,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z2004,(R Z7450 u77 77),Z2004,Z2004⟩,Z2995,Z5005⟩,⟨⟨Z1173,(R (R Z6889 u21 21) u85 85),Z1173,Z1173⟩,⟨(R u48 Z2259 48),(R (R Z7581 u89 89) u105 105),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3222,Z5224⟩,⟨⟨Z1485,(R (R (R Z7107 u21 21) u85 85) u89 89),Z1485,Z1485⟩,⟨(R u48 Z2461 48),(R (R Z7712 u89 89) u105 105),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3510,Z5608⟩⟩,⟨⟨⟨(R Z378 u4 4),Z6092,(R Z378 u4 4),(R Z378 u4 4)⟩,⟨Z1821,(R Z7259 u74 74),Z1821,Z1821⟩,Z2797,Z3848⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R (R (R Z6468 u21 21) u85 85) u105 105),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u48 Z2047 48),(R Z7477 u77 77),(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R Z3050 u115 115),Z5068⟩,⟨⟨(R u96 Z1235 96),(R (R Z6976 u21 21) u85 85),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2313,(R (R Z7644 u21 21) u85 85),Z2313,Z2313⟩,(R u48 (R u32 Z3283 32) 48),Z5266⟩,⟨⟨(R u32 Z1535 32),(R Z7125 u89 89),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2483 112),Z7775,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3613,Z5704⟩⟩,⟨⟨⟨(R u75 (R u73 Z542 73) 75),(R (R Z6192 u74 74) u89 89),(R u75 (R u73 Z542 73) 75),(R u75 (R u73 Z542 73) 75)⟩,⟨(R Z1892 u33 33),(R Z7403 u77 77),(R Z1892 u33 33),(R Z1892 u33 33)⟩,(R Z2838 u115 115),Z3875⟩,⟨⟨Z967,(R Z6544 u105 105),Z967,Z967⟩,⟨Z2146,(R (R Z7511 u21 21) u85 85),Z2146,Z2146⟩,Z3103,Z5122⟩,⟨⟨Z1351,(R (R Z7046 u74 74) u105 105),Z1351,Z1351⟩,⟨(R u48 Z2352 48),(R (R Z7663 u21 21) u85 85),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3341,Z5381⟩,⟨⟨(R u96 Z1603 96),(R Z7155 u105 105),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2628,Z7849,Z2628,Z2628⟩,Z3652,Z5746⟩⟩⟩,⟨⟨⟨⟨Z261,Z5819,Z261,Z261⟩,⟨(R u96 Z1655 96),(R (R Z7204 u74 74) u89 89),(R u96 Z1655 96),(R u96 Z1655 96)⟩,Z2681,Z3735⟩,⟨⟨Z671,(R Z6328 u77 77),Z671,Z671⟩,⟨Z1957,(R (R (R Z7433 u21 21) u77 77) u85 85),Z1957,Z1957⟩,Z2978,Z4858⟩,⟨⟨(R u54 Z1114 54),Z6664,(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨(R u75 Z2224 75),Z7566,(R u75 Z2224 75),(R u75 Z2224 75)⟩,Z3158,Z5178⟩,⟨⟨(R u32 Z1431 32),(R Z7088 u105 105),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2411 48),(R (R Z7690 u89 89) u105 105),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3446,Z5502⟩⟩,⟨⟨⟨Z309,Z5867,Z309,Z309⟩,⟨(R (R Z1762 u66 66) u97 97),(R (R (R Z7235 u21 21) u74 74) u85 85),(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,(R u54 Z2744 54),Z3794⟩,⟨⟨(R Z745 u11 11),Z6436,(R Z745 u11 11),(R Z745 u11 11)⟩,⟨Z2015,(R Z7457 u77 77),Z2015,Z2015⟩,Z2999,Z5056⟩,⟨⟨(R Z1195 u85 85),(R (R (R Z6905 u21 21) u74 74) u85 85),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u112 Z2273 112),(R Z7614 u105 105),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3233,Z5242⟩,⟨⟨(R (R Z1515 u77 77) u89 89),(R (R (R Z7111 u21 21) u85 85) u105 105),(R (R Z1515 u77 77) u89 89),(R (R Z1515 u77 77) u89 89)⟩,⟨(R u48 Z2467 48),(R Z7729 u89 89),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3536,Z5628⟩⟩,⟨⟨⟨(R u68 Z392 68),Z6118,(R u68 Z392 68),(R u68 Z392 68)⟩,⟨Z1845,(R Z7271 u74 74),Z1845,Z1845⟩,Z2815,Z3859⟩,⟨⟨(R (R Z905 u17 17) u50 50),(R (R Z6480 u21 21) u85 85),(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R u112 Z2061 112),(R Z7490 u89 89),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3055,Z5072⟩,⟨⟨(R u96 Z1245 96),(R (R Z6981 u21 21) u85 85),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2329,(R (R Z7649 u21 21) u85 85),Z2329,Z2329⟩,(R u112 (R u96 Z3309 96) 112),Z5287⟩,⟨⟨(R u96 Z1558 96),(R Z7130 u105 105),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R Z7781 u105 105),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩,Z3617,Z5712⟩⟩,⟨⟨⟨(R u75 (R u73 Z550 73) 75),(R Z6200 u74 74),(R u75 (R u73 Z550 73) 75),(R u75 (R u73 Z550 73) 75)⟩,⟨Z1899,(R Z7409 u77 77),Z1899,Z1899⟩,Z2865,Z3880⟩,⟨⟨Z989,Z6564,Z989,Z989⟩,⟨Z2159,(R (R Z7515 u89 89) u105 105),Z2159,Z2159⟩,Z3109,Z5137⟩,⟨⟨(R (R Z1357 u74 74) u89 89),(R Z7051 u74 74),(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨(R u112 Z2375 112),(R (R (R Z7667 u21 21) u85 85) u105 105),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3380,Z5414⟩,⟨⟨(R u96 Z1608 96),Z7167,(R u96 Z1608 96),(R u96 Z1608 96)⟩,Z2648,Z3660,Z5751⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z104 1) 3),Z5760,(R u3 (R u1 Z104 1) 3),(R u3 (R u1 Z104 1) 3)⟩,⟨(R u32 Z1642 32),(R (R Z7189 u74 74) u77 77),(R u32 Z1642 32),(R u32 Z1642 32)⟩,Z2669,Z3670⟩,⟨⟨Z565,(R Z6218 u74 74),Z565,Z565⟩,⟨(R (R Z1922 u69 69) u97 97),(R (R Z7416 u77 77) u105 105),(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,(R u113 Z2921 113),Z3885⟩,⟨⟨(R Z1014 u4 4),(R Z6602 u105 105),(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨(R (R Z2185 u74 74) u105 105),Z7527,(R (R Z2185 u74 74) u105 105),(R (R Z2185 u74 74) u105 105)⟩,(R Z3131 u57 57),Z5143⟩,⟨⟨(R Z1383 u11 11),(R Z7072 u77 77),(R Z1383 u11 11),(R Z1383 u11 11)⟩,⟨(R u112 Z2387 112),(R (R Z7674 u21 21) u85 85),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3412,Z5453⟩⟩,⟨⟨⟨Z287,Z5837,Z287,Z287⟩,⟨Z1723,(R Z7212 u74 74),Z1723,Z1723⟩,(R u49 Z2693 49),Z3761⟩,⟨⟨Z688,(R (R Z6354 u21 21) u85 85),Z688,Z688⟩,⟨Z1977,(R (R Z7440 u77 77) u89 89),Z1977,Z1977⟩,Z2985,Z4910⟩,⟨⟨(R (R Z1144 u85 85) u118 118),Z6698,(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,⟨(R u75 Z2235 75),(R (R (R Z7571 u21 21) u85 85) u105 105),(R u75 Z2235 75),(R u75 Z2235 75)⟩,(R u54 Z3176 54),Z5189⟩,⟨⟨(R u96 Z1452 96),(R (R Z7095 u21 21) u85 85),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2432 112),(R Z7697 u89 89),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3462,Z5541⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),(R Z5887 u74 74),(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R (R Z1786 u33 33) u51 51),(R (R Z7240 u74 74) u89 89),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,(R u54 (R Z2755 u50 50) 54),Z3823⟩,⟨⟨Z777,(R (R Z6454 u21 21) u85 85),Z777,Z777⟩,⟨Z2024,(R Z7464 u77 77),Z2024,Z2024⟩,Z3032,Z5061⟩,⟨⟨(R u32 Z1209 32),Z6953,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2285 112),(R (R (R (R Z7636 u21 21) u85 85) u89 89) u105 105),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3258,Z5259⟩,⟨⟨(R u32 Z1521 32),(R (R Z7117 u21 21) u85 85),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2476 112),Z7746,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3560,Z5652⟩⟩,⟨⟨⟨Z478,Z6158,Z478,Z478⟩,⟨(R u68 Z1853 68),(R Z7289 u74 74),(R u68 Z1853 68),(R u68 Z1853 68)⟩,Z2827,Z3864⟩,⟨⟨Z922,(R (R Z6492 u21 21) u85 85),Z922,Z922⟩,⟨(R (R Z2105 u9 9) u33 33),(R (R Z7503 u21 21) u85 85),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,Z3074,Z5097⟩,⟨⟨Z1307,(R (R Z7038 u74 74) u77 77),Z1307,Z1307⟩,⟨(R Z2345 u77 77),(R (R Z7654 u21 21) u85 85),(R Z2345 u77 77),(R Z2345 u77 77)⟩,Z3326,Z5305⟩,⟨⟨(R u32 Z1575 32),Z7142,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u113 Z2550 113),Z7812,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3633,Z5733⟩⟩⟩,⟨⟨⟨⟨(R u68 Z187 68),Z5785,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨(R u96 Z1648 96),(R (R Z7194 u74 74) u77 77),(R u96 Z1648 96),(R u96 Z1648 96)⟩,Z2673,Z3699⟩,⟨⟨(R u75 (R u68 Z600 68) 75),(R Z6294 u77 77),(R u75 (R u68 Z600 68) 75),(R u75 (R u68 Z600 68) 75)⟩,⟨(R u54 Z1930 54),(R (R (R Z7425 u21 21) u77 77) u85 85),(R u54 Z1930 54),(R u54 Z1930 54)⟩,Z2958,Z4761⟩,⟨⟨Z1024,Z6620,Z1024,Z1024⟩,⟨Z2189,Z7535,Z2189,Z2189⟩,Z3143,Z5147⟩,⟨⟨(R u75 Z1406 75),(R Z7081 u77 77),(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨(R u48 Z2403 48),(R (R Z7682 u21 21) u85 85),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3432,Z5466⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z5855,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R (R Z7227 u21 21) u74 74) u85 85) u89 89),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,(R u113 Z2724 113),Z3765⟩,⟨⟨(R (R Z719 u74 74) u77 77),Z6380,(R (R Z719 u74 74) u77 77),(R (R Z719 u74 74) u77 77)⟩,⟨Z1996,(R Z7444 u77 77),Z1996,Z1996⟩,Z2991,Z4932⟩,⟨⟨Z1148,Z6710,Z1148,Z1148⟩,⟨(R u48 Z2249 48),(R (R Z7576 u21 21) u85 85),(R u48 Z2249 48),(R u48 Z2249 48)⟩,(R Z3208 u118 118),Z5211⟩,⟨⟨Z1476,Z7103,Z1476,Z1476⟩,⟨(R u112 Z2437 112),(R Z7709 u89 89),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3493,Z5591⟩⟩,⟨⟨⟨Z357,(R Z6044 u77 77),Z357,Z357⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R Z7250 u74 74) u105 105),(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,Z2787,Z3832⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R (R Z6464 u21 21) u85 85),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u48 Z2038 48),(R (R Z7470 u77 77) u105 105),(R u48 Z2038 48),(R u48 Z2038 48)⟩,(R Z3046 u115 115),Z5065⟩,⟨⟨(R u32 Z1219 32),(R (R Z6972 u21 21) u85 85),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2310,(R (R (R Z7641 u21 21) u85 85) u89 89),Z2310,Z2310⟩,Z3264,Z5263⟩,⟨⟨(R u32 Z1532 32),(R (R Z7121 u89 89) u105 105),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2480 112),(R Z7769 u105 105),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3578,Z5679⟩⟩,⟨⟨⟨(R Z485 u2 2),(R (R (R Z6186 u21 21) u74 74) u85 85),(R Z485 u2 2),(R Z485 u2 2)⟩,⟨(R u68 Z1860 68),(R (R Z7400 u77 77) u89 89),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R Z2834 u115 115),Z3870⟩,⟨⟨(R (R Z933 u66 66) u81 81),(R Z6528 u89 89),(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨Z2136,(R (R Z7508 u21 21) u85 85),Z2136,Z2136⟩,Z3080,Z5110⟩,⟨⟨Z1327,(R (R Z7042 u74 74) u89 89),Z1327,Z1327⟩,⟨(R u48 Z2349 48),(R (R Z7659 u21 21) u85 85),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3335,Z5362⟩,⟨⟨(R u32 Z1580 32),Z7149,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u113 Z2557 113),(R Z7829 u105 105),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3641,Z5743⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z191 u66 66) u67 67) 68),Z5813,(R u68 (R (R Z191 u66 66) u67 67) 68),(R u68 (R (R Z191 u66 66) u67 67) 68)⟩,⟨(R u96 Z1652 96),(R (R Z7199 u74 74) u77 77),(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R Z2677 u115 115),Z3706⟩,⟨⟨Z634,(R Z6314 u77 77),Z634,Z634⟩,⟨Z1951,(R (R (R Z7430 u21 21) u77 77) u85 85),Z1951,Z1951⟩,(R (R Z2968 u50 50) u57 57),Z4831⟩,⟨⟨(R u68 Z1031 68),(R Z6644 u105 105),(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨Z2203,(R Z7548 u105 105),Z2203,Z2203⟩,Z3155,Z5164⟩,⟨⟨(R u32 Z1425 32),Z7085,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2408 48),(R (R Z7687 u21 21) u85 85),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3437,Z5486⟩⟩,⟨⟨⟨Z300,Z5864,Z300,Z300⟩,⟨Z1755,(R (R (R (R Z7231 u21 21) u74 74) u85 85) u105 105),Z1755,Z1755⟩,(R u54 Z2738 54),Z3773⟩,⟨⟨Z738,(R (R Z6402 u21 21) u85 85),Z738,Z738⟩,⟨Z2006,(R Z7451 u77 77),Z2006,Z2006⟩,Z2996,Z5007⟩,⟨⟨(R Z1174 u21 21),Z6895,(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R u48 Z2260 48),(R Z7584 u89 89),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3225,Z5230⟩,⟨⟨(R Z1490 u21 21),(R (R Z7108 u21 21) u85 85),(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u48 Z2462 48),(R (R Z7717 u89 89) u105 105),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3512,Z5610⟩⟩,⟨⟨⟨(R Z379 u4 4),(R Z6102 u74 74),(R Z379 u4 4),(R Z379 u4 4)⟩,⟨Z1832,(R Z7262 u74 74),Z1832,Z1832⟩,Z2807,Z3849⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R (R Z6470 u21 21) u85 85),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u48 Z2048 48),(R Z7483 u77 77),(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R Z3051 u115 115),Z5069⟩,⟨⟨(R u96 Z1236 96),(R (R Z6978 u21 21) u85 85),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2314,(R (R (R Z7645 u21 21) u85 85) u105 105),Z2314,Z2314⟩,(R u48 (R u32 Z3284 32) 48),Z5267⟩,⟨⟨(R u96 Z1549 96),(R Z7126 u89 89),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2484 112),(R Z7776 u105 105),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3614,Z5705⟩⟩,⟨⟨⟨(R u75 Z544 75),(R Z6194 u74 74),(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R (R Z1894 u5 5) u33 33),(R (R Z7404 u77 77) u105 105),(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,(R Z2839 u115 115),Z3877⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z6548,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z2151,(R Z7512 u89 89),Z2151,Z2151⟩,Z3104,Z5126⟩,⟨⟨(R (R Z1354 u74 74) u89 89),(R Z7047 u74 74),(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R u48 Z2360 48),(R (R Z7664 u21 21) u85 85),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3372,Z5389⟩,⟨⟨(R u96 Z1605 96),(R Z7156 u105 105),(R u96 Z1605 96),(R u96 Z1605 96)⟩,Z2645,Z3654,Z5748⟩⟩⟩,⟨⟨⟨⟨Z262,Z5832,Z262,Z262⟩,⟨(R u96 Z1656 96),(R Z7205 u74 74),(R u96 Z1656 96),(R u96 Z1656 96)⟩,(R u54 (R u49 Z2682 49) 54),Z3756⟩,⟨⟨Z676,(R Z6338 u77 77),Z676,Z676⟩,⟨Z1959,(R (R Z7434 u77 77) u89 89),Z1959,Z1959⟩,Z2979,Z4875⟩,⟨⟨Z1133,Z6668,Z1133,Z1133⟩,⟨(R u75 Z2225 75),(R (R (R Z7567 u21 21) u85 85) u89 89),(R u75 Z2225 75),(R u75 Z2225 75)⟩,(R u54 Z3163 54),Z5183⟩,⟨⟨(R u32 Z1432 32),Z7089,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2428 112),(R Z7691 u89 89),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3447,Z5505⟩⟩,⟨⟨⟨Z310,Z5870,Z310,Z310⟩,⟨(R (R Z1763 u66 66) u97 97),(R (R (R Z7236 u21 21) u74 74) u85 85),(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,(R u54 Z2748 54),Z3810⟩,⟨⟨(R Z746 u11 11),Z6444,(R Z746 u11 11),(R Z746 u11 11)⟩,⟨Z2016,(R Z7458 u77 77),Z2016,Z2016⟩,Z3009,Z5057⟩,⟨⟨(R Z1196 u85 85),(R Z6911 u74 74),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u112 Z2274 112),Z7628,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3234,Z5247⟩,⟨⟨(R (R Z1516 u77 77) u85 85),(R (R Z7112 u21 21) u85 85),(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,⟨(R u48 Z2471 48),Z7738,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3542,Z5633⟩⟩,⟨⟨⟨Z403,(R (R Z6124 u21 21) u85 85),Z403,Z403⟩,⟨Z1846,(R (R Z7272 u74 74) u105 105),Z1846,Z1846⟩,Z2817,Z3860⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R (R Z6484 u21 21) u85 85),(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u112 Z2064 112),Z7497,(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3056,Z5077⟩,⟨⟨Z1255,(R Z6984 u89 89),Z1255,Z1255⟩,⟨Z2335,(R (R Z7650 u21 21) u85 85),Z2335,Z2335⟩,(R u112 (R u96 Z3310 96) 112),Z5293⟩,⟨⟨(R u96 Z1559 96),Z7136,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u113 Z2507 113),Z7791,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3618,Z5720⟩⟩,⟨⟨⟨(R u75 (R u73 Z551 73) 75),(R Z6202 u74 74),(R u75 (R u73 Z551 73) 75),(R u75 (R u73 Z551 73) 75)⟩,⟨Z1900,(R Z7410 u77 77),Z1900,Z1900⟩,(R Z2887 u118 118),Z3881⟩,⟨⟨Z993,Z6572,Z993,Z993⟩,⟨Z2176,(R Z7518 u89 89),Z2176,Z2176⟩,Z3115,Z5139⟩,⟨⟨(R (R Z1358 u74 74) u89 89),(R Z7052 u74 74),(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨(R u112 Z2376 112),(R (R (R Z7669 u21 21) u85 85) u105 105),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3394,Z5417⟩,⟨⟨(R u32 Z1628 32),Z7168,(R u32 Z1628 32),(R u32 Z1628 32)⟩,(R (R Z2649 u50 50) u51 51),Z3661,Z5752⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u68 Z184 68),Z5764,(R u68 Z184 68),(R u68 Z184 68)⟩,⟨(R u96 Z1643 96),(R (R (R (R Z7190 u21 21) u74 74) u77 77) u85 85),(R u96 Z1643 96),(R u96 Z1643 96)⟩,Z2670,Z3680⟩,⟨⟨(R Z588 u11 11),(R Z6222 u74 74),(R Z588 u11 11),(R Z588 u11 11)⟩,⟨(R (R Z1923 u69 69) u97 97),(R Z7422 u77 77),(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,(R u113 Z2924 113),Z3886⟩,⟨⟨(R Z1015 u4 4),(R Z6604 u105 105),(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨(R (R Z2186 u74 74) u105 105),Z7528,(R (R Z2186 u74 74) u105 105),(R (R Z2186 u74 74) u105 105)⟩,Z3133,Z5144⟩,⟨⟨(R Z1385 u11 11),(R Z7074 u77 77),(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨(R u112 Z2388 112),(R (R Z7675 u21 21) u85 85),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3417,Z5459⟩⟩,⟨⟨⟨Z288,Z5848,Z288,Z288⟩,⟨(R (R Z1733 u33 33) u50 50),(R (R (R Z7215 u21 21) u74 74) u85 85),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,(R u49 Z2698 49),Z3762⟩,⟨⟨Z695,(R (R Z6356 u21 21) u85 85),Z695,Z695⟩,⟨Z1989,(R (R Z7441 u77 77) u89 89),Z1989,Z1989⟩,Z2988,Z4916⟩,⟨⟨(R (R Z1145 u85 85) u118 118),Z6700,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨(R Z2236 u105 105),(R (R Z7572 u21 21) u85 85),(R Z2236 u105 105),(R Z2236 u105 105)⟩,Z3181,Z5192⟩,⟨⟨(R u96 Z1457 96),Z7098,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2433 112),(R (R Z7698 u89 89) u105 105),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3465,Z5564⟩⟩,⟨⟨⟨(R Z351 u67 67),(R (R Z5906 u21 21) u85 85),(R Z351 u67 67),(R Z351 u67 67)⟩,⟨Z1796,(R (R (R Z7241 u74 74) u89 89) u105 105),Z1796,Z1796⟩,(R u54 (R Z2756 u50 50) 54),Z3829⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R (R Z6456 u21 21) u85 85),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z2025,(R Z7465 u77 77),Z2025,Z2025⟩,Z3035,Z5062⟩,⟨⟨(R u32 Z1212 32),Z6955,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2295,(R (R (R Z7637 u21 21) u85 85) u89 89),Z2295,Z2295⟩,Z3260,Z5260⟩,⟨⟨(R u32 Z1522 32),(R Z7118 u89 89),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2477 112),Z7747,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3561,Z5658⟩⟩,⟨⟨⟨(R (R Z481 u2 2) u9 9),Z6162,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u68 Z1854 68),(R Z7290 u74 74),(R u68 Z1854 68),(R u68 Z1854 68)⟩,Z2828,Z3866⟩,⟨⟨Z927,(R (R Z6506 u89 89) u105 105),Z927,Z927⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R Z7504 u21 21) u85 85),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,Z3075,Z5100⟩,⟨⟨Z1315,(R Z7039 u74 74),Z1315,Z1315⟩,⟨(R (R Z2346 u77 77) u105 105),(R (R Z7656 u21 21) u85 85),(R (R Z2346 u77 77) u105 105),(R (R Z2346 u77 77) u105 105)⟩,Z3328,Z5306⟩,⟨⟨(R u32 Z1576 32),Z7143,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u113 Z2551 113),Z7815,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3635,Z5738⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z188 u66 66) u67 67) 68),Z5788,(R u68 (R (R Z188 u66 66) u67 67) 68),(R u68 (R (R Z188 u66 66) u67 67) 68)⟩,⟨(R u96 Z1649 96),(R (R (R Z7195 u74 74) u77 77) u105 105),(R u96 Z1649 96),(R u96 Z1649 96)⟩,Z2674,Z3701⟩,⟨⟨Z621,(R (R (R Z6302 u21 21) u77 77) u85 85),Z621,Z621⟩,⟨Z1931,(R (R (R Z7426 u21 21) u77 77) u85 85),Z1931,Z1931⟩,Z2959,Z4763⟩,⟨⟨(R u68 Z1025 68),Z6628,(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨Z2191,Z7536,Z2191,Z2191⟩,Z3152,Z5150⟩,⟨⟨(R Z1408 u89 89),Z7082,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u48 Z2404 48),(R (R Z7683 u21 21) u85 85),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3433,Z5473⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z5856,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨Z1749,(R (R (R Z7228 u21 21) u74 74) u85 85),Z1749,Z1749⟩,(R (R Z2731 u85 85) u118 118),Z3767⟩,⟨⟨(R (R Z720 u74 74) u77 77),Z6386,(R (R Z720 u74 74) u77 77),(R (R Z720 u74 74) u77 77)⟩,⟨Z1999,(R Z7445 u77 77),Z1999,Z1999⟩,Z2993,Z4998⟩,⟨⟨Z1167,Z6712,Z1167,Z1167⟩,⟨(R u48 Z2254 48),(R (R Z7577 u21 21) u85 85),(R u48 Z2254 48),(R u48 Z2254 48)⟩,(R Z3210 u118 118),Z5217⟩,⟨⟨Z1478,Z7104,Z1478,Z1478⟩,⟨(R u48 Z2457 48),(R Z7710 u89 89),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3495,Z5597⟩⟩,⟨⟨⟨(R Z375 u4 4),(R Z6076 u105 105),(R Z375 u4 4),(R Z375 u4 4)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),(R Z7257 u74 74),(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,Z2795,Z3842⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R (R (R Z6466 u21 21) u85 85) u105 105),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u48 Z2039 48),(R (R Z7471 u77 77) u105 105),(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R Z3047 u115 115),Z5066⟩,⟨⟨(R u32 Z1221 32),(R (R Z6973 u21 21) u85 85),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2311,(R (R (R Z7642 u21 21) u85 85) u89 89),Z2311,Z2311⟩,(R u48 (R u32 Z3274 32) 48),Z5264⟩,⟨⟨(R u32 Z1533 32),(R Z7122 u89 89),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2481 112),Z7770,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3579,Z5692⟩⟩,⟨⟨⟨(R u75 (R u73 Z539 73) 75),(R (R (R Z6188 u21 21) u74 74) u85 85),(R u75 (R u73 Z539 73) 75),(R u75 (R u73 Z539 73) 75)⟩,⟨Z1865,(R Z7401 u77 77),Z1865,Z1865⟩,(R Z2835 u115 115),Z3873⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z6536,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨Z2144,(R (R Z7509 u21 21) u85 85),Z2144,Z2144⟩,Z3081,Z5116⟩,⟨⟨Z1333,(R Z7043 u74 74),Z1333,Z1333⟩,⟨(R u48 Z2350 48),(R (R (R Z7660 u21 21) u85 85) u105 105),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3337,Z5368⟩,⟨⟨(R u32 Z1581 32),(R Z7152 u105 105),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u113 Z2558 113),(R Z7830 u105 105),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3644,Z5744⟩⟩⟩,⟨⟨⟨⟨(R u68 (R Z192 u67 67) 68),Z5815,(R u68 (R Z192 u67 67) 68),(R u68 (R Z192 u67 67) 68)⟩,⟨(R u96 Z1653 96),(R (R Z7200 u74 74) u77 77),(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R Z2678 u115 115),Z3708⟩,⟨⟨(R (R Z643 u5 5) u9 9),(R Z6320 u77 77),(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨Z1954,(R (R (R Z7431 u21 21) u77 77) u85 85),Z1954,Z1954⟩,(R (R Z2970 u50 50) u57 57),Z4848⟩,⟨⟨Z1037,(R Z6648 u105 105),Z1037,Z1037⟩,⟨Z2206,Z7561,Z2206,Z2206⟩,Z3156,Z5167⟩,⟨⟨(R u32 Z1426 32),Z7086,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2409 48),(R Z7688 u89 89),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3439,Z5490⟩⟩,⟨⟨⟨(R u3 Z305 3),Z5865,(R u3 Z305 3),(R u3 Z305 3)⟩,⟨(R (R Z1760 u66 66) u97 97),(R (R (R Z7232 u21 21) u74 74) u85 85),(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,(R u54 Z2742 54),Z3774⟩,⟨⟨Z739,(R (R Z6404 u21 21) u85 85),Z739,Z739⟩,⟨Z2007,(R Z7452 u77 77),Z2007,Z2007⟩,Z2997,Z5028⟩,⟨⟨Z1184,(R (R Z6902 u74 74) u77 77),Z1184,Z1184⟩,⟨(R u48 Z2261 48),Z7588,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3226,Z5236⟩,⟨⟨(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R Z7109 u21 21) u85 85),(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R (R Z1513 u77 77) u85 85) u89 89)⟩,⟨(R u48 Z2465 48),(R Z7719 u89 89),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3514,Z5618⟩⟩,⟨⟨⟨(R u68 Z380 68),(R Z6110 u77 77),(R u68 Z380 68),(R u68 Z380 68)⟩,⟨(R Z1843 u4 4),(R Z7266 u74 74),(R Z1843 u4 4),(R Z1843 u4 4)⟩,(R Z2808 u51 51),Z3854⟩,⟨⟨Z883,(R (R Z6472 u21 21) u85 85),Z883,Z883⟩,⟨(R u48 Z2050 48),(R Z7484 u77 77),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3052,Z5070⟩,⟨⟨(R u96 Z1238 96),(R (R Z6979 u21 21) u85 85),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2315,(R (R Z7646 u21 21) u85 85),Z2315,Z2315⟩,(R u112 (R u96 Z3300 96) 112),Z5272⟩,⟨⟨(R u96 Z1556 96),(R Z7127 u89 89),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2485 112),(R Z7778 u105 105),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3615,Z5706⟩⟩,⟨⟨⟨(R u75 Z545 75),(R Z6196 u74 74),(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R (R Z1896 u5 5) u33 33),(R Z7407 u77 77),(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,Z2840,Z3878⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z6558,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z2153,(R Z7513 u89 89),Z2153,Z2153⟩,Z3105,Z5127⟩,⟨⟨(R Z1355 u89 89),(R Z7049 u74 74),(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u48 Z2361 48),(R (R Z7665 u21 21) u85 85),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3375,Z5393⟩,⟨⟨(R u96 Z1606 96),(R Z7157 u105 105),(R u96 Z1606 96),(R u96 Z1606 96)⟩,Z2646,Z3656,Z5749⟩⟩⟩,⟨⟨⟨⟨Z263,Z5833,Z263,Z263⟩,⟨(R u96 Z1657 96),(R Z7206 u74 74),(R u96 Z1657 96),(R u96 Z1657 96)⟩,(R u54 (R u49 Z2686 49) 54),Z3758⟩,⟨⟨Z677,(R Z6344 u77 77),Z677,Z677⟩,⟨(R Z1971 u118 118),(R (R Z7436 u77 77) u89 89),(R Z1971 u118 118),(R Z1971 u118 118)⟩,Z2982,Z4900⟩,⟨⟨Z1138,Z6670,Z1138,Z1138⟩,⟨Z2232,(R (R Z7568 u21 21) u85 85),Z2232,Z2232⟩,Z3165,Z5184⟩,⟨⟨(R u96 Z1440 96),Z7091,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2429 112),(R Z7693 u89 89),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3449,Z5508⟩⟩,⟨⟨⟨Z336,Z5871,Z336,Z336⟩,⟨Z1765,(R (R (R Z7237 u21 21) u74 74) u85 85),Z1765,Z1765⟩,(R u54 Z2749 54),Z3813⟩,⟨⟨(R Z747 u11 11),Z6446,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨Z2018,(R Z7460 u77 77),Z2018,Z2018⟩,Z3018,Z5058⟩,⟨⟨(R Z1198 u85 85),(R Z6914 u74 74),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u112 Z2279 112),(R (R (R Z7633 u21 21) u85 85) u89 89),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3235,Z5253⟩,⟨⟨(R (R (R Z1517 u77 77) u85 85) u89 89),(R (R Z7114 u21 21) u85 85),(R (R (R Z1517 u77 77) u85 85) u89 89),(R (R (R Z1517 u77 77) u85 85) u89 89)⟩,⟨(R u112 Z2472 112),Z7740,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3553,Z5634⟩⟩,⟨⟨⟨Z471,(R Z6142 u105 105),Z471,Z471⟩,⟨(R u68 Z1848 68),(R Z7279 u74 74),(R u68 Z1848 68),(R u68 Z1848 68)⟩,Z2821,Z3861⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R (R Z6488 u21 21) u85 85),(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u112 Z2065 112),Z7498,(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3066,Z5083⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z7003,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R Z2342 u105 105),(R (R Z7651 u21 21) u85 85),(R Z2342 u105 105),(R Z2342 u105 105)⟩,Z3318,Z5298⟩,⟨⟨(R u96 Z1561 96),Z7137,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u113 Z2508 113),Z7794,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3619,Z5727⟩⟩,⟨⟨⟨(R u75 (R u73 Z554 73) 75),(R (R Z6208 u74 74) u105 105),(R u75 (R u73 Z554 73) 75),(R u75 (R u73 Z554 73) 75)⟩,⟨Z1905,(R (R (R Z7411 u21 21) u77 77) u85 85),Z1905,Z1905⟩,(R Z2890 u118 118),Z3882⟩,⟨⟨Z996,Z6580,Z996,Z996⟩,⟨Z2179,(R Z7519 u89 89),Z2179,Z2179⟩,Z3121,Z5140⟩,⟨⟨(R Z1359 u74 74),(R Z7068 u77 77),(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R u112 Z2377 112),(R (R (R Z7670 u21 21) u85 85) u105 105),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3395,Z5434⟩,⟨⟨(R u32 Z1629 32),Z7170,(R u32 Z1629 32),(R u32 Z1629 32)⟩,(R (R Z2650 u50 50) u51 51),Z3665,Z5757⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22647 ok22647)
