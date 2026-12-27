import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1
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
private def s14879 : Store4 := (node (node (node (node (node (lf 57349) (lf 1468220762757857351) (lf 3293515) (lf 738668411193950222)) (node (lf 96766755176584) (lf 1745045) (lf 927836092177694764) (lf 909808495569223700)) (node (lf 1384489) (lf 140203773485263) (lf 9076437670186895654920) (lf 9224471005331995918372)) (node (lf 134702859460773) (lf 140204578824383) (lf 9076870015751124008968) (lf 9076707920249398837318))) (node (node (lf 73735) (lf 181425459019851) (lf 3408241) (lf 7748524301755060109326)) (node (lf 3691241497) (lf 8255135827) (lf 981886984287633466) (lf 945846087204519972)) (node (lf 19998916652) (lf 16443662547) (lf 7453223270889304653832) (lf 1071972167417741350)) (node (lf 16510337207) (lf 3178761) (lf 9002677717688710758412) (lf 9076743951245441122378))) (node (node (lf 110512261111943) (lf 43435743043599) (lf 3473789) (lf 9224470993237368012814)) (node (lf 155037179789340) (lf 1990887) (lf 7895963155152276619294) (lf 7453376408669798318116)) (node (lf 3288719399) (lf 9372063017957968363734) (lf 909801896485994504) (lf 1071965570347876402)) (node (lf 1007675) (lf 3326235) (lf 76973062012940) (lf 1098993765584830546))) (node (node (lf 774704907479523466) (lf 185823505580115) (lf 981874339434151964) (lf 81371108524052)) (node (lf 29139809902597) (lf 66527500509225) (lf 7453115184498247565320) (lf 8781596025174830497828)) (node (lf 16174686381) (lf 9372081034555501134042) (lf 8781559980984648679432) (lf 134148204068914)) (node (lf 17114325151) (lf 3277107) (lf 76973062553612) (lf 17114325151)))) (node (node (node (lf 1204363) (lf 1035941177416278150) (lf 3195219) (lf 78072305205262)) (node (lf 46731190542357) (lf 65426781003847) (lf 1135001675037114412) (lf 81371109064724)) (node (lf 57727112241189) (lf 9372026984762365821102) (lf 7305577260705321746440) (lf 6979731494)) (node (lf 1098981675520925860) (lf 1056893) (lf 639588119879991308) (lf 108858899759174))) (node (node (lf 2617368583) (lf 1053955576194228362) (lf 3252619) (lf 909805197034340366)) (node (lf 1252030385236410374) (lf 137453652033738) (lf 1135019267223158860) (lf 1098968476816818212)) (node (lf 3020201997) (lf 2007157) (lf 8781388844198808289288) (lf 134148204068902)) (node (lf 12416622761) (lf 3211535) (lf 738667308058443788) (lf 1107996566927245386))) (node (node (lf 110512261243017) (lf 131405532717255) (lf 3539327) (lf 7453223277486374420500)) (node (lf 10478020867438799912972) (lf 133056612319394) (lf 9150422830154240180278) (lf 8781541981979301953572)) (node (lf 7449600047) (lf 113643749955258445950812216) (lf 1071931485487251464) (lf 111057654333490)) (node (lf 4094074925) (lf 3260711) (lf 891789696731332620) (lf 137447141638248))) (node (node (lf 1171471) (lf 981902380739747986) (lf 837759151492251678) (lf 891794094777843732)) (node (lf 3557138469) (lf 137454927306954) (lf 9002641686692668473352) (lf 1071946878650482724)) (node (lf 32439284441139) (lf 9372076526007534436538) (lf 945830695518486536) (lf 134148204101682)) (node (lf 1564849) (lf 3408193) (lf 1098955282677858316) (lf 1564849)))) (node (node (node (lf 872488965) (lf 57729259986953) (lf 3342675) (lf 909805195020877838)) (node (lf 46731190509573) (lf 135804116164807) (lf 900818892459933748) (lf 1125981278891212820)) (node (lf 101166882300068) (lf 111225898279995991999184944) (lf 666607518889443336) (lf 108858631045158)) (node (lf 1499191) (lf 3219847) (lf 666609713215078412) (lf 1126008766681907270))) (node (node (lf 4765048839) (lf 59928551710733) (lf 3187075) (lf 945833994321805326)) (node (lf 1677893641) (lf 2072789) (lf 1135026963804553306) (lf 909817289648783396)) (node (lf 97318390243469) (lf 68727329169461) (lf 74770146443272) (lf 134148204101670)) (node (lf 16711622825) (lf 3457297) (lf 738667311682322444) (lf 1107996566927278154))) (node (node (lf 900812294652502150) (lf 130855776895174) (lf 981874339165716504) (lf 8781388850795878055956)) (node (lf 12751986830) (lf 958573) (lf 1107975676205760545) (lf 7748542328248197529636)) (node (lf 3288719405) (lf 16712106168) (lf 891787499989942280) (lf 1126010965704917042)) (node (lf 12685107381) (lf 3244331) (lf 76973062111244) (lf 1126034055449444456))) (node (node (lf 7600842263877932630150) (lf 1744981) (lf 837761900606865448) (lf 81371108622356)) (node (lf 94569275629730) (lf 8389500973) (lf 6051171642093026263048) (lf 1071946878650515492)) (node (lf 1482805) (lf 14020102025499227553852) (lf 9076743914961557405704) (lf 1126030756914511922)) (node (lf 104466222612656) (lf 3211591) (lf 7453151216593801478158) (lf 104466222612656)))) (node (node (node (lf 2483134469) (lf 50033081294923) (lf 3244399) (lf 1071934784022134798)) (node (lf 810733705035423890) (lf 1794139) (lf 1080962877555081268) (lf 9224480003735157653524)) (node (lf 3959808045) (lf 16175186096) (lf 9224038644374604775432) (lf 111057654333478)) (node (lf 65424633258023) (lf 3318163) (lf 7748299120674179547148) (lf 945866979402203210))) (node (node (lf 1122313) (lf 13758980237) (lf 3309947) (lf 1098956382189453326)) (node (lf 3959676957) (lf 1135026967093543068) (lf 6715371531134182948888) (lf 1071946878650040356)) (node (lf 96768634421388) (lf 1135041812513849524) (lf 74774038757384) (lf 909835981346619442)) (node (lf 516155) (lf 3326231) (lf 9076536751577721241612) (lf 115455969525842))) (node (node (lf 1155085) (lf 5436416017) (lf 783715955829489692) (lf 81367216209940)) (node (lf 1351717) (lf 16040911047) (lf 6051162634893771505672) (lf 9076707901557701165092)) (node (lf 11879702673) (lf 68727731871803) (lf 9076689871766028861448) (lf 1108000964973576242)) (node (lf 17114325179) (lf 3391789) (lf 891789699013197836) (lf 9076897093423981297774))) (node (node (lf 79724190736521) (lf 14295916693) (lf 783720904101576748) (lf 7748524305053594992660)) (node (lf 1324087980348211239) (lf 1648379043718479918) (lf 7453124191697502322696) (lf 9003083054849314373668)) (node (lf 64324987412517) (lf 69827243729007) (lf 1098953083654569992) (lf 909835983359918150)) (node (lf 1736904) (lf 3342663) (lf 738668406764765198) (lf 1736904))))) (node (node (node (node (lf 17314136068) (lf 1468216364308684806) (lf 3342667) (lf 738668411462385678)) (node (lf 14161191059) (lf 16443416725) (lf 954857689941966892) (lf 909808495837659156)) (node (lf 26940786663461) (lf 140203773255855) (lf 6051198663690790535176) (lf 9224480012531250675748)) (node (lf 134702859460757) (lf 140204511772862) (lf 5460875833932270125068) (lf 9224281872839343685702))) (node (node (lf 2617319431) (lf 129207314800843) (lf 3457393) (lf 891790798524825614)) (node (lf 5838725145) (lf 8255135819) (lf 1080966176089964602) (lf 90166933110820)) (node (lf 19998916654) (lf 16846348531) (lf 7748371176069194350600) (lf 1098993765584617510)) (node (lf 1515577) (lf 3178765) (lf 9076464693983683182604) (lf 111057923014730))) (node (node (lf 92919001391241) (lf 61028197556239) (lf 3506557) (lf 738671705299648532)) (node (lf 155037179789342) (lf 1990891) (lf 7896017198347805163550) (lf 7748524313849688014884)) (node (lf 4228243495) (lf 9150697582724241866934) (lf 945830694041829384) (lf 1107994367903711282)) (node (lf 12752224443) (lf 3490077) (lf 1098955282677284876) (lf 9003083080138081812562))) (node (node (lf 918820095555379338) (lf 185823505596499) (lf 1080953531236483100) (lf 1098959680723795988)) (node (lf 3557105701) (lf 16846282987) (lf 7748263089678137262088) (lf 9076743930354720194596)) (node (lf 11879653521) (lf 9372081034555501002938) (lf 9002920909869565952008) (lf 135247849914418)) (node (lf 96718788214909369626001440) (lf 3309875) (lf 1071933684510949388) (lf 96718788214909369626001440)))) (node (node (node (lf 1335435) (lf 1035945575462789254) (lf 3227987) (lf 78072573640718)) (node (lf 29138736029701) (lf 5839151175) (lf 810743601377476654) (lf 1071938082557460500)) (node (lf 57727112241161) (lf 9372026984762097385646) (lf 7453151213295266594824) (lf 7248166950)) (node (lf 1098981675520925844) (lf 1056881) (lf 639588120148426764) (lf 1071965570348154950))) (node (node (lf 4764852231) (lf 1053962173263995018) (lf 3277175) (lf 909805197302775822)) (node (lf 1252047979033067526) (lf 1794261) (lf 981901277938794580) (lf 1107975676205776932)) (node (lf 7315234853) (lf 68727597867093) (lf 9002749773083725561864) (lf 135247849914406)) (node (lf 12416622745) (lf 3244303) (lf 7305649320498383061004) (lf 1126010965705162826))) (node (node (lf 756688309946753158) (lf 113813078204559) (lf 810737552788455440) (lf 7748371182666264117268)) (node (lf 1302559) (lf 893033) (lf 8043735281518988918842) (lf 9002902910864219226148)) (node (lf 7449468943) (lf 136905775554745) (lf 1107960283043086344) (lf 111057922768946)) (node (lf 8389107765) (lf 3309863) (lf 909804095509250060) (lf 1099009158747635816))) (node (node (lf 9961593105863934074886) (lf 1089988771796639890) (lf 981874339568369694) (lf 909808493555761172)) (node (lf 3020201989) (lf 7584194637) (lf 9076428662987640897544) (lf 1098968476817358884)) (node (lf 168228903354419) (lf 2072701) (lf 945830695786921992) (lf 135247849947186)) (node (lf 1548473) (lf 3473729) (lf 6051198666989325418510) (lf 1548473)))) (node (node (node (lf 1409359877) (lf 13490512009) (lf 3318163) (lf 945833992576712718)) (node (lf 46732801187861) (lf 16510542034) (lf 918833290969448500) (lf 1098959680724369428)) (node (lf 96768365985928) (lf 111225898279995991998988336) (lf 8781316786604770230280) (lf 108858899480614)) (node (lf 31339772796967) (lf 3227907) (lf 666609714020384780) (lf 1098987168515063878))) (node (node (lf 9597689991) (lf 1495254455284244492) (lf 3219847) (lf 9224317870850037137422)) (node (lf 12349284500) (lf 1745053) (lf 1144034163059310682) (lf 945846087204618276)) (node (lf 103915460010125) (lf 1135043461982863572) (lf 891787497707978760) (lf 135247849947174)) (node (lf 16711622809) (lf 3211543) (lf 738667311950757900) (lf 1126010965705195594))) (node (node (lf 9597722763) (lf 130855776895118) (lf 734173611149213724) (lf 9002749779680795328532)) (node (lf 270365) (lf 892965) (lf 137447141163041) (lf 909817291662245924)) (node (lf 7583703087) (lf 2056315) (lf 891787500258377736) (lf 115455700910130)) (node (lf 12685107373) (lf 3260715) (lf 1071933684510507020) (lf 1126035154961088616))) (node (node (lf 7600842271574514024582) (lf 64327135158293) (lf 954855490918711336) (lf 1071938082557018132)) (node (lf 98967322140834) (lf 7315497005) (lf 639585916427550728) (lf 1098968476817391652)) (node (lf 64325255864371) (lf 14020102025498824900668) (lf 9224317867551502254088) (lf 1108019656671526962)) (node (lf 14295867593) (lf 3227975) (lf 666610817155891214) (lf 14295867593)))) (node (node (node (lf 2483200005) (lf 1486237360290627659) (lf 3285391) (lf 1098956382189010958)) (node (lf 954848893111279762) (lf 67626341195859) (lf 1116991674574110772) (lf 90163309232164)) (node (lf 163831125229612) (lf 1974448) (lf 738665108229881864) (lf 111057922768934)) (node (lf 7986405427) (lf 3326211) (lf 666609717644263436) (lf 945866979670638666))) (node (node (lf 22541129293829) (lf 1679501) (lf 3342715) (lf 1107963581578412046)) (node (lf 6107160605) (lf 6376087631) (lf 7895963151853741735960) (lf 1098968476816916516)) (node (lf 103365905588364) (lf 1684412239320891446) (lf 1071931485487153160) (lf 945864778902454322)) (node (lf 483379) (lf 3244315) (lf 9224110704167666089996) (lf 1071972167417921618))) (node (node (lf 42334217805837) (lf 1728595) (lf 810737553593761820) (lf 891794094777745428)) (node (lf 29140078370853) (lf 16577781959) (lf 630578717172793352) (lf 9224281854147646013476)) (node (lf 16174686383) (lf 69827243499579) (lf 7748542312855034740744) (lf 1126015363751493682)) (node (lf 17114325175) (lf 3506477) (lf 891789699281633292) (lf 17114325175))) (node (node (lf 97316511015053) (lf 16443416787) (lf 810742501865848876) (lf 891794097059708948)) (node (lf 1324083581899038726) (lf 1648386740299874350) (lf 639585920856735752) (lf 9076870031144286797860)) (node (lf 64324987412501) (lf 115457138711704186634616894) (lf 1107960283043528712) (lf 909835983628353606)) (node (lf 1736908) (lf 3195211) (lf 738668407570071566) (lf 1736908))))) (node (node (node (node (lf 1204359) (lf 1468220762355195910) (lf 3490125) (lf 9002749776382260445198)) (node (lf 14094074003) (lf 16443416725) (lf 981879287706239020) (lf 8781559987581718446100)) (node (lf 31338833174565) (lf 9372026984762366017742) (lf 666607514191822856) (lf 108856349179942)) (node (lf 134702322458773) (lf 140204511707326) (lf 6051171644292049518604) (lf 945864780378947654))) (node (node (lf 4764803079) (lf 1053962173398221003) (lf 3482023) (lf 891790798793261070)) (node (lf 5838921753) (lf 16846119123) (lf 1135009371618508858) (lf 90167201546276)) (node (lf 1417261) (lf 16577880275) (lf 738665112659066888) (lf 7248609318)) (node (lf 12416639129) (lf 3244301) (lf 9224038646573628030988) (lf 1071967769371410506))) (node (node (lf 110511187435657) (lf 61028197523471) (lf 3539325) (lf 738671706104954900)) (node (lf 1286173) (lf 1925283) (lf 7896026211044618059816) (lf 891802893152731172)) (node (lf 3154436111) (lf 9372058511608756486326) (lf 74773770420232) (lf 1126008766681628722)) (node (lf 16778756283) (lf 3211559) (lf 1107962482066243596) (lf 130849266565224))) (node (node (lf 918828891648401546) (lf 120410819158163) (lf 1134996726765027356) (lf 1107966880112754708)) (node (lf 2751766533) (lf 16040943819) (lf 630578721601978376) (lf 9224317882944665042980)) (node (lf 16174686377) (lf 9372081034554964132026) (lf 9076707886164538376200) (lf 137447141605426)) (node (lf 1564861) (lf 3326259) (lf 1098955282677825548) (lf 1564861)))) (node (node (node (lf 1335443) (lf 1035945575865442438) (lf 3277139) (lf 1098956382188912654)) (node (lf 46730922074117) (lf 7986667603) (lf 819754099167117364) (lf 1098959680724336660)) (node (lf 57727112224777) (lf 9372022478413690945710) (lf 7748299118475156291592) (lf 135247849472038)) (node (lf 1098979476296204436) (lf 3162371) (lf 9002650696090946486284) (lf 1098987168515031110))) (node (node (lf 319495) (lf 1053962173398212746) (lf 3309943) (lf 9002920913168100835342)) (node (lf 1252047979033116678) (lf 1794253) (lf 1135023665269669972) (lf 1125990074983694372)) (node (lf 7315234829) (lf 66528305913909) (lf 9076536749378697986056) (lf 137447141605414)) (node (lf 16711622837) (lf 3293455) (lf 7453223273088327909388) (lf 1071967769371443274))) (node (node (lf 900803498022609030) (lf 131405532717199) (lf 810737553325326360) (lf 738671709728833556)) (node (lf 253967) (lf 958569) (lf 738671705165406228) (lf 9076689887159191650340)) (node (lf 61026049777679) (lf 16712122612) (lf 7453376393276635529224) (lf 1071967769371164722)) (node (lf 8389107757) (lf 3326247) (lf 945832893065084940) (lf 1108016358136594536))) (node (node (lf 9961593105864873598982) (lf 1089990970819895442) (lf 774711505823563816) (lf 945837291111596052)) (node (lf 3557072901) (lf 7584194605) (lf 9224002615577585745928) (lf 1107975676206317604)) (node (lf 168229171789875) (lf 68727732084845) (lf 8781596009781667708936) (lf 137447141638194)) (node (lf 1548465) (lf 3522881) (lf 666610813532012558) (lf 1548465)))) (node (node (node (lf 2483101701) (lf 13490503816) (lf 3514795) (lf 78072305303566)) (node (lf 46732801122309) (lf 16510542022) (lf 954862087988478004) (lf 1125981278891245588)) (node (lf 101166412497032) (lf 111225898279995991730552880) (lf 9002677715489687502856) (lf 1098987168514752550)) (node (lf 34638307680295) (lf 3260675) (lf 7305577262904345001996) (lf 1126008766681940038))) (node (node (lf 13355786375) (lf 1679563) (lf 3244411) (lf 78072574181390)) (node (lf 12349284488) (lf 2072781) (lf 6198817661073102192664) (lf 90166933209124)) (node (lf 846773498580074636) (lf 1135043461982863540) (lf 945830694041731080) (lf 137447141638182)) (node (lf 1531963) (lf 3277079) (lf 8781388846397831544844) (lf 9003083075740035301450))) (node (node (lf 13624254603) (lf 5436465229) (lf 756694358065217564) (lf 9076536755975767752724)) (node (lf 270353) (lf 958501) (lf 5239505895649074839560) (lf 909817291930681380)) (node (lf 7583703081) (lf 69827377979483) (lf 8781541966586139164680) (lf 115455969345586)) (node (lf 12685058221) (lf 3309867) (lf 1107962482066341900) (lf 1108016358136594540))) (node (node (lf 1187857) (lf 1745107) (lf 981877088682983464) (lf 1098959680723894292)) (node (lf 98967590576290) (lf 68726792233005) (lf 639585917232857096) (lf 1107975676206350372)) (node (lf 33538661834773) (lf 16980599029) (lf 74774039298056) (lf 1126034055449444402)) (node (lf 14228750536) (lf 3260743) (lf 666610817424326670) (lf 14228750536)))) (node (node (node (lf 1105927) (lf 181424653697099) (lf 3309935) (lf 1107963581577969678)) (node (lf 954862087519248530) (lf 67626072694859) (lf 1135006073083625524) (lf 891802890870767652)) (node (lf 163831125229612) (lf 16577896691) (lf 738665109035188232) (lf 115455700910118)) (node (lf 7986405415) (lf 3350935) (lf 666609717912698892) (lf 8781596046065551425610))) (node (node (lf 22541666164741) (lf 1695823) (lf 3391869) (lf 1125977980356329486)) (node (lf 6107389981) (lf 8523603999) (lf 7896017195049270280216) (lf 1107975676205875236)) (node (lf 103365704188044) (lf 1684415537855774774) (lf 1107960283042988040) (lf 108858631045170)) (node (lf 8254873651) (lf 3277083) (lf 891789696731234316) (lf 1098993765584797778))) (node (node (lf 9887797121270329483268) (lf 1522266157846528083) (lf 837759151358033948) (lf 945837291111497748)) (node (lf 24741763391493) (lf 135255904018630) (lf 630578717978099720) (lf 945846088681275428)) (node (lf 11879686313) (lf 1702429936701104186) (lf 909801898499457032) (lf 7248609330)) (node (lf 12819226783) (lf 3195187) (lf 909804097791148044) (lf 12819226783))) (node (node (lf 96766755192972) (lf 14295916693) (lf 837764099630121004) (lf 9224263830953043476500)) (node (lf 1324087979945549830) (lf 140203907735759) (lf 8781289765007005958152) (lf 9224443983734231646244)) (node (lf 64324987297813) (lf 115457138711701987074490430) (lf 1125974681821446152) (lf 8781560015069509140550)) (node (lf 1630279) (lf 3244363) (lf 7453223274187839537166) (lf 1630279))))) (node (node (node (node (lf 1335431) (lf 1468220762757849094) (lf 3539279) (lf 9224110705267177717774)) (node (lf 1220629) (lf 1761367) (lf 1080958479508570156) (lf 9076707892761608142868)) (node (lf 22542605918217) (lf 8855513644349823500462) (lf 666607514997129224) (lf 115454224252966)) (node (lf 846777897163456660) (lf 1056895) (lf 639588116256112652) (lf 9224317901636362715206))) (node (node (lf 122887) (lf 981897982156300426) (lf 3211639) (lf 7748542316153569624078)) (node (lf 5838921759) (lf 138003407855819) (lf 1144016570873266234) (lf 1071946878649942052)) (node (lf 3288703013) (lf 16846315731) (lf 738665112927502344) (lf 130849266532390)) (node (lf 16711622839) (lf 3293453) (lf 738667307253137420) (lf 1098989367538286666))) (node (node (lf 110512261177481) (lf 100949364644900102929465358) (lf 3473791) (lf 7305649324896429572116)) (node (lf 1946329101) (lf 1990819) (lf 8043618178033072422952) (lf 891802893421166628)) (node (lf 7449468967) (lf 2039929) (lf 74774038855688) (lf 945866977925742642)) (node (lf 16778772667) (lf 3227943) (lf 1125976880844161036) (lf 134148204101736))) (node (node (lf 918828892453707914) (lf 1089990970954121427) (lf 1144003926019784732) (lf 1125981278890672148)) (node (lf 29140078338053) (lf 16846250187) (lf 8781280757807751200776) (lf 90167202086948)) (node (lf 16174686353) (lf 9298289549712696230074) (lf 9224281838754483224584) (lf 130849266565170)) (node (lf 1564857) (lf 3350935) (lf 1107962482066784268) (lf 1564857)))) (node (node (node (lf 89070240874630) (lf 1646665) (lf 3293523) (lf 891790796242960398)) (node (lf 46732801155093) (lf 7986667591) (lf 837768497676632116) (lf 1107966880113295380)) (node (lf 101716168319113) (lf 62129856946281) (lf 666607518621007880) (lf 137447141163046)) (node (lf 1098981675319459988) (lf 3195139) (lf 6051198665889813790732) (lf 1107994367903989830))) (node (node (lf 581639) (lf 1679437) (lf 3408249) (lf 945833994053369870)) (node (lf 1253401) (lf 1745101) (lf 1080983768276009050) (lf 891802890870865956)) (node (lf 90673421238059478307602444) (lf 8389566517) (lf 9224110701968642834440) (lf 130849266565158)) (node (lf 12416524441) (lf 3408145) (lf 7748371178268217606156) (lf 1098989367538319434))) (node (node (lf 900812294115631238) (lf 131405532684431) (lf 837759151089598488) (lf 738671709997269012)) (node (lf 1556639) (lf 860197) (lf 738671711406555156) (lf 9224263839749136498724)) (node (lf 130854635831471) (lf 16712122552) (lf 7748524298456525225992) (lf 1107996566926999602)) (node (lf 8389107741) (lf 3195179) (lf 76972793675788) (lf 1108019656671527016))) (node (node (lf 7600770206283894702214) (lf 1089990970954113170) (lf 810740302842593320) (lf 81370840186900)) (node (lf 99517413531813) (lf 68727060930605) (lf 5460875831733246869512) (lf 1125990074984235044)) (node (lf 168229171806259) (lf 14020102025499227619388) (lf 9002956938666584981512) (lf 1099009158747635762)) (node (lf 1515697) (lf 3547567) (lf 7305577264003856629774) (lf 1515697)))) (node (node (node (lf 1409392645) (lf 1663051) (lf 3211631) (lf 78072573739022)) (node (lf 117108257235091) (lf 8120901717) (lf 981883685752750132) (lf 9224470996535902896148)) (node (lf 101166882300040) (lf 111225898279994892218925104) (lf 9076464691784659927048) (lf 1126008766681628710)) (node (lf 3691405351) (lf 3293443) (lf 7453151215494289850380) (lf 9224471024023693590598))) (node (node (lf 13355835527) (lf 13758980237) (lf 3277179) (lf 1071934784022577166)) (node (lf 101165338624136) (lf 1679517) (lf 6641539518842936737816) (lf 90167201644580)) (node (lf 103365905588388) (lf 1117027414004367540) (lf 74773770321928) (lf 1108019656671526950)) (node (lf 4228341811) (lf 3293463) (lf 9002749775282748817420) (lf 9076897073632771997770))) (node (node (lf 13624270987) (lf 7583965261) (lf 774708756574732316) (lf 9224110708565712601108)) (node (lf 1351843) (lf 16577847527) (lf 5460866824533992112136) (lf 9002920925262728740900)) (node (lf 11879702697) (lf 69827377979451) (lf 9002902895471056437256) (lf 1071972167417741362)) (node (lf 8523341855) (lf 3326251) (lf 1125976880844259340) (lf 1126034055449444460))) (node (node (lf 82209907429036952849055752) (lf 16443416787) (lf 1134999476013858856) (lf 1107966880112853012)) (node (lf 30239321546759) (lf 1957999) (lf 7305550239107557474312) (lf 1125990074984267812)) (node (lf 29140480991253) (lf 2089087) (lf 1071931485487693832) (lf 7748542346939895201862)) (node (lf 1671368) (lf 3293511) (lf 9002677718788222386190) (lf 1671368)))) (node (node (node (lf 1006706695) (lf 181425459003467) (lf 3342703) (lf 7453376396575170412558)) (node (lf 954862087519273109) (lf 6107586635) (lf 954865386523361338) (lf 909817289648685092)) (node (lf 19998818348) (lf 16846332147) (lf 7305649318299359805448) (lf 115455969345574)) (node (lf 16510288055) (lf 3482023) (lf 8781316788803793485836) (lf 9002956974950468698186))) (node (node (lf 79791760605869319544422404) (lf 61028197556295) (lf 3416479) (lf 9076897040647423164430)) (node (lf 6107389983) (lf 1925351) (lf 6715371534432717832222) (lf 1125990074983792676)) (node (lf 1433647) (lf 140204444672215) (lf 891787497708077064) (lf 108858899480626)) (node (lf 8254873651) (lf 3293467) (lf 76972793577484) (lf 1108000964973756498))) (node (node (lf 9887797121271134789636) (lf 185823237144659) (lf 918823944650850332) (lf 81370840088596)) (node (lf 3020234789) (lf 8121032745) (lf 7305541231908302716936) (lf 945846088949710884)) (node (lf 11879686289) (lf 1702428837122097210) (lf 909801898767892488) (lf 130849266532402)) (node (lf 17114325167) (lf 3227955) (lf 945832894810177548) (lf 17114325167))) (node (node (lf 96766755192968) (lf 2007253) (lf 918828892922937388) (lf 7748542319452104507412)) (node (lf 1324087980348203014) (lf 140203907735727) (lf 9002650693891923230728) (lf 9076897052742051069988)) (node (lf 134702591025317) (lf 140204578889967) (lf 9003083039456151584776) (lf 9002920943954426413126)) (node (lf 47834057990151) (lf 3260747) (lf 7748371179367729233934) (lf 47834057990151))))))
set_option maxRecDepth 524288 in
private def p14879 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x8640fd827104b923ae41087f911d30a7c45e48e7820203c2472c1f703f6083c13882051066097a471c0b10026008405583b50729238614f822091bf007c42648dd909a0f8c0b548db80260e6a46cc2d10ec1023e0b5808f04bd235e009884c91ab0b2c16986e891a70884143823d0419234614f8209041608f414388b2919321a41f248c5853e1cc61f28869043d09ce139817b11290dd618f837506cd104e1bb8413118a1cbc35288c9053e0f94204840b0fce0ff410f82cd045e1cc41d981f70e26083c467c02f040923360dd88c29197109c19d43b385c60b641d948c98e5e0b8c144871305b20ecc463c2cd0e61231616584138e121c9439383770d46104c14f81bb07ca102c3f283fd02420bcc10f48c3824205b445cc12502e203d244fc8af0409220e10e8839841e10a611781f68837220c1c7441385c60a2438882d90766103e16887288767035c442408d80020254046816b076602aa200c23104390f9e14f81bb044205bc1e0840287cb0a7c131437785a60b3c3924369867a098c1bb829906d10d261c483488763034c1d8438b805e20e20a9c38b02a50dee1c4889e8193034c06440d5870e0dea03bc0d500ed0c461c58310862f0e2c18b436f87120dba1b9c38906e50dc61c4837087370f9c1cd43c187ce0f921dfc3e707810ee61f383b8877b104c1df43b788260eda1d3c413074d0e9620d83bc871b10a41d24003871a000a1cdc39b00050e3e1c7800281e3035c07840f581ae03d21f7c16f0fb6048208cc119072e0fb616783e185a61e8a1cbc8b50da5046608c83970eba0b3c35b439785a60b2c35a4119823210041cb88b90f710e5e1678199051a06ec0b783e307c2104c20d8397081e0f4c12f812104e203ac0018031004607e43c482130ae9078e0f183ef07d9100620086de90d705bc09187db90d60f82217c2cd0de51006146829f033206ec40c4119859604621e8c2d9049e00dc106411983320b4c36e83d1117e04b42d8840108260f2c1f1842f023220ba200c29f080110be07f87db01f2007401480230d8a0404300852500f210ba1e8c3d108520f7c460c1bb105d22fe0dd81208803103c20088bd843e0984420c22f108122ee16782cb0d4922e616788b785961b7a45ac2cf05961b52459c22110d2098a1e6c031079922c619382c88fe700ac3f94395872a000a457c7e707b922b61508260875b104c1d643938726000a455c10b01f910ae20d842a886f106c21b48a98fce0f3a20cc419040d229e4018220911300b444448a581fe0e660018399079510661f9837986f210a420c82fa8867081c1f8c00307e210cc1c748838866220a20bc433082d200614382068ff708c409687fb02410eae066802700da000c40083aa91470be410e87f908390c4e3f0811c82a7054c18948a182be04ea44fc1cf06e1227602a8226882b050c18a43cd879a03f21d8c3b1082a0dca44dc21303ed105622183c3882a0f0a44cc31d0591225e1098050885f084c0274349839e0dbc21783488763073c064439f873e0ec2213c433084d225612f881702d5224e018889181fa223e1e4880702d510fe14e888c81e7035c079443d850a07ea211c39f084510be217830b887e10f2184c30b057e0c22446c1bd1031222e131840d8006103420d839488630b6410643a188620e82421c83d04090f361e68843040922260cb880e910f0a741304885863e0b22441c3f10409215e0a2885691030aac43fc2ad03f50fa61f481e290fb0c3c17c4813837a05ba1d9c81307650f6621f83d8880b0acc1edc2b703f508ce0e682f5025e08cc1ed8415080921ee21983b290f31b9414f86da8777102c21483ba90ef0a0443ac23b03f521ce140809c90e3096c042486f86460b22436c70105a21bda418c831076521ae20d83d288731b5c16886d486db0db421c43c590620f12434c3fd081510e6061835f077e104c21c486790c20fca432c06d10c70f1c430c4290755217e16b82c887230fc41c883fb043921761bf82d70689216e148826e884b020c42d43eb85b21ba21bec38706f90c561c5831503c6108c21283ea90b709f41364435885210d23fdc7fb043d21663fe811e90af21443fec7fd079d21560c280f490a70f241dac41b07690fde20983f690a3051409143d7802e20a4001880107750e761ce83d6909f0f54426c00307330e641cb484b84421fec09148498fe2080a423c39d079921161e6820710870e741fc43a988660ea2407c80f01fd210613881fa907f080c41ec20f03ed20ee419820690730a3c1034837840e20d6131883387e220c6219840887fb10a41fe482f833205ba416c23703f520ae063801700bd20a606380c0904f065c0b7482583320a2440c482382da205c13048218826103a40fc41b0819207601880fc9037051c08f481984c605bc40bc40f08260f8a40ac029029a03fa409c43307b9204607e880f878a0e441ee816e901b1f7c1ee480b805a03f2404c17902d90e8e21883a2900f106c1f04805843e200e00183fd100310a41c947ff80f200cc02980708ffb1f7c07d47f780a61fda3fdc3d50ff3104c20047f7806e003a3fac23f0fe7088410387f18fce0fea3f7c19d005a03fa3f6c0530066003a3f5c053001d1fa61ea81228fcf10cc1f847e588520f423f1c1470fba03fc3f0c3cf0fbf10cc1e247dd828e048a3edc03101fd) (q (ReplayFast.packedGroup 6 0x274e1e088cc86d70dac0b883388fc700b40dd81970fc522960168197114927460848029135521f6014887c939f213c42849cd832e23724e5c14d00d90eb601680cd04860eb24e4c17b02d5231606681bb1189271e095811e93570e644a240c3818605ba469c29f0822100c46983e490fb21344d543ad829a0eb443e47dd83761f72407c197102908460a3880e83b70d0c0ed8384807f00bc10880b1021600fa4e2c10b01f519ae3a380830cd5069e0d3835093871d4c041866e8fe709043f948ff827e23fa4e0c28b07c9202609581bb117e1f6c40449bf837a048a0ffc1ff07c91a2634480830f7126f6201893680bf04b402f49bb825a04824d7c0cd135d200611e8800937305f43b44833919e20cc4b449ad841e26b24dbc995101a251a061c0c3077a0f8a4dac17b097926ce147819b12c126c612283ab829a0eaa4d7c28f015926b603a804e93570f544764947832e251a4acc3dd12b20f8a4d4c85304b9018603c80609017065c4054835851620d44674205851208124d3c6b502161a6a4a9c079000a254a4c7c29f131d254e4a98987930e013a4d2c0b30095268600280091341268e145802f040d20ee41d8968934301e43ff806f03bb077406748cf8516233a4acc7e710422562032c061056e01924cfc109020e13ea4cec1ad06a120de06280c0902f0a2c01788368987205c12f44bd837605b225bc4b70986028425e44b7814e029425b4823853e06ec411499b853e087a4ccc8310155265e15582af045526560bc894e92b3081c4ac826292f325e442e4993852209aa402c29f100926460dd8907101120660df82a1103108b6156822c931f1034130495d805a25724b0c02f12c1257e02a89808763073c1d841c785c6071a08ac28503f1044e08a81ef022514ce0158532844f015411341a5834a02ca42ec2e712bd0c8e191885c931b00c407d4897806a225a4c5c1b306a126260d980b290ab035c42a4987835e02ca4c2c29f111525de14588b291cb0a24472489985ae226242dc32510b509361268976930725fc1fc4097812e02ca4c0c23712c90e464bf803107f2080a100c23f03f207ec107822f072208021bac2ad06e925fe018839a918b231409149438426250a4bec01f0486229a205c3df081605b4130817104e202724bdc333035a0ce2113c237044d25e619381c492ef0b941164975856225ce15a81fa92e30a3440c496f8516065c40c436f839e0dba09ec90702dd04e609c81ed027914ce014801f0a6525b611b81f6826304c409981f08453015c125822892d70b94126822892d30a2c12f43ad875a10724b3c1e101a10c16182830d02b7056c18d496583f60aac11541a981ea06a4078410f821e03ca0eac0f103aa03ca4b1c15d03a607c24b0c0ad040e0ee41fc495f854e08aa4aec197073203f242fc1b106a1071e191885e838b0ab4157826c80ff019c031815f00fd063e0e281e5038d06360c781eb0319256e015820292b30a6411e822c823b239c08e4957820203ca4aac12d023d254e03c804c92a30704091494f832e05aa065c27d03f501ce065813f00e50eb61d6806c918b2314036494d841e09040158849909208724a5c10901f52476080891c9293033403649478212202a4a2c14d005203ea4a1c035041525060de83ee927f015c007493d809206bc05b493b87e2080a0acc159010124e6011854e926f08fc10e42eb828e08fc17540f9828e03e249ac24302960baa499c30b07d124c64278120925f0e341c9492d83761d7a46bc02111ad24ae0cd816e91cf04944734929819e01ca104c2d90411249e427811e923f040448f492580462132491c19902d503e60cc80f9078e0f243f28807023e22e40b5478d85a20b2c3c6492185961cf20b2c1650635247e07980f102e204940b587db023d24760b880f29237067407e48838056220a421c28910850976146819d04b9246614488f891b7008c46d47bd85a20b2c3de49178352045a471c28d033a238a48ac2d1059618e20b0c31b02ca0584078490f82fe03ca475c8eb121b0f541f188cc82330b2c16981190d46051c35a82f3833a0bb60dd886a85d70bb417582f305f2047c1ce841e920f201c1ca48838482220a480c12103431f6c0b6411985a6241c4808119064e0b2c36281a1121e243414c8913843e08bc0fd490d921624341fa4911900e2302487c3ff121b201c46086b49217099c14381f9041e23e20d0c2cb05a209ec375411985960b4c08c86dc833f06840f3819e9107220c101490785a6242c16882cb07d61ba419382e30592003419386eb04f6241a485c11905961b72484c327010609f4483c2a504d909be14c828704dd241613d81fa84df0c9c137486990d2098246ac2e3110922ce14f88b2918b0eb41ea48a3881a097a12ec02d0159046608c890104ba235220bc2cb0d890bb610e88a308060bb41ce811e86cb084c0fc425d851a051c462822f05e60bac08f83cf07aa105c410825d05f10d8e1b282c306c5240e0a5811e92030b4c16586a2840308fc10048ff847a032c03948fd88560da247dc145005203fa47cc031040923de16886a891eb07e415781f6882705e40b5411985ee046420948f3841e09c40fc48c986760b8407e48438062232442148f1802e2132421c29f07ca087c204822f0fce210a08cc21704b60462477c299043d23b60a2811e84bb) (ReplayFast.packedGroup 6 0x120410c874a826b0c640a7848708f2095c0a3841481770b1c162815a80b30b1c16280bb00b204d40adc1d3031e279c1b041358016019c2e8405980b204a451c846c810f02fc15580a9010e115423880bd08e902ee0bb81790175021e08281030556001c071849d08b6123c0e78135036e0b1416383670372021c1c4813508c20d641b884d3126504d61c480d307d20c2c0e0837a810f021c23240d1891e02f424b40cf80160aac1628997000e116c22e846102ee05f41ac87510eea0a7c13b875a817f0b540548007017e033c2378455012611ca067c007001a027408181050212033c068849d012612b2068c0d3000e0e240e78373088a078c0688177032a12542468089034a1132068c2c706721d82067c109000e0b1c19c845b02ee1d8205fc007001a02741638339015219d405d8007058e0ce4084868c8177035c23b8455076206ec02c812908e211b40e981c303d204d2054c2d50152001c163870b02ee06ec22d848f018e02ec19c88750b8502ee0c782c700160b1415782ab06c207640e181d300ce1702054c2d5000e0b1c0548663017309fc19c40a9800e00344394007858e0b1452080bf14760ab41ba800680c300b4054400780c207040c48a3b055a063c05c80d108ba12840068007001602ec50981e1019d034623384b3017a129a05cc0b914760ab40c7806106ae0d54250406188fa018406b818c819306ec35f40b9831228ec156818f148202e2030c18914760ab40c78a4100c202e623284a5010f02f4258406194760ab40c78a37010e018424f80bd0955021e006818914760ab40c7847d058e071406b845d08c20d64229823910f206ec095876c80c328ec1568061010e02e40438a3b055a063c23484a081730d64521408780c2002c51d82ad08fa0b1c5208a37017e0ccc0d68329000e02e4043818307620bbc068835906ae12bc06484b281a3002c51d82ad031e0b1c5208a37017e0ccc0d680070942128c1aa84a70193259c0f081f1070a056c0b382fd00e102e61638a41146e02fc19981ad01ae061c0f280ce80c311f40e6818914760ab40c782c7148228dc05f8333035a0ca451f80d706de110c1e180c9010e02240c381e5089e128422880b9016e11ac068845300160182227c00d000e002c05e8989089d11f651d82ad031228fc22b8485148e063c05e847c948f290451d82ad058e02fc162837586ea0d840e889e6948b06ec0e0876c88a707040dd85d6831b04b409486f6831328dc1ed40bf946e0f6c22980bf01ae28dc0c6800d013606ac0c481d103ca220425080cf148702e42354453817e220423040bf801a035c51b818d013606ac0c481d103ca02fc0d580d70312074400681e5148502fe22e80bf019e114a234c0bb08d1290e003800b017602f40678a12948328dc4b94a3f946e035c51ec875027128ee51b81fa9473035c09c4a3781ae09fc140818c8bd30b542f4482388ca0bd422f45df8bba177c41185d0831707b40f7818a946b020c13e89fe90cb00a43f780cd10c903fe01680ff10a602b2047c3dd0812023a2bcc5790a4a05e42a24a33864209ec4ff494d83f607e4117894c946321144c6407384ba01cc3f7424d80ae09321f8c24100560fc2517c3e31255263e193826690832014420898e945b0e940604a2b848608724b5c05712d528a6146888a8fd321343f44a27873203ea512c24311c1287650e885085e705141794907920e2722511c23f10912886483816c943f23b450ec7e111f50fc61f8895a943705144c64a198362285e0ae8116927f00cc49f40ef81de0ce250ac055001d113e227800e942711a400749df8052277c508c029109925a64b488f3119d283e1078114940709dc50141538846051c0a94a0d802e0e3a505c1bb120128260a380fa940f06ec464c3d507c622fc074c0e902d9109e21387df0fce00c4144819911922462502c9071181224607a80f102e20404448487990f20a8c15086d094070c841364a01864209ec13549ff83f60ab413649f9830a03ca4abc17112ae257201fc013007d08a602b822887630e241d84889828a22921cac145111104f60cb802f05160e5444589f90279273601689cc93fb066447d49fb80622332087c17f021d05a61fa83f9100e211c4918169105d130e0dd84c293f30ed405f80ac86270a24189825f081210443ef83c102d2248a4fbc19702d605a40b744c38062051c08e416982e205a4079810110390c4e14484c3105d0476189817102da0f741ef87df0fca047407d431381e603d40808125062603ea1c3c38707120d7240bc23f102d25de11f897693eb10344e049f385ca22624f8c30b06e510de1ca836b900e10dc0b6836b06bd25c60cd897093df0f2c4a249ed837604f24f5c00d11a927a60a5895093cf07640e14815873220521ddc3bb105127960cc88148043008405880aa9157008c4554869853e21a44cd413d805a065c09e49e38296048a108c02d032e08424f0c1bd027908460de8210939f00a40de89ce93bf0f2c07e49dd83822142458c2e31161276601380cd13b20e520edc1db068127661da80ac80ff0acc03f48cd872a2134466486f828e21341e583d513b108b6173886e8453092c116822890b3061442a80f3024a040442c49db828e276608f88e701f5275e151821e93ab0cdc1588334919b201c1ea88cc869f0ce419981ad069d))) (q (q (ReplayFast.packedGroup 6 0x88c05d42fd804a00c428d40ab802e106a047c08f01550bd6173888485df042c50442c78026146a162c0130a510af611b896a8577009c4a442b3876e0ae211dc14b056507d611d81f485730a340cd80ac8567009c4624283936a06ec14183de85631f743ed89b4852f0a6412642838fca278a04fc2b7013d09e610988f484ef00bc4d7408981b20222059c02d0165034e10980d284db00b448d40d5857a0352067c327019d070e12781c284b30b4c341424785a617d211cc023138902660dd80990245072e0e581290256162a115c2cb0c15089e0dd87e883bf05ec0ef421d859a13fa10cc1470bf108260188a3083db0b4c39241e5867e0a520f0c2cd0dfd077e0bb86f883bb0b3c27241d9828a052c39341d785321fd20aac84d140d04360aa831680c70b3c2c4405980b2043403141d3859e1e120e7c29f12f907360a68864839716140968602838b0a841dd88ac838700dc10441b9828a23b401487fc836f0094008884c81fb066407e41b3846a07ea0d7c5d100e30b2c2e7406f80de077403841ad801228ca0d2c01511bd0436083810d0cbd016628780590a0502260d180890a75068e08381090aed063632682cd0ca5062616586d281ab075c06a4183845e20fa0bec27f105905e60c2885513f2286419b416780ae25e20b2c27504d9057e160833680ab015411b822a8173015405c415b8512097a0abc2990fe5054e0dd884a829f06f448041398aa60b442ab413787ee1fe4441413584e208bc434412f91ae28ba093c38b115e24aa088c903048a22a44ad4105833222aa06bc1af022d034e14081f881a309f44c940cf854e09b2064c1df0705030613a81fa814f066446e40a5836207c2051c8030439028605280a10976029c25c40a18142028c26240a5898212d405284be817f02fc363812d0b5502fe09581290bb502f61f483d9025d02ee41682ab044d02e61728980816f08fc0a3884a8167067414780aa815317e416a860c81131c9c08686a6810f14a42a481790afd019e4d38107021a1c22031c6430216193202dc1090a390166084850480870b3c2a8400d85a61daa005c1290032249a003c007055e0ac400680a90086002c254848900b6018a021c00705620abc00680a90566016402180d708ae208c35b827f05021bcc0bd864e8017019c03180590086035c005832f0de5002e00680a9058a002c0038997055e016402180d7025a11fc1408231016d019e13f800680c7002c00382af0566003405480670086035c13f828100c5003600382ab011202cc043800d000e0aac5018279058a002c4cb80590086035c05bc6b10c9205ec36b40b3801a001c1558089140609e416382c505620d9c02c804301ae1afc32b817b0e0102a6162800705620aac163815a81130b140058007132e0ac41558043058e0d9c05b80b90941001e4b980590086001c163800d01ae0ce41ed809d0112194c0598a3d015102ce0448007058e0ce402180d70de6035c00382c70672010c044812d10ea16da044c875000e00341ed809d00b2022419784ac8113016402180d706621194049813901761222031c5b700b2010c06b858f02f616a202cc97500c60f6c440806300b2063c1a98007001a027422d8495058e0ce424e804301ae0ae411d813908f602ec044844d0086001c06b81a5016612340d181b309360cac14b83490d52066435d40bb8c9e04b42c740599102016205cc1c101ae032202cc00700b1018e00382ab05660164003849d000e0acc22d82af0926010c00580d700c611ec03382f500b616ca031c00b01ae04e40e98062816f0b1c16280d706ce21e2054c4830126115a021c2d30085018e031815f026d016624b805908b5010e202804281330f541de80c08087035c04c8a3d000e02a40218099813225d400380a900160abc15580d1017611ec03381290bd20b14005899704e209dc2ef4059817a123a021c495058e02644ba8339093a016423d804310be04a4226849b01120cac1d84043800e02a402c800d013a24f424881af016e010c225825900721254163809912ea0ce424e81cf08f6217c0948127093601dc19589f1075d02a64ba8007058e02e44ba800701520a0405f409980b20594003845b12ea016406b80a9055e02640f681eb022102a6163800d0672027405f4099800e116c4ba84650396118c02c800d0152026404e8283035e0aac23080cf031e11741ac876d02f21f5a067c45f04ae1194163800b058a0d4c1b3836106e2076406784408153118c22f8257000e116c4ba846503960164163800b058a02fc1948339066a0dcc15581b1088202a41b3836103b2033e4b181f100ce115c0ab812908b2054c2e040a985560b140058997031e033c054405992ea016205fc0bf02ee26e205fc67102f21a4a054c6830d2a021e15181c10941016600380a9017e0aac0438059093a116c23781cf01a6040c0828109026a063c003849d07120b1c162835306c20dc40ec8441088a108c0f181430916053c17b82ff0622126209ac1e902f9016604380bf05560abc162800b132e02a402c8103020a042406d80bb0912115c23f848501a6059c0ec813502fb07b40e14167858e0b141b0818e826b072c1c481d9026a0bdc0b3848705fe0bf423c8481028a050c15d82550432078c203824682cf0bdc0e5825706220c542108143061611e41b9830302f2) (ReplayFast.packedGroup 6 0x251c429827685571574165855e8413053415d8867134503761ca80dc837303ac07281b8840f09140e440dd8016031406e820704110a9e0a8856484130bdc3a782ab0e960f3c22d4207818a0a2418b40dd89060314005828b0e9a00041228209040e03741f987e51205038620883c108121f7c00080fd01c2248a062c2b907da120c00d844b05b20fa40a8829f054e05140dd8099059e2144062842108b9112e0a8844b05e60b3c3c744218fca102a15cc3ed05c6120c00582b9002a09e423342b980021de439c80cd128e26dc1e5877f076e0ef415c878087db120c00a800b09260fb4246848f0841124e241848b091a0b3c3e281190f991246167857680b3005400d851100b204aa247c2db059e15dc01a821311a1123651283fb0fbe03944a2448b80160fb2244c1770d010aae3a4874d02120aaa243c2cf0f511216169874a827b051401483cb07aa04f2241c45100b91206117880488cf0b4c2af407585aa01d2232c2cf0c510a9e16a82cf0ec1072e16a87a70f6e059e08480fc80ab0b3c3d2400b85ce002c15380550016072c22081668017002c2334445916e1b720b7c2cf0c290176167805c80171194222805705ce002c01881bb032e0a2c4ac816e88ff1f8c378447d88c21bb2005c00b088a0c6c23544798596149a222c4450397119423c81bb032e072c1f7447b8c0a0b34300447988ca0e560dd839488ef1ba416586f088eb149c165852488a7114c36244738c020b2c30144718b6a005c328446f813a1364009858e88db0b2c327446b8d8a11a616586c688cf002c36e82cb00161b7a232c00b08b1118e0a886b888c30b2c37a44598d6a0b2c35b4453859a1b2a1abc5ab002e191a116c19d051e0d5a111c7bf02a21eea09ec94b138e1d72005c4450015018e33784590ce1013e018883d1275002e00582cf05a61782005c04f0016015c00c80630616013c00c82cf027a046e169875c80c7260c03140e782a21a3a063c3f710420e2a031c2a7064e2174157890a8017013c018800b00c60b9c00c884d025200641ea82cf10361854229863713220ef431c400b809e00c40a2800b044604244a580c7078e0f243f28807138e17440dd811b01ce05b2111c22302a200c411685e3079e037c3ef80e51435117e0a887628447088c2f3438b8716056a005c1450062002a0d5c28f03550aae16b82aa88a71854502863a845b051422f81290bc61f742e742298512222a0eec2db0459068e42683cb1411013e222804e80eb0b3c31c404f889a0c6c027844d044a068c03a8019002a07720d1c02300520d6203ac84d07960f541678075018e282431b4075820e068c22984e4809f11341738229089a0b3c027805d85a618d2027c89b045e084c01a804f0032006c2cd85e1016a179440485ce809f051401480c7109a0e4c08083d5071a013c4e380750bc204a402e445f920624b408d445d8cde17cc179868e88b705144e34459821204aa22bc02309ed115616a82d30f25114e094881a81bf21341e583d51412037c40d4451805221f406f80c6889f00a4063444d859e0b4c3c4444b85a61cfa185c2cf06151116173895e888700cc0074441801208d442e4433859e188a210c2cf0f15069608381a513dd1056169875488270b3c317440d901a104a1bfc7e102450d8e16082bf103e23f2191c27b06c9075e50081d714050c3614c833083af0a1c0eb4201847e20ec138820084df10cc13788a685571f7c3f3837f05c600c440e898d032204fc1918801061907460e8836283e70a44192885b055609aa060c291054a07cc0604407881a221a202c97f1379001e00388b080ff001c03f42f5800e0bd21f4c00711a90f6e00389f287b3001c49f43c3800e1fda1dec007113108b6003822c8777001c3f643b1800e1faa007c007001d0b2600382c8875f0e6407e437586ea0dea1bcc0e311b90c4e1bc83c68093061408a8049013d05a60b48312813f0a1404f81fa86270c4c1c5c8f312310086146819d0042214c1364209848a05341044389914623cc20d4383833223744268171079603cc08080fc842b09ec10a81f8816302c4059437b86620ab4482437585220cae13d832a86e700a440a4371800e28521b7c27b120a0d9e0fc822f041e288a026c98700990c5618a85be86c305dc5104359859e13ea1abc031108a20721a0c14b0fd1069e1a081a706890d560df816c84cf06644a041f3864a099c0f988f4869f0a944c743498012020219ac1bb03821d12134c27d010609a2198c27b0642099a03fc07f14290cbe13e836486570c841a782b5120907d613a81f4865309d443a412b825606e218dc2e704510c663f08a0882b308d4482408180de02040ac81e912510c5e0ce80fe862b0b342e14311864a28d2183c28b0fe502d61098114813b005c00c80110a05026e04e80b501350c162db82cd0b610b9613a81b2819303241824225846a0892064c0c907060c1c0f4831a849306f41ca422584920b944408224835706744ec40b5835602d211cc14504710c2e16987b8814b057405240ff819a051407f42e188120b844654303804e213217fc199037a2872111c2f30b9d055e14381568393053440781c790c60aea0a8c007038d031e0a28a26817b05440e480e7017902ee121814b1095017e11880c7002e017a03fc009046e20b405d889d1136092c03f40bb92be)) (q (ReplayFast.packedGroup 6 0x1ce039805108d901ce0908103015e004c09a80728257004c28e4121815e000402886af0d660a7c090828b0d7a1fd42314121853e0a2c0ce824707ca0b8441a410380a21aca057c0af01b7002c45a40af81b627b414f8051005a27d4514884d0d5e1af41e580af02a2147417786b881b70144359802d01b61f8c370410180a222da06dc05102a22814371408f87ea1f9c1da808e815f120444d407388f2014616780db002a006c00c807300a20c2c0808909015d040600d82d30d11036e01680d3037621341ea812101ce036c4ae40e7909a0f8c25e40e387761422070c2cb0ea9037e03c8064815f166c1dd850e80e701cc24580af00a20024002819701bb0a7c0dd82ed07ce23fc0614073859e122c0578051000a0024039810d005a051c06f80eb01ca0c6408f40d5904225a2057c0d503ee02ba06ac063015f01440578019002a0b3c2e783bb0a89034e167811a815f002c16783e1005a2102056c74905961d2a03bc3f70ff208fc0c1893680e70a341f288b3081208f443d87df00e5018e4ae80e313990186145838880b315640a8855480ab0b641f440518016016403b825b064e020c03180ad00a2006c02a806102ce04f41e5890504f60fdc3fc8089845e23bc485406180360b3c030406d82a2144a030c24103920374073868a80ab006c23282b90d0e0544103868480a300c40028055109a0f2c1f1805102ce05dc4a74051859e0fc41078031071e21ec1a9806d0356065c066895d00c2040408380af00a202240a8857a815b02b400d866b0bda270c1208109020608b415d8672815b12140b780d5059e1d7c0d5845e80c7016403b8083015a034c00d801500c613bc2f783230279018e04180630cf609e428740d38106222416785f302ee00b405387e3025502b602c80770106002c056801b002a141c13c8668815b05bc24280d5059e1cf4003875e80ef01640058077015a034c0ab816b08260a7c07082cf102e04aa0b5c0d3060e0b3c0b541a58ada05442b8416b8482072406e822282af00c44bf840302ae0b3c3178985078a0a2409541579112034e069816f0036090418389c3019a04241ac81030eae05443ac40d381a6104c018897f08060a7c1e28229059e04ae31b81510c75034e20a83f1041e09044bf8403053e10a410d40ad815a104c0568157002a002c02c8077059e05ac31140ad82ae0054000800b00b201dc00280d30256065c06681c9010a06944a389b707960edc056828703a6071c16c89eb0416084c2b741c78ada02d43e141a58f0a09e42b4412b853e065c06681bb0185034e0ab801501a61cec13c85428207090c0a681c71289034e0ab80150016016403b848d034a042406681030396034c0a8812b0ecd034e04280d30a95072e3a081510e8506960ab800b00b201dc24680cd021a0a3412e883107c9055e005805900ee055c20982cf0c462104011816b826a13ea0abc889082a0164005807701aa00a414f8a29059e043622f875e81ff0b644f540d584860eaa03bc07701aa006c07f86270c5218442f88109032e0a2c18b40ff803604340ab80ff0f321e740a887a1032e09da07fc01b021a065c14580fe82af006c103810d84121d24335815102120334086405588ca00140ab805502a209ba0abc031072621841d689ab048a05340808391135a01aa06ac07708ca26c402a81510356121a03bc0770036005406a81570c3e18a42f884f9016a26dc3164157803600540b5800102ae033404281a50396054416c89eb04ae251c4db83cb05661eda12bc0d30ab9072e3d28561136e02d43da41a58efa09ac0a883cb05661e020b5c7990cfe1ddc2ad80b5136e1e7a0abc197101e0f2440380ed02d504363a78103935209b206ac73904f2150203bc48508ca00a442683cb072a01540a8815705b227ac0e5406d80520e4c430839b0806213420e83cb029a090c0d289ab13ca28ac036806b05f20bec08180d504ae111c1cf842300ee100408643c5847e2382104c74d0cd60914104405d8736100c470405980b2017203ac4ff00ea14021bfc615059a186a0b3c5ed128e17ca09ec5f7136e17ca03ac199081a03f202cc07512120162031c029028a06ec1bf894a80b3018c02c813d121201d209ec8890052059c03a813d00ea0f141e682cf000e1cf21e6c1a5059e1d7a1e2c06300ea0f14248853f000f0b6400343c593a215120b3c00b0052059c24243ad834a27442ae4379871e1f7c0cc837901f9072612181c8872b00a41c787df101d09be014838f0fbe06ac4a387a884d7251c3bc4167871e1f7c4e689470911055e3c081670ef1018e1ca826f001601d4031826b064e055a137c00b090909ae242824104d6006c33880cd06b219dc33783ad02a219ca135c26f0909055e13e842502ae09aa1acc28f033a2582137c241005209ba09ec24104dd018e09e807506b20cbc00d806286b304f400d8075064e28d4334413d8052213409e41cd859e19ea062c243039901d60628413018a120c00a807506b1038614480e107c90c5e4db83cd141e18b20fbc0eb01da282a03ac0c50906006c005807503ed091e4e083c504d901d61238465053e01d408a8285041e07ec11788cf0fe2087a0fbc0c5062e10cc09ac21303ee04d41b24317818a002c23240dd819a26ca062c30b018a0374183c29f060d0aee0a886768573066400d868104ef) (ReplayFast.packedGroup 6 0xae600b8388856723c41ea895485230b2c37b426f910e09b614e825784e2244a109c015020e2572072c0e506f1083600281ca840700a41cc89fc83b706f408e40f9828e066448f80f883970c2c22241c9859617020e1c1bd033d06ae0cc843e834f00a44ef891d11b9067e0cb802d0199066e3cc82cb0f3503860708752831718bc165863082cf1c740b2c2cb0e3d040608080510db903061ce89d2800f059438c4005800a001c16d829107a20c9406081db06ea069c1068350825f0a8c0e088288193179416a85b0818b080c040c1c90dce0b44375405b8596103a003c05b000e001416c81c3049e00dc10982750652020400489ff05860322003c00700b7016c097837504de06ac06281470fde0f1c3f28167059a25443b2416792a21dd2097c05b025e1d7c1ba82b2825f016c097805106ea001401b802d02ce1af410589090cee235c478854b0baa084c4a983b082cf051c3f783c70fca206c092811b01ea03c4484818b04ae245a097c37504dd040e12f870880b704bc0cf810302ce063c1ba81cb033600b40dd88c113da0fbc1ee80e5024a1f7c1a6889104da132416f805a82cf04bc08183750396066c01680510376033437c82cd0dd1040e3f1812e80ff01fc04040af820602ba097c12f026b059c09a8728825f0c841918a3502c60ae41658537025e197a15cc539025e1982159c2cd0edd09de2a282cb0a8d0976497805e825f06ec097400585ca001208ec029023908360f38384800b00141ba81ee83e7177400b868283df07bc16682d10f4507be3d382cb0f5d07863d482cb0f6101d60a2807511490726165842e82cb0b2c38d41638e660b2c395409783821fa203ec1bb068100d60de8340801b01f4009801709cd0016002800d012e0ca401a8909027b04f4009801709b904f628380110b2504ae0958507002a1912095c01b0255025e0028007001a00141948035121204f41ba80970026005c18a81c909cd025e02681c900fb167c0088512809b16440088504806b00d4197821306ca013419382a500fa05940f78163012e225a0e9c46f013a005400d84d6823b051408e40758332000412e4005842e01d4192829105b60dec0f98005041a0b240f081a6819b0fbc0928890815306f408e407580ea0334006800101520dd41bf8197112204940e983ee827b04f426a80130b0504f600b801109dd02a6066816e80eb03340068075064602a4197847b003604f42f64075819a00340008277065611ec00a899f00ea13d213bc27700190a3614684f1003613ba146c015002617aa13bc5f9002a13ca137c0a10e1503360668375010d09ae3b182cb0ed5097e165870a82d7151400885ce819b03340b5800d0002065c12ec891024a287a12bc27506c90336066821b8e6a0b2c39640cd84361ccc19580cd037e0a8c1b6873684a714dc1658538848f091c27580170a2d091e00880130b4508b627282cd09d108ae28782cd0a2907d6008801303e9088e29680130ca903960cb80e501da223c13641f58b420b342cd416b86ea05ac08d837503ea21b4061c197018507d61ba820282d70dd408d837502d621b410d86aa82d7003400a801902d6088c115821303e908ae167857c844709e4276416b801a00540b5821b8336030e06681bf0546030a105c3cb07aa276a104c617059618520e9c1bd03a618f20efc0f3142e03d20e5c7d505a21f620e3c0a7123a03f20d5c76f059a1d7a0c8c87d11ce113a0abc67101a30b2c337400d86ea055c0068083010d03163b982d10ed5021e04380a185962362043c1c70eb9020e4ab89cc801b055c0068051010617ec0ab800d00a2020c4ae8601021613c419181ca8107055c043800d01420a4416d802900a2033442683930796218406286b9032e250c04140c58052090c4e540a1810e055c00680510142222406286b881431af41ca86fa810f001c00640838a5222ac374400d86ea046c006815704160b6c16c8083059e0b3437c8701010e1bfa041c2db01060fac37686ef010f090c0a6831313c9020e01482d506f21f3a02dc6ef04221ba2006c11b00b600340ab820b032e0a44016830306e6250c1e588dd010e077c455868b0106034202dc00d064a0a440ab82c9041206440cb8343068a262c4b383010862217c01a899d014212dc033805b0af1046e0d5811b0d6908260ab82090417080c23d420986060f2c47d400d801a055a103c203033b1bfc16686ec801b00340168203040e22944f081450c0d00360cb819d001a1af2103c1ab0d69080e16782d305aa1f1a0f6c1bb12550786180825283a70b3432041cb859a0b3c30241c7859a1da20d5c2cd059e1aea0c1c2d10fa105be115860882d709e429e415782ae0dd40b3c2cb118d03fe1f183d501fd055e09a83750e5104d6168872481b722ec06d4103859a0b3c35440ff837a230a068c32501a1012602489f880a3036402840af815e1a8a06dc1ed0d4502be16a8728811b0464363407381b601cc080808d059602bc028847e815f01440a880ff053e07840dd8970811b01440578101011a000414f82cb0d8e1bc41e2823f07f60ffc3f3881f040623cc130408d811a040a090c09502b5023603981010596023402886c6820705440288460811b109c144840907c9022e000808d112a097c045899880e702bc028812100e61acc08181350a39040e00888770b51)))) (q (q (q (ReplayFast.packedGroup 6 0x28614f896e813700a409340198032028203fc07f01b2026c0b940a1837a03a203fc18d014201fc069844d01da06f401880e8831b09e405082cf05a6034c2ba8a4501da24944644077806201dc10541898f56076c3144185853a03fc3fc882104ad046e2a485d302361d320c1c793059a1e220b9c055148a067c043414d8022069a07dc29d043d030e3dc82cd0f8102f61ff81bf06d5028601d809b014200d422c86f70dbe1b1c0de8009052e25ba050c09b0142031408a843d041e08bc01d86df0daa1adc14e8731042220d414386f107a21b1a050c6f70137030c04d805501f6053402a80bd014205cc16582d104221f2a050c055014102f602a80bc82e70934156896a829b015448a41458022018202ac04900a9049e018845681f71ef405080d791d607ba04dc09b018a08d421e409b8136031403f81cb03120454107829d106a105a04dc03b006a21e404d80c5087a08bc0c4821f059611641ff89110dd9026e01d82db050200d4062843d063a21dc16482b705d2093c13c80370692026a02ac85513f201540ae80d681bf0f2c1f189f6818701a401d8029028a216405e81db014102f61658182816b051401480df108e0e7407d88e711d901f6019807c80ff01fc148409f85060c0a040c2c7044501ae0c6847080cf068c1ab405d80120a3202ac185013d00ee2398127007605cc10686c28077036c0b9846b00aa00ec00f84768077019c02a8081001609e4014843d045e11dc0a68397048628ac02e83fb07521f7c0358945007624d4293406780aa02040618067003e073c35c8279044d019e21e80b500ce0e5c11b830d05960bba033c0bd139e019c22740bd8a5e02f43774097828a00a404b40c380aa020413c82e505c60b1202ac08100aa030c112839681870a44061845885cb09e40148a1107360f2c2088403117a0a7429782390ddd0b8e21e822f1336100c1ce89dd0521019e033851c84830e9441b4227858a273a0b9c127088a036c18382410102116400582e50db20664005831f00120b8c369842707ba102441781b502e6089a172c00905c60ef2120c4590102090423e82ff0521090600483db072d06760a88008824f0014235812702b20202093c00908b2049c0a8819d0d3e092436d419d833a0514185886d060a26fa0cec6a5061623da093c397024e0674179847c833b1aac08c86a4824f049c172830b033a0bfc43641278d3e1aac3568241037a049a186c525002216c204ec02b01390a3e36c828f113e24aa185c27b12990c0e2d680170c910526120802b0512052441d40ed81da03ac0a7807e83ff1fe4410884d03fe2382102c3f908220814479815a857f0afc4af43018036005428440e9909a24c41f180e884af095c44342ed85961e52162c01f058a0bb217dc5d90596176a17bc55305961542177c527002216ca176c01f0ca10b7e165877a858f006c00a8516851b007c36442838032006c2cb407b80f6019213ec45508a5092e00d80150a1908ee490873e844f0a241b441cf803e1bf20d1c019003616520c6c0190036167a095c84f117d0186017806081770b543cb40938ff61b1a03fc2d3059e1f2203ec079134901ce0e082ec803f0bdc00f405d848600a402e40218216008201ac0370496015c13c807e803f0024049801f04f209f200fc073003e04ac01a85fb0a3a1acc0e786b100161a6a00fc18d00e609f41068475003e01f40a381bb053e02ec113418d80e600d4004818d001601f20c6c5fd0a421a7c11d86d3017b042c227407d831a17e403e851a80e701cc28e812b0d36008c03381a280e709f401a81bb08ea02f40e98073078502f614180da80e7004c0c680730c99026613f8874806b002401a8093800a1b140028468806b09f413c8459013200d432585230bfe004c03e403581320a3404980bd003e06fc0098034803f007c01185f88127140c04984f0851b14bc0eb860700fb007c03e40998522026428e812b03820a0c34d409983960a4413e8037013202141d84099837e074c04c85030506190a04cc1d3037e0a8404c882909b20a0c2d34099874a0f4c3ee80da81270a844f4814b07aa0f4c04c8821100e098404983548507051c01187e884fb002423540bb81760a3211dc6c10c9209e400985208433191c009851e840306f436382ed0b55075e177852e811309ec0448904831b0b1c3214173818e10b2048c3ff012228b20a4c271129900d601a82190fd10026004847682370044420400980120b7c0a486b1005e0dbc08d414985f600244bb86b281bf0fe42018882816f0a24100409d848a052c20c4009816e0bec04e802f037608fc13e8149001201dc1b780a307aa0f8c45f89e3024a063418089b501be18120a4c27d047e075c181818d06020eec0a4828308f5052611d8604813b00bc04e40bd8fc6190a04ec27d037608fc03b80a307aa0f8c04e88bf024605241b7830b099a133c329816d05a205cc05e430b802626d42954305826e0f52181c23f01450c0600b830484fb09f41b381fa85cb1b6c17f86d882a7005c1eb82e5083502de05b82df0da208fc35081470da204040a940b785f606ec14f80b701b50bee16f83968147028c41c893a82a721e40a942ef8026195a176c9bb0022213a172c28706190b86144838885bf11dc06d800b0522084422c42c3864228d215dc65507ae16e2148c2910ddd) (ReplayFast.packedGroup 6 0x19403a8059065202d44fd803f11d618ca01fc0d901fe208401f818a80cb01240538059019a02ac03c8053021e0c8403e890504f60ad40778064819b01d404480cd002627ea066c031019a040406f40cd81b2037c07f8821007e0352044c32900b101d603a823a80f707a403d407580b203b40448075009200c41cd83f90806220c055820880eb09dc07080cd00ea0b2c3b6408980620e6c04440ed80b2004c13b83290092023c055c053010a110a047c0b5041101c61a589d480b301c4055877b015601c402481f30e960164047879a80b3260c02c40ab80e202ac065873e8157032c01880ab04b601c42e88077002e0b843b3876b02a2017a02cc059014d02ae06580710e7e00c403885d1002e0e6c1fc80aa8113100c1fc80a706420222055c0a70eaa01661908058811f00c404740718196248405580ed00e200c4165874905d6017c170810c80e3005c03840ed819602ac39d85cd0e8e00c4074c01704b902ae0538905055a032c053802d06620a1c13d81f9041e0b2c39e80ab0b9d033e00281fb055a0a544c740cd8a8a1d4c03a8764814f032c043409b87260ff44eb4083810603ca04ac031127101d60118074810727540d881de80eb004c46d807480ff051c17c407b80a607c4098807a80bf032c02f81af0092005c0ab405f8196017c11d8031109a082c07082e104d6021c1ed80b080bf032c02f85d70b9a17242e5803112fe01d6203840304d9017e03a80cb00620e4c1c6897f00bd01d6065823a80db0b9c02b823512c90166482827b055a242a027c00100e900fe00b80cd053a0254130400d85da1e42001c00304ee020c001800d000a08541168005042a012401f8017045500fe0028215009e012401f850b0ac6035c0bd884d014e082c074403f800a0854024803f00b201fc09c403f807e1424158855680b327ec02c400d8106000c00684e300da137c47584e1044a077427380f909d501b60b484eb02a2130c273400d809201b400b850d01361424475850b044a077400680f9048d026e0248169048e0544261800c80db01b406a88eb055608940ee831b020a064407c850080db0124067809b0a1200c40b4884d0a2e082c036409b93f6026a074c2a70ac1026e06788eb0a9a0b9c074809b10de281402c40e980ae25942a9822f025a24341d3882a819f0124286854f0062283442687df0416071c0d240838006020c0e184ec810701240418017019d037e2b988eb0acd03560768568819f070c28c4073909a082c03940a9832205aa027c44104ea033a01fc23f009e1012001c03f0006021a039c1910c31013e117804e807f000c02481f501bd000e011803f00060ecc0a08049027a21341e5820b00e60c6c30c82390ebd01ce0a0803f000a000c1d98023009204f4426820b0151000e01f8073009204f4011884d0416000c11280b08007008c01f8073009204f400183a3073606bc002805f8092017c0a140a982361d5a039c02300e6089406a88cd00460124009800d0b4a051c05440d580460352039c11700e6008c008812d025501ce002802300922334009859911d6165a01fc141009204f40398215004608ec01f8049027a08ec1cd841107f20e2c024813d109a082c11d8215028a1dac16580e880bf0b2c02f414582a202c63b382cb0ebd01ce0a0814d009204f4011884d071e082c43d815d07b605640a280b10e8a01cc39f416b8c1e184c170861c82bb1dc42e980730ecd05162e485cd05c21752058c1450cda02c43ac414d842a008c0248141027a0e6c2018411029a173447485ca829b04f41cd81430596000c1d1805f8cde017c3a44143880610443aa88e90e95050602480df002600442ce82cb0b3504ee1cd8411037e22b41508271086d030e07a80c301e5037e01188cc81ab0044466408f832e0a2c04780d501bd045e0118049119a004c008859c822b06f41cd884d0fd224c421d83e30286051c1788115105e0d7c1ae844905360df201fc02300060e84336803f0ea504060de81011441045642683e3037a204c3f48387144206540c9814102ea078a082c581040613f2080c8b91261012e07881d51142012a07dc02d032e204206bc03100461532066c29d037a05b448083e307be1fe43f2843501f608844df835f04aa050411940c382ba04ec0f5811681430b7c3bc407f8332033203ac847073a276a024c07f121201d4024811480eb012403a807f041a028406281bb087a08bc4cd83ff100e209a050c00b00a20e5a03ac049014201fc028846a809301fc03a8049010d01d603a810100fe0c6c061407590ee035c080807f04f2012403a814d043a008c08283cb059a2134008858c829b13ec2c4802300220e0a06bc10100fe09e406b8049032e05cc0b5814c82e700a4011850082d722441668125143e18fa0a6c57b0c7605342f3410182d601fa06bc0a100fe012406b81dd020105ae02480a10201035e03f80c381ae01243de80c282031e340c140a18202028408ac07f00a21162080c07f0092021c050c07f019604040b580cb00fe002c028803102e6045410781bb01420a3a0b9c00b00a210e414f8207037620920b5c07f00a2032c0ce40d780fe012406b4127853e06ec3fd40cd837600c40664049863e0122076c2cb0ad50126142804902f103a63a9876302d60b82065c1bb033d01fe03f8311000a0a5406582ad04d1)) (q (ReplayFast.packedGroup 6 0xbc06c80990426036416680df8092193206cc21301b20376024865281b3004c053404b84b6012402540d581461982069c70b0596028c32f407980a604d2006c00d00f10226006808881a300341b840cf801a0f62066c00d0785032e00683ba817f003420540bd801a0ec2007c00d001d01b6125806c81630c0410c40ab940a01d2053c9ed00e90246124807480a7009c029407b8006001a006c07b001a028c00680da80e723ac003400d801a096c039407b90e20036048800d00f5026e0a886ce8123011c03d408783ee0552042c0eb07dd01ee042804902cd0036013800c80e70124042406f80420b72032c72f05961c9a026c027014d012e35080050d39011602680730089011e0138134808b005c26d4033810e009e00282c304f6009c1a98159120a08bc0198045000621fc0c780070e0a196401781c113ae0a8c04d8091099501160198159015a00cc482822f004e0b0c00280750d361964382801b005e026a019c905045e05641bd8027064209ec0fc820f008a00cc0038287000a011c1ee87e70fbe23e43bc89470d81011e0df8826808b08bc001800700670a8c019403f805a02c2019c0bd13ad009e01f82c3004e199c0028717005e09ec0fc870f041e0ca42e381bb02a5009e01f8159000e00fc022803301560b0c00280270616196c389832901d216f2019c27b069e00140198294807f00fc0028047011e001400182cf0d9d011e023804b05a61f22025c2cf008f011c018800304f60b0c03d852f0076195c519890503f21afc032822f041e1b6c0cb8849047a06ec4358153027e1ffc2dd4047807201160028214807f001401f827b019d00ce51981f902b206b448282c3064a00cc0028151069e0a9412889a100de0ad40658045008e25ec199804b017e07440c340cb855e0ad419c40c7800604d205fc33f03ca001414940ab82de000c028803a8133004c483407d804a0b82039c03900260132038c0b90b81017e00d83608017000c005405380420fa2027c02d00060894002803b0dca0f4414382790092075c039402185820b5c03e80ab0042013c029805f059e00c4038801b00a21f4c16a813b0f9d01c60bb8923018e0f8a02fc053004202ac001807d0076026402f8289033202fc369800b049a01c437740bf8156014c02f807d004202fc027405f813202ac001807d00a6013c010803100920b5c36c84d100160afc381805f022a1bd204cc07d015600840278053013202fc00182d708c102fe018842707ba10241c781211245026601080ab000601f416b86ed0512026437781190dcd023621383dd105d014e03a80aa809f02ac03a8053057e02ac001800b0042012403e82d7011a013c167868e809f013c084869101a2166a046c0ab0006014c0058021009201f416b803b0caa195c1268289033201c614c888c80a700840558049000601f416b807500a61924421865480a70964028803100a6039434c4053859e0a740de88250d1d013e0cc828900620b0407e889307960f240b88821100e10ac0ad8263105e0cec19e8271036a0d1c196835b06c60cdc34b40218156012400182d9004207343234021815601f405f8021003600b416c80cc804302fc010807d01560b6416b8003007600cc36086cd009e0664038805301b901c600186c10d9a023403840bf8156000c16c82d700160afc06586cd009e1b3c0cc80bf12810346094826700e9033616788410ef10086055800300fa0b6416b80cb0d9a1b14010851e81970b6422640ab81b602ac00381b304fe04d205ac1c90b7d02c60128252815701f4054c8eb0205029e38882cd0e29029638882cb0e25028e02a8134813f1c7402a809e80fb01f40b3409f859a1c8a04cc1ab00e9023e00186c500a21e42044c7190c120f6429b408380061bac02887d080ff1fe4410826e80fb000c0e540298052215a03dc0030092073a03cc0e30bdd01de0dc845080eb034c02740718006012443c80710b56191c36086cf025e07041d281c507fe09b2038c003006201c40248003013e210c02f407390f2222a038c22910821b62036c5230026192a032c24d04ca06ca02fc655002e16e2027c00308b100fe02880030092054402e400d818a000e00680a702fa012400180cb02ad000e0658003047600c4032800d009e017c036803f002e01ca01fc0310b9e17442e98587061e21bc122803e80cb08ec00680a707b600c4006806500da013c0d780170151019602f804f814e0564006c0cb00920034338804901a100360538099001a000e13c8002801b0034050800d009e022405681e102d2066a027c00d0142003402780ad00ca003426187a480cb130c006804f05961eb2027c00d009e028202cc31d00e2077a027c0a700b20b5c1f4831d001a01240278065065202ac0c482cb0f66076c315406580620034053808302e20aac00980e6809f0034056403f807e01fa006c0cb001900fe027841e801b08ec04780590092003419480aa801b0164006803100ee01d4051823d016201d4053803f01e203d40d4818100c900fe05383e9006221341ea81250266047c09f803f03ce05fc48780a504fe057a03ac01304ed00fe098838102c20c22006c03f00b201e403a8329001a06f407f87f9104209bc08e862080f3012402c8329015600fc03a8059065201e4475809480f30034080801305ed019603d8916807f) (ReplayFast.packedGroup 5 0x72000c001009a1162000c005000200940088013009201b404081990512081404583b9108e202c059803d0a05004e00280010d421aac10283c103d9004600280010006004429a804f0a79004600180010022004c01f8051009e1712028c0030172001c0c28079043500fe002800300a10096002800900060094026803f0a6a004c028c09f0cb900fe000800300a214f429d88e5016e01ec11b8539007e0112028c0010006004c02780a30cc9013e0608204809b000c298801301a500fe02a805a804b00140018025003b1c1c298807d0e19003e00e8533001e05bc02b8072804b00140018167009a05c407a8025007e0b82012c1250006009429e404d807e039a025c0050087000c0b34029829600a2012c025025500a60dd8026803307fc4864015811a1b4a006c10b075d002e052802900160034367804900ba014c13e400d800a002c014800d05f6010c361829d00ea06f4049400b801a0bec0288075002a012c005878301ae006200ac005001a0bec094807500a2012400a87870cf205dc0a74015859e023c0318074801b0014052804f0092013403a800d037a005403186210cf2032c04a805e80c706f403f88c8801b02940278051009201d4006867c809f00140528049005200ec361864700ba01d406580bd0a3e02c400e88e3032e1b344f0809a809b0294021c04b0052002c360854d015a01440838783037a03ea014c0030149002e0258003001601d401480430d9e147c011804900ba0af4100404380ea0b3c02181bd011d010e03a8043020e03ea014c003007600a403b84f68053000c01d800b020e0b4c31283350051012e05280a10006012c362808f002a033c311404b80060b3c067803a808f011c03a825e808f01d438885450196011c03a800700960a7c39582890e6216fc1188724809700140704047808e012c16784588097033c0018530808f085c0348075011100ce001804f0df900be06681d2804f06840914005800a00ca00dc031015500560dc8096801b006c0314005805e0014026802f032e00b4023804b001a014400289e1004e02ea006c051000a005400d8049001a024433e404b808e000c01780050076032c033804b0161019e0028003005e00b40cb884d13c20f8c03389c90105011e0168197000600bc0028047109a0f8c409806713922654041c04b0c8d019e001800500ce014401386ca80cf00140138796808f000c002804900cd00be04c8047004e065c001802f0106021429580030076032c2db80dd002e029a042c003032e020c01d82cd01be14940bd88dd0196005c064408385aa020c0de808513c1020e16780828133009c06380af032e))) (q (q (ReplayFast.packedGroup 4 0xffc1fe8241017d0036000800b001200ec01b80bd003e004c35386fb00d61ba400682790a51003603a80230019004e0028009003e0044000800b007600dc05e8021044a014c13c8113005e004c35085a70c86001c35688d3077e04ba009c0050002002c112800900760044029887905520f441438075006608340dd818f1032222c07b84c680230314004c0010012031c001800b04f200d40be822502de003c061817100520192007c00302050026001807b0012097c475800f00130014001871d11d61c22000c00503fa00240018001009600440b7802b00de004c03d801505120b8400b88e5046e04d42df80550572197a00bc003059604d402a82f504360274330872f002e01c200ac00302c5004e0018149026e24343864011809600e40fe8047019e23ac03d400f800a000c0b24009800a00ec00080cb001e0124004864b0dc616bc00b801a801300240fe803b000200e402380cf001e004401880490376032c14f88250575003e002803b019e07f401c804701961a842d38007024e1a92000c001014e003a008c00500921b4436c86490512066413986d700a61b6c0de8014801f003c17e80010d56001417086a0801f001401280010022000c0b3800303fa003c00182e10a7a004c05c8019000d004e00185c5036e2432008c00500ea) (ReplayFast.packedGroup 3 0x33c0b7800b01a225b441680b9041e010413880f110660494088872080230044005800700060034067816f0056004c00380030e16243447880d48027002c0038003001a033c0b7802b000204d4165805507b60764159865e8023001c00180b4801b0014005800d000e20b44b68271041e000c4198166801b0014003800300120154022806102cd0026063800781b6029c06d8049000e017401d8009019e0af40e94009800a036c03a80070012002c43c81bb12de072a004c0db009201740a88000800f00ec06d804904f200bc0534001801a001400880010016002401d8049087a00d43508007045e11644cd829f0376)) (q (ReplayFast.packedGroup 1 0x1ec00180a8800b001402180068003001c00180010016077410d803502de09e41128009001e01640de817100ca052c013400b802200140038003001a) (ReplayFast.packedGroup 0 0x802d0005000600280870001001603a800386ee000600280070002)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14879 : (runProg 6 (evenMask 217) (s14879,get4 s14879 0) p14879).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [63] 0 0 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6529 := (m.poolC false [24, 60] [15] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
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
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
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
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  intro h11 h13 h21 h50 h66 h75 h77 h83 h85 h89 h98 h110 h116 h118
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u21 (R u13 (R u1 Z211 1) 13) 21)
  have u9 := (R u13 (R u11 (R u1 Z417 1) 11) 13)
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
  have u46 := (R u110 Z2348 110)
  have u48 := Z2454
  have u112 := Z2455
  have u111 := (R u112 (R u110 Z2472 110) 112)
  have u108 := (R u112 (R u110 Z2477 110) 112)
  have u104 := (R u112 (R u110 Z2478 110) 112)
  have u128 := (R u112 (R u110 Z2479 110) 112)
  have u80 := (R u112 (R u110 Z2480 110) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u33 := (R u50 (R u49 Z2493 49) 50)
  have u17 := (R u50 (R u49 Z2494 49) 50)
  have u114 := (R u50 Z2522 50)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s14879 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z1786 u33 33) u51 51),Z3668,(R Z7089 u116 116)⟩,⟨(R (R Z405 u80 80) u104 104),(R u110 (R u98 Z2180 98) 110),Z4338,(R Z7266 u116 116)⟩,⟨Z989,Z2827,Z6746,Z7565⟩,⟨Z1351,Z3252,Z6879,Z7774⟩⟩,⟨⟨(R u11 (R u1 Z90 1) 11),(R (R (R Z1897 u5 5) u33 33) u53 53),Z3827,Z7138⟩,⟨(R u11 Z518 11),(R u13 Z2314 13),Z4534,(R Z7494 u83 83)⟩,⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R u113 Z2927 113),Z6798,(R Z7614 u83 83)⟩,⟨(R (R (R Z1412 u75 75) u83 83) u89 89),Z3351,Z6914,Z7801⟩⟩,⟨⟨Z177,Z1990,Z3877,Z7171⟩,⟨(R u13 (R (R Z643 u5 5) u9 9) 13),(R u113 Z2512 113),Z5202,Z7531⟩,⟨(R u21 Z1149 21),Z3046,(R Z6831 u89 89),(R Z7701 u89 89)⟩,⟨(R u21 (R u13 Z1486 13) 21),Z3449,(R (R Z6966 u83 83) u118 118),(R Z7824 u118 118)⟩⟩,⟨⟨(R Z294 u66 66),(R (R (R Z2108 u9 9) u33 33) u57 57),Z4170,(R (R Z7222 u83 83) u118 118)⟩,⟨Z897,Z2648,Z6723,Z7548⟩,⟨(R u96 Z1242 96),Z3152,Z6859,(R (R Z7720 u89 89) u116 116)⟩,⟨(R u96 Z1608 96),Z3559,(R (R Z7022 u116 116) u118 118),(R u96 Z1608 96)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z1814 u97 97),Z3699,(R (R Z7101 u83 83) u116 116)⟩,⟨Z472,Z2203,Z4362,(R (R Z7278 u116 116) u118 118)⟩,⟨Z993,Z2837,Z6755,(R (R (R Z7582 u83 83) u89 89) u116 116)⟩,⟨(R Z1355 u89 89),(R u48 (R u32 Z3280 32) 48),(R Z6895 u116 116),(R (R Z7782 u116 116) u118 118)⟩⟩,⟨⟨(R u1 Z100 1),(R Z1920 u97 97),Z3854,(R Z7146 u116 116)⟩,⟨(R u11 (R Z533 u9 9) 11),(R (R Z2347 u77 77) u111 111),Z4614,(R Z7498 u83 83)⟩,⟨(R u21 Z1101 21),Z2946,Z6802,(R (R Z7620 u83 83) u116 116)⟩,⟨(R u96 Z1450 96),Z3384,(R Z6948 u89 89),(R Z7806 u116 116)⟩⟩,⟨⟨Z187,Z2015,Z3886,Z7207⟩,⟨(R Z697 u46 46),(R (R u113 (R Z2521 u97 97) 113) u114 114),Z5660,Z7535⟩,⟨(R u21 Z1163 21),Z3075,(R Z6835 u89 89),(R (R Z7706 u89 89) u116 116)⟩,⟨(R u32 Z1530 32),Z3503,(R Z6983 u89 89),(R (R Z7836 u116 116) u118 118)⟩⟩,⟨⟨Z300,(R Z2131 u97 97),Z4210,(R Z7239 u89 89)⟩,⟨(R u50 Z901 50),(R (R Z2731 u85 85) u118 118),Z6728,(R Z7553 u116 116)⟩,⟨Z1255,Z3157,(R Z6863 u116 116),(R (R Z7724 u89 89) u118 118)⟩,⟨(R u96 Z1645 96),Z3615,(R Z7028 u118 118),(R u96 Z1645 96)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1828,Z3706,(R Z7120 u89 89)⟩,⟨Z477,Z2229,Z4430,(R Z7282 u116 116)⟩,⟨(R (R Z1037 u83 83) u116 116),Z2862,(R Z6759 u118 118),(R (R Z7599 u83 83) u116 116)⟩,⟨Z1360,Z3320,(R Z6904 u83 83),(R Z7786 u116 116)⟩⟩,⟨⟨(R u1 Z104 1),Z1934,Z3866,(R Z7153 u118 118)⟩,⟨(R u11 Z567 11),(R u112 (R u110 Z2386 110) 112),Z4702,(R Z7514 u89 89)⟩,⟨Z1133,Z2965,(R (R Z6807 u83 83) u89 89),(R (R Z7624 u83 83) u118 118)⟩,⟨(R u96 Z1457 96),Z3395,(R Z6953 u116 116),(R Z7810 u118 118)⟩⟩,⟨⟨(R Z191 u66 66),(R (R Z2024 u104 104) u111 111),Z4102,Z7211⟩,⟨(R (R (R Z774 u77 77) u80 80) u111 111),(R u50 (R u49 Z2527 49) 50),Z6393,Z7539⟩,⟨(R u32 Z1203 32),(R (R (R Z3104 u108 108) u116 116) u128 128),(R Z6850 u116 116),(R Z7711 u89 89)⟩,⟨(R u96 Z1546 96),Z3521,(R (R Z6987 u89 89) u118 118),(R Z7841 u116 116)⟩⟩,⟨⟨Z349,Z2136,Z4270,(R (R Z7243 u89 89) u118 118)⟩,⟨(R (R Z932 u66 66) u114 114),(R u50 Z2752 50),Z6734,(R Z7557 u118 118)⟩,⟨Z1307,(R Z3182 u46 46),Z6867,(R Z7729 u89 89)⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),Z3644,Z7045,(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z1873,Z3821,(R Z7124 u89 89)⟩,⟨(R Z506 u66 66),Z2295,Z4454,Z7292⟩,⟨(R u21 Z1044 21),(R (R (R Z2890 u104 104) u118 118) u128 128),Z6763,(R (R Z7606 u83 83) u116 116)⟩,⟨Z1375,Z3326,Z6910,(R Z7797 u116 116)⟩⟩,⟨⟨Z141,(R u110 Z1959 110),Z3871,(R Z7160 u116 116)⟩,⟨(R u13 Z621 13),(R u110 Z2399 110),Z4940,(R Z7518 u89 89)⟩,⟨(R (R Z1144 u85 85) u118 118),(R Z2997 u114 114),(R (R Z6813 u83 83) u118 118),(R Z7697 u89 89)⟩,⟨(R u21 (R u13 Z1480 13) 21),Z3430,Z6957,(R (R Z7818 u116 116) u118 118)⟩⟩,⟨⟨Z247,(R u48 Z2048 48),Z4134,(R (R Z7216 u83 83) u89 89)⟩,⟨Z883,(R u113 Z2613 113),Z6717,Z7544⟩,⟨(R u96 Z1235 96),Z3115,Z6854,(R Z7716 u89 89)⟩,⟨(R u96 Z1602 96),Z3528,(R Z7003 u116 116),Z7849⟩⟩,⟨⟨Z380,(R u110 Z2169 110),Z4314,Z7258⟩,⟨(R (R Z958 u17 17) u51 51),(R (R Z2810 u51 51) u53 53),Z6740,Z7561⟩,⟨Z1316,Z3222,(R Z6871 u116 116),(R Z7770 u116 116)⟩,⟨(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),Z3651,(R Z7082 u83 83),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),(R (R Z1788 u33 33) u51 51),Z3670,(R Z7090 u118 118)⟩,⟨(R u65 Z441 65),(R u110 Z2181 110),Z4342,(R Z7267 u118 118)⟩,⟨Z990,Z2833,Z6750,Z7566⟩,⟨Z1352,(R (R Z3260 u111 111) u128 128),Z6884,Z7775⟩⟩,⟨⟨(R u1 Z91 1),Z1911,Z3829,(R Z7139 u116 116)⟩,⟨(R u11 Z519 11),(R u13 Z2315 13),Z4538,(R (R Z7495 u83 83) u116 116)⟩,⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R u113 Z2930 113),Z6799,(R Z7615 u83 83)⟩,⟨Z1413,Z3372,Z6915,(R (R Z7803 u116 116) u118 118)⟩⟩,⟨⟨Z184,Z1993,Z3878,(R Z7202 u83 83)⟩,⟨(R u13 (R (R Z644 u5 5) u9 9) 13),(R u113 Z2515 113),Z5241,Z7532⟩,⟨(R u21 Z1159 21),Z3049,(R Z6832 u89 89),(R Z7703 u89 89)⟩,⟨(R (R (R Z1513 u77 77) u85 85) u89 89),Z3456,(R Z6968 u83 83),Z7827⟩⟩,⟨⟨(R Z295 u66 66),(R (R (R Z2109 u9 9) u33 33) u57 57),Z4174,(R Z7224 u83 83)⟩,⟨(R u50 Z898 50),(R u113 Z2718 113),Z6724,Z7550⟩,⟨(R u96 Z1244 96),Z3154,Z6860,(R (R Z7721 u89 89) u116 116)⟩,⟨(R u32 Z1642 32),Z3560,(R Z7023 u116 116),(R u32 Z1642 32)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z1815 u97 97),Z3701,(R (R Z7102 u83 83) u118 118)⟩,⟨Z473,(R u11 Z2204 11),Z4370,(R Z7279 u116 116)⟩,⟨Z999,Z2838,Z6756,(R (R (R Z7583 u83 83) u89 89) u118 118)⟩,⟨(R Z1356 u89 89),(R u48 (R u32 Z3284 32) 48),(R Z6896 u118 118),(R Z7783 u116 116)⟩⟩,⟨⟨(R u1 Z101 1),(R Z1922 u97 97),Z3855,(R Z7147 u118 118)⟩,⟨(R u11 (R Z536 u9 9) 11),(R u112 (R u110 Z2375 110) 112),Z4654,(R Z7499 u83 83)⟩,⟨(R u21 Z1102 21),Z2958,Z6803,(R (R Z7621 u83 83) u116 116)⟩,⟨(R u96 Z1451 96),Z3385,Z6950,(R Z7807 u116 116)⟩⟩,⟨⟨(R Z188 u66 66),Z2016,Z3998,Z7208⟩,⟨Z724,(R u50 (R u49 Z2523 49) 50),Z5733,Z7536⟩,⟨(R u21 Z1164 21),Z3082,(R Z6837 u89 89),(R (R Z7707 u89 89) u118 118)⟩,⟨(R u32 Z1532 32),Z3505,(R Z6984 u89 89),(R Z7837 u116 116)⟩⟩,⟨⟨(R Z323 u5 5),(R Z2133 u97 97),Z4234,(R Z7240 u89 89)⟩,⟨(R u50 Z902 50),(R u50 Z2746 50),Z6729,(R Z7554 u116 116)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z3158,(R Z6864 u118 118),(R (R Z7725 u89 89) u118 118)⟩,⟨(R u96 Z1648 96),Z3617,Z7039,(R u96 Z1648 96)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u98 Z1848 98),Z3756,(R Z7121 u89 89)⟩,⟨Z478,(R (R (R Z2238 u75 75) u108 108) u111 111),Z4434,(R Z7284 u118 118)⟩,⟨(R (R Z1038 u83 83) u116 116),Z2864,Z6760,(R (R Z7600 u83 83) u118 118)⟩,⟨Z1362,Z3321,(R Z6906 u89 89),(R Z7788 u118 118)⟩⟩,⟨⟨(R u65 Z115 65),(R (R Z1950 u34 34) u46 46),Z3868,Z7157⟩,⟨(R (R (R Z614 u75 75) u80 80) u108 108),(R u112 (R u110 Z2387 110) 112),Z4706,(R Z7515 u89 89)⟩,⟨Z1138,(R Z2993 u114 114),(R Z6809 u83 83),(R (R Z7625 u83 83) u118 118)⟩,⟨(R u96 Z1458 96),Z3424,(R Z6954 u118 118),(R Z7811 u118 118)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z2027 u104 104) u111 111),Z4122,Z7212⟩,⟨(R u48 (R u32 Z793 32) 48),(R u50 (R u49 Z2529 49) 50),(R Z6529 u89 89),(R Z7540 u116 116)⟩,⟨(R u32 Z1210 32),Z3105,(R Z6851 u118 118),(R (R Z7712 u89 89) u116 116)⟩,⟨(R u96 Z1547 96),Z3522,(R Z6988 u89 89),(R Z7842 u116 116)⟩⟩,⟨⟨Z352,Z2146,Z4286,(R Z7244 u89 89)⟩,⟨(R (R Z933 u66 66) u114 114),(R u50 Z2753 50),(R Z6735 u83 83),(R Z7558 u118 118)⟩,⟨Z1311,(R Z3184 u46 46),Z6868,(R Z7730 u89 89)⟩,⟨(R u98 Z1749 98),Z3645,(R Z7047 u116 116),(R u98 Z1749 98)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z1893 u5 5) u33 33),Z3823,(R Z7125 u89 89)⟩,⟨(R Z507 u66 66),Z2307,Z4458,(R (R Z7490 u83 83) u89 89)⟩,⟨(R u21 (R (R Z1063 u5 5) u17 17) 21),(R (R (R (R Z2892 u104 104) u116 116) u118 118) u128 128),(R Z6793 u83 83),(R (R Z7607 u83 83) u118 118)⟩,⟨(R u11 Z1376 11),Z3327,(R Z6911 u116 116),(R Z7798 u118 118)⟩⟩,⟨⟨Z153,(R u110 (R u98 Z1968 98) 110),Z3872,(R Z7161 u116 116)⟩,⟨(R u13 Z622 13),(R u48 Z2403 48),Z4946,(R Z7519 u89 89)⟩,⟨(R (R Z1145 u85 85) u118 118),(R (R Z3023 u51 51) u57 57),(R Z6814 u83 83),(R Z7698 u89 89)⟩,⟨(R u21 (R u13 Z1483 13) 21),Z3445,Z6958,(R Z7819 u116 116)⟩⟩,⟨⟨Z267,Z2083,Z4138,(R Z7218 u83 83)⟩,⟨Z894,(R u113 Z2615 113),(R Z6718 u83 83),Z7545⟩,⟨(R u96 Z1236 96),Z3121,Z6856,(R Z7717 u89 89)⟩,⟨(R u96 Z1605 96),Z3533,(R Z7004 u118 118),(R u96 Z1605 96)⟩⟩,⟨⟨Z382,(R u98 Z2170 98),Z4318,(R Z7259 u116 116)⟩,⟨(R (R Z959 u17 17) u51 51),(R (R Z2813 u51 51) u53 53),(R Z6742 u116 116),Z7562⟩,⟨Z1317,Z3234,(R Z6872 u116 116),(R Z7771 u118 118)⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),Z3663,(R Z7084 u89 89),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z1789 u33 33) u51 51),Z3677,Z7092⟩,⟨(R (R (R Z455 u75 75) u77 77) u89 89),(R u98 Z2182 98),Z4350,Z7268⟩,⟨Z991,Z2834,(R Z6751 u83 83),(R (R Z7579 u83 83) u89 89)⟩,⟨Z1353,(R (R Z3261 u111 111) u128 128),Z6887,(R Z7776 u116 116)⟩⟩,⟨⟨(R u1 Z92 1),(R Z1918 u97 97),Z3830,(R Z7140 u118 118)⟩,⟨(R u11 Z522 11),(R u110 Z2327 110),Z4546,(R (R Z7496 u83 83) u118 118)⟩,⟨Z1095,(R u113 Z2933 113),(R Z6800 u116 116),(R (R (R Z7618 u83 83) u116 116) u118 118)⟩,⟨(R u96 Z1445 96),Z3375,Z6916,(R Z7804 u116 116)⟩⟩,⟨⟨Z185,Z1996,Z3879,(R Z7204 u89 89)⟩,⟨Z671,(R u113 Z2517 113),Z5357,(R Z7533 u116 116)⟩,⟨(R u21 Z1160 21),Z3051,(R (R Z6833 u89 89) u116 116),(R Z7704 u89 89)⟩,⟨(R (R (R Z1517 u77 77) u85 85) u89 89),Z3500,(R Z6969 u83 83),(R (R Z7833 u116 116) u118 118)⟩⟩,⟨⟨(R Z296 u66 66),Z2116,Z4182,(R Z7225 u83 83)⟩,⟨(R u50 Z899 50),(R u113 Z2719 113),(R Z6725 u116 116),Z7551⟩,⟨(R u96 Z1245 96),Z3155,Z6861,(R (R Z7722 u89 89) u116 116)⟩,⟨(R u96 Z1643 96),Z3561,(R Z7024 u116 116),(R u96 Z1643 96)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1817 u97 97),Z3703,(R Z7104 u83 83)⟩,⟨Z474,(R u11 Z2205 11),Z4422,(R Z7280 u116 116)⟩,⟨Z1005,Z2839,Z6757,(R (R Z7586 u83 83) u89 89)⟩,⟨(R Z1357 u89 89),Z3317,Z6898,(R Z7784 u116 116)⟩⟩,⟨⟨(R u11 (R u1 Z102 1) 11),(R Z1923 u97 97),Z3856,Z7149⟩,⟨(R u11 (R Z538 u9 9) 11),(R u112 (R u110 Z2376 110) 112),Z4666,(R Z7500 u83 83)⟩,⟨(R u21 Z1105 21),Z2962,Z6804,(R (R Z7622 u83 83) u116 116)⟩,⟨(R u96 Z1452 96),Z3388,Z6951,(R Z7808 u118 118)⟩⟩,⟨⟨(R Z189 u66 66),Z2019,Z4070,(R Z7209 u116 116)⟩,⟨(R u13 (R u11 Z735 11) 13),(R u50 (R u49 Z2524 49) 50),Z6177,Z7537⟩,⟨Z1167,(R (R (R Z3099 u108 108) u116 116) u128 128),Z6848,(R Z7708 u89 89)⟩,⟨(R u32 Z1534 32),Z3506,(R Z6985 u89 89),(R Z7838 u116 116)⟩⟩,⟨⟨(R Z326 u5 5),(R Z2134 u97 97),Z4254,(R Z7241 u89 89)⟩,⟨(R u50 Z903 50),(R u50 Z2747 50),Z6730,(R Z7555 u116 116)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z3163,Z6865,(R (R Z7726 u89 89) u118 118)⟩,⟨(R u96 Z1649 96),Z3619,(R Z7042 u89 89),(R u96 Z1649 96)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z1869 u104 104) u108 108) u116 116),Z3763,(R (R Z7122 u89 89) u116 116)⟩,⟨Z479,(R (R (R Z2240 u75 75) u108 108) u111 111),Z4442,(R Z7286 u118 118)⟩,⟨(R (R Z1039 u83 83) u116 116),Z2865,Z6761,(R Z7602 u83 83)⟩,⟨Z1371,Z3323,Z6908,(R Z7790 u118 118)⟩⟩,⟨⟨(R u65 Z118 65),(R u110 (R u98 Z1955 98) 110),Z3869,(R (R Z7158 u116 116) u118 118)⟩,⟨(R (R (R Z616 u75 75) u80 80) u108 108),(R u112 (R u110 Z2388 110) 112),Z4921,(R (R Z7516 u89 89) u116 116)⟩,⟨(R Z1142 u85 85),(R Z2994 u114 114),(R Z6811 u83 83),(R (R Z7626 u83 83) u118 118)⟩,⟨Z1466,Z3427,Z6955,Z7812⟩⟩,⟨⟨(R u65 Z227 65),(R u48 Z2032 48),Z4126,Z7213⟩,⟨(R u48 (R u32 Z797 32) 48),(R u50 (R u49 Z2531 49) 50),Z6713,(R Z7541 u118 118)⟩,⟨(R u32 Z1219 32),Z3108,Z6852,(R (R Z7713 u89 89) u118 118)⟩,⟨(R u96 Z1556 96),Z3524,(R Z6990 u89 89),(R Z7844 u118 118)⟩⟩,⟨⟨Z353,(R u110 (R u98 Z2167 98) 110),Z4294,(R Z7245 u89 89)⟩,⟨(R (R Z934 u66 66) u114 114),Z2754,(R Z6737 u89 89),(R Z7559 u118 118)⟩,⟨Z1313,(R u110 Z3190 110),(R (R Z6869 u116 116) u118 118),(R Z7731 u89 89)⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u114 114),Z3647,(R Z7048 u118 118),(R (R u98 (R Z1759 u97 97) 98) u114 114)⟩⟩⟩,⟨⟨⟨Z88,(R (R (R Z1894 u5 5) u33 33) u53 53),Z3824,(R Z7126 u89 89)⟩,⟨(R Z510 u66 66),Z2312,Z4462,(R Z7492 u83 83)⟩,⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),(R u113 Z2921 113),(R Z6795 u89 89),(R (R Z7612 u83 83) u116 116)⟩,⟨(R u11 Z1380 11),Z3328,(R Z6912 u118 118),Z7799⟩⟩,⟨⟨Z155,Z1977,Z3874,(R Z7162 u116 116)⟩,⟨(R u13 Z628 13),(R u48 Z2411 48),Z4985,(R Z7520 u89 89)⟩,⟨(R (R Z1146 u85 85) u118 118),(R (R Z3025 u51 51) u57 57),(R Z6816 u83 83),(R (R Z7699 u89 89) u116 116)⟩,⟨(R u21 Z1484 21),Z3446,(R Z6962 u83 83),(R Z7820 u116 116)⟩⟩,⟨⟨(R Z270 u5 5),(R (R Z2104 u33 33) u57 57),Z4146,(R Z7220 u83 83)⟩,⟨Z895,(R (R Z2626 u83 83) u116 116),(R Z6720 u89 89),(R Z7546 u116 116)⟩,⟨(R u96 Z1238 96),(R (R Z3127 u53 53) u57 57),(R Z6857 u116 116),(R (R (R Z7718 u89 89) u116 116) u118 118)⟩,⟨(R u96 Z1606 96),Z3555,(R Z7011 u118 118),(R u96 Z1606 96)⟩⟩,⟨⟨(R (R Z403 u80 80) u104 104),(R u98 Z2171 98),Z4326,Z7264⟩,⟨(R (R Z960 u17 17) u51 51),Z2821,Z6744,Z7563⟩,⟨Z1327,Z3236,(R Z6873 u116 116),Z7772⟩,⟨Z1765,Z3665,Z7087,Z1765⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z1791 u33 33) u51 51),Z3688,Z7094⟩,⟨Z459,Z2189,Z4354,Z7270⟩,⟨Z992,Z2836,(R Z6753 u89 89),(R (R Z7581 u83 83) u89 89)⟩,⟨(R Z1354 u89 89),(R u48 (R u32 Z3274 32) 48),(R Z6890 u89 89),Z7781⟩⟩,⟨⟨(R u11 (R u1 Z99 1) 11),(R Z1919 u97 97),Z3852,Z7145⟩,⟨(R u11 Z531 11),Z2338,Z4550,(R Z7497 u83 83)⟩,⟨(R u21 Z1096 21),(R u113 Z2936 113),(R Z6801 u118 118),(R (R Z7619 u83 83) u116 116)⟩,⟨(R u96 Z1446 96),Z3378,(R Z6946 u83 83),(R Z7805 u116 116)⟩⟩,⟨⟨Z186,Z2001,Z3884,Z7206⟩,⟨(R u13 Z676 13),(R u113 Z2519 113),Z5368,(R Z7534 u118 118)⟩,⟨(R u21 Z1161 21),Z3052,(R (R Z6834 u89 89) u118 118),(R Z7705 u89 89)⟩,⟨(R (R (R Z1518 u77 77) u85 85) u89 89),Z3501,(R Z6970 u83 83),(R (R Z7834 u116 116) u118 118)⟩⟩,⟨⟨(R Z298 u66 66),(R Z2130 u97 97),Z4186,(R Z7226 u83 83)⟩,⟨Z900,(R u113 Z2724 113),Z6727,(R (R Z7552 u116 116) u118 118)⟩,⟨(R u96 Z1247 96),Z3156,Z6862,(R (R Z7723 u89 89) u118 118)⟩,⟨(R u96 Z1644 96),Z3613,(R Z7025 u116 116),(R u96 Z1644 96)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1818,Z3704,(R Z7119 u89 89)⟩,⟨Z475,(R u11 Z2209 11),Z4426,(R Z7281 u116 116)⟩,⟨Z1029,Z2841,(R Z6758 u116 116),(R (R Z7587 u83 83) u89 89)⟩,⟨(R Z1358 u89 89),Z3319,Z6903,(R Z7785 u116 116)⟩⟩,⟨⟨(R u11 (R u1 Z103 1) 11),Z1924,Z3859,(R Z7152 u116 116)⟩,⟨Z565,(R u112 (R u110 Z2385 110) 112),Z4694,(R Z7513 u89 89)⟩,⟨Z1121,(R u50 Z2964 50),Z6805,(R (R Z7623 u83 83) u118 118)⟩,⟨(R u96 Z1456 96),Z3393,Z6952,(R Z7809 u118 118)⟩⟩,⟨⟨(R Z190 u66 66),Z2022,Z4078,(R Z7210 u118 118)⟩,⟨(R (R (R (R Z773 u75 75) u77 77) u80 80) u111 111),(R u50 (R u49 Z2526 49) 50),Z6179,Z7538⟩,⟨(R (R Z1196 u83 83) u85 85),(R (R (R Z3103 u108 108) u116 116) u128 128),Z6849,(R Z7710 u89 89)⟩,⟨(R u32 Z1535 32),Z3519,(R (R Z6986 u89 89) u116 116),(R Z7840 u116 116)⟩⟩,⟨⟨Z348,(R Z2135 u97 97),Z4262,(R (R Z7242 u89 89) u116 116)⟩,⟨Z920,Z2749,Z6731,(R Z7556 u116 116)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R Z3181 u46 46),Z6866,(R Z7727 u89 89)⟩,⟨(R u96 Z1652 96),Z3620,Z7044,(R u96 Z1652 96)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z1871,Z3820,(R (R Z7123 u89 89) u118 118)⟩,⟨Z489,(R u48 Z2254 48),Z4450,Z7291⟩,⟨(R (R Z1040 u83 83) u116 116),Z2866,Z6762,(R Z7604 u83 83)⟩,⟨(R u11 Z1374 11),Z3325,Z6909,Z7795⟩⟩,⟨⟨(R u65 Z127 65),(R u98 Z1957 98),Z3870,(R Z7159 u116 116)⟩,⟨(R (R Z617 u80 80) u108 108),(R u112 (R u110 Z2389 110) 112),Z4924,(R (R Z7517 u89 89) u118 118)⟩,⟨(R (R Z1143 u85 85) u118 118),(R Z2996 u114 114),(R (R Z6812 u83 83) u116 116),(R Z7630 u83 83)⟩,⟨(R u21 Z1477 21),Z3428,Z6956,Z7815⟩⟩,⟨⟨(R u65 Z233 65),(R u48 Z2044 48),Z4130,Z7214⟩,⟨(R u113 (R u65 Z866 65) 113),(R u113 Z2612 113),Z6714,Z7543⟩,⟨(R u96 Z1232 96),Z3109,Z6853,(R Z7714 u89 89)⟩,⟨(R u32 Z1582 32),Z3525,(R Z6991 u89 89),(R Z7847 u118 118)⟩⟩,⟨⟨Z379,(R u110 Z2168 110),Z4306,(R Z7246 u89 89)⟩,⟨Z944,Z2787,Z6739,(R Z7560 u118 118)⟩,⟨Z1315,Z3211,(R Z6870 u116 116),Z7769⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),Z3649,Z7050,(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R Z1896 u5 5) u33 33) u53 53),Z3825,Z7137⟩,⟨(R Z511 u66 66),(R u13 Z2313 13),Z4526,(R Z7493 u83 83)⟩,⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R u113 Z2924 113),Z6797,(R (R Z7613 u83 83) u118 118)⟩,⟨(R (R (R Z1410 u75 75) u83 83) u89 89),Z3335,Z6913,Z7800⟩⟩,⟨⟨Z165,Z1989,Z3875,Z7170⟩,⟨(R u13 Z634 13),(R u113 Z2511 113),Z5196,(R Z7521 u89 89)⟩,⟨Z1148,Z3031,(R Z6830 u89 89),(R (R Z7700 u89 89) u118 118)⟩,⟨(R u13 Z1485 13),Z3447,(R (R Z6965 u83 83) u116 116),(R Z7821 u116 116)⟩⟩,⟨⟨(R Z272 u5 5),(R (R (R Z2107 u9 9) u33 33) u57 57),Z4154,(R (R Z7221 u83 83) u116 116)⟩,⟨(R u50 Z896 50),(R u50 Z2643 50),Z6722,(R Z7547 u118 118)⟩,⟨(R u96 Z1241 96),(R (R Z3130 u53 53) u57 57),(R Z6858 u118 118),(R (R Z7719 u89 89) u116 116)⟩,⟨(R u96 Z1607 96),Z3557,(R Z7017 u118 118),(R u96 Z1607 96)⟩⟩,⟨⟨(R (R Z404 u80 80) u104 104),(R u110 (R u98 Z2179 98) 110),Z4334,Z7265⟩,⟨(R (R Z962 u17 17) u51 51),Z2822,Z6745,Z7564⟩,⟨Z1348,Z3248,Z6878,Z7773⟩,⟨Z1783,Z3666,Z7088,Z1783⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14879 ok14879)
