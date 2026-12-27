import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s32120 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 3178821) (lf 286731) (lf 286731)) (node (lf 3288670247) (lf 8043564128240474112028) (lf 3288670247) (lf 3288670247)) (node (lf 114912455614601) (lf 725157614459142152) (lf 114912455614601) (lf 114912455614601)) (node (lf 139104396091597) (lf 129754318340146) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 7526974222789667537028) (lf 3252619) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11879686313) (lf 7600896314765679738910) (lf 11879686313) (lf 11879686313)) (node (lf 16174948497) (lf 1157560355305472038) (lf 16174948497) (lf 16174948497)) (lf 1684415537923153974)) (node (node (lf 30238650343447) (lf 1144024264971190307) (lf 30238650343447) (lf 30238650343447)) (node (lf 9076653868811560468630) (lf 9298239969427482083368) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16711885015) (lf 115457848393736) (lf 16711885015) (lf 16711885015)) (lf 69827243663423)) (node (node (lf 12684861581) (lf 7600770210677578252312) (lf 12684861581) (lf 12684861581)) (node (lf 4228309023) (lf 8855337977568157040698) (lf 4228309023) (lf 4228309023)) (node (lf 17114587355) (lf 130851950936086) (lf 17114587355) (lf 17114587355)) (lf 3277079))) (node (node (node (lf 1188989885655154697) (lf 3457359) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 828759099802173576) (lf 7527172387765978988572) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 14631420042) (lf 1157507577001721868) (lf 14631420042) (lf 14631420042)) (node (lf 69826438324303) (lf 130857722298476) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 9961593105863934074890) (lf 3416479) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 12483739827) (lf 7896161313535881281566) (lf 12483739827) (lf 12483739827)) (node (lf 7852433491) (lf 15973228654) (lf 7852433491) (lf 7852433491)) (lf 8121131065)) (node (node (lf 963870386419859607) (lf 5829873768000938803216) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 16711622837) (lf 9150404811357684154414) (lf 16711622837) (lf 16711622837)) (node (lf 12765696389844770185242) (lf 82472767504396) (lf 12765696389844770185242) (lf 12765696389844770185242)) (lf 2105473)) (node (node (lf 122606218076311) (lf 9150404799263056248856) (lf 122606218076311) (lf 122606218076311)) (node (lf 516153) (lf 9298077857433082495048) (lf 516153) (lf 516153)) (node (lf 1827033) (lf 9076536759274302636058) (lf 1827033) (lf 1827033)) (lf 3473693))) (node (node (node (lf 1006739467) (lf 3375457) (lf 1006739467) (lf 1006739467)) (node (lf 1062952877763625100) (lf 8855419025868775440412) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 12322848423588720590862) (lf 1157559254183215118) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 1974385) (lf 9076870038840868192306) (lf 1974385) (lf 1974385))) (node (node (lf 26939175837705) (lf 927820693310300176) (lf 26939175837705) (lf 26939175837705)) (node (lf 12416622757) (lf 9371729708147047514152) (lf 12416622757) (lf 12416622757)) (node (lf 103367511432038939215151126) (lf 1157560357452955718) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 69827243499579)) (node (node (lf 50031738724379) (lf 9297915697060171284496) (lf 50031738724379) (lf 50031738724379)) (node (lf 855787295844221082) (lf 7896161322331974303790) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 6241869909) (lf 6124994650483552600078) (lf 6241869909) (lf 6241869909)) (lf 3285391)) (node (node (lf 1319069) (lf 8855401009271242670104) (lf 1319069) (lf 1319069)) (node (lf 1548449) (lf 9372062992111659581512) (lf 1548449) (lf 1548449)) (node (lf 2023663) (lf 91270471270436) (lf 2023663) (lf 2023663)) (lf 3326247))) (node (node (node (lf 42333143965709) (lf 3342697) (lf 42333143965709) (lf 42333143965709)) (node (lf 1071961176731410574) (lf 8043555122140730982430) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 7583965263) (lf 1157522971104264218) (lf 7583965263) (lf 7583965263)) (lf 1675405039931916340)) (node (node (lf 10537345157) (lf 963862685005709347) (lf 10537345157) (lf 10537345157)) (node (lf 135802102669491) (lf 9150485872852442087464) (lf 135802102669491) (lf 135802102669491)) (node (lf 8191327264458147414166) (lf 7748272096877392019464) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 114852675792889672658419804)) (node (node (lf 120407194820747) (lf 9372080975723843518480) (lf 120407194820747) (lf 120407194820747)) (node (lf 12685107381) (lf 9150422830154240180278) (lf 12685107381) (lf 12685107381)) (node (lf 14832803997) (lf 115458251046926) (lf 14832803997) (lf 14832803997)) (lf 3326217)) (node (node (lf 94569275629700) (lf 9297870667660967264284) (lf 94569275629700) (lf 94569275629700)) (node (lf 47834058006599) (lf 9371909876321398472788) (lf 47834058006599) (lf 47834058006599)) (node (lf 8255283307) (lf 8781541981979301953572) (lf 8255283307) (lf 8255283307)) (lf 3391797)))) (node (node (node (node (lf 9463472261) (lf 3342661) (lf 9463472261) (lf 9463472261)) (node (lf 89462576903014139050622984) (lf 7896026204447548293148) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 114362699792520) (lf 9127075848) (lf 114362699792520) (lf 114362699792520)) (node (lf 138554573168844) (lf 137450899849266) (lf 138554573168844) (lf 138554573168844))) (node (node (lf 7527046286980976582788) (lf 3375481) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 16174686377) (lf 8855274911780210950174) (lf 16174686377) (lf 16174686377)) (node (lf 185823237144659) (lf 17248436274) (lf 185823237144659) (lf 185823237144659)) (lf 140204444672215)) (node (node (lf 1252030385236410391) (lf 1117010363385823267) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 8120639543) (lf 8043564137036567134252) (lf 8120639543) (lf 8120639543)) (node (lf 14564368537) (lf 135249057988616) (lf 14564368537) (lf 14564368537)) (lf 115457138711704186634616894)) (node (node (lf 17044242358287) (lf 9297870665461944008728) (lf 17044242358287) (lf 17044242358287)) (node (lf 8523341855) (lf 8855364999165921312826) (lf 8523341855) (lf 8523341855)) (node (lf 14967038111) (lf 7305712376390724501526) (lf 14967038111) (lf 14967038111)) (lf 3408153))) (node (node (node (lf 110510650499205) (lf 3277139) (lf 110510650499205) (lf 110510650499205)) (node (lf 59926403915789) (lf 8043681221830785957916) (lf 59926403915789) (lf 59926403915789)) (node (lf 7315496973) (lf 17248124940) (lf 7315496973) (lf 7315496973)) (node (lf 13503521126143666798638) (lf 134156391448686) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 96217938927759) (lf 3539325) (lf 96217938927759) (lf 96217938927759)) (node (lf 64324987412517) (lf 8855419026968287068190) (lf 64324987412517) (lf 64324987412517)) (node (lf 14564368595) (lf 17248977012) (lf 14564368595) (lf 14564368595)) (lf 136905641107641)) (node (node (lf 84628054252200188107210760) (lf 8043483056850111528976) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1531963) (lf 9150422825756193669166) (lf 1531963) (lf 1531963)) (node (lf 16846135515) (lf 7748326142271943819276) (lf 16846135515) (lf 16846135515)) (lf 1056881)) (node (node (lf 122606218043535) (lf 7600959361861928157208) (lf 122606218043535) (lf 122606218043535)) (node (lf 499761) (lf 9150512912042392404040) (lf 499761) (lf 499761)) (node (lf 1810649) (lf 8781397861293667696666) (lf 1810649) (lf 1810649)) (lf 3490079))) (node (node (node (lf 10403029131) (lf 3490145) (lf 10403029131) (lf 10403029131)) (node (lf 61026184060943) (lf 9298239962830412316700) (lf 61026184060943) (lf 61026184060943)) (node (lf 14027448463) (lf 10805755926) (lf 14027448463) (lf 14027448463)) (node (lf 132507192107185) (lf 9003083080138081812562) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 82209907429036952849072136) (lf 1116976278524944408) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 16443220149) (lf 8855256902879259574312) (lf 16443220149) (lf 16443220149)) (node (lf 119311441748119) (lf 1157560360003092588) (lf 119311441748119) (lf 119311441748119)) (lf 13946306040904549089338)) (node (node (lf 50031738707979) (lf 9371765723749927010320) (lf 50031738707979) (lf 50031738707979)) (node (lf 1126003273486450842) (lf 9371909855430677545006) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 6241820749) (lf 9224047654872394416142) (lf 6241820749) (lf 6241820749)) (lf 3350935)) (node (node (lf 319523) (lf 6346391615862070296604) (lf 319523) (lf 319523)) (node (lf 2105529) (lf 9372062994310682837068) (lf 2105529) (lf 2105529)) (node (lf 2023591) (lf 9076545771971115532324) (lf 2023591) (lf 2023591)) (lf 3457325))) (node (node (node (lf 9887797112474236461066) (lf 3244399) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 3288719405) (lf 7600842271570151194654) (lf 3288719405) (lf 3288719405)) (node (lf 5436448785) (lf 11007172644) (lf 5436448785) (lf 5436448785)) (lf 136905641074869)) (node (node (lf 14295441541) (lf 1080959575597105187) (lf 14295441541) (lf 14295441541)) (node (lf 105015642841239) (lf 7896134297435675148328) (lf 105015642841239) (lf 105015642841239)) (node (lf 9076798001593970114710) (lf 8707556831907562078216) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 114852675792886373586534460)) (node (node (lf 981871590655615114) (lf 7822122132363240767512) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 12685058221) (lf 9371846809433940754486) (lf 12685058221) (lf 12685058221)) (node (lf 6376087639) (lf 135249460641806) (lf 6376087639) (lf 6376087639)) (lf 3326221)) (node (node (lf 30239724216359) (lf 7600815248872875294748) (lf 30239724216359) (lf 30239724216359)) (node (lf 179226167328839) (lf 9298239994716249522262) (lf 179226167328839) (lf 179226167328839)) (node (lf 62129722712141) (lf 9224480012531250675748) (lf 62129722712141) (lf 62129722712141)) (lf 3424567)))) (node (node (node (node (lf 11074117765) (lf 3260743) (lf 11074117765) (lf 11074117765)) (node (lf 97318121824393) (lf 7600896313666168111132) (lf 97318121824393) (lf 97318121824393)) (node (lf 14698537165) (lf 1157554855733985288) (lf 14698537165) (lf 14698537165)) (node (lf 1135039063399170220) (lf 134153707094086) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 43432789811215) (lf 3506553) (lf 43432789811215) (lf 43432789811215)) (node (lf 11289668611578937106466) (lf 7600959365160463040542) (lf 11289668611578937106466) (lf 11289668611578937106466)) (node (lf 119861130461395) (lf 17248600134) (lf 119861130461395) (lf 119861130461395)) (lf 17114783959)) (node (node (lf 1252047979033116695) (lf 5756068777307456864272) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 8120639529) (lf 9371864818334892130348) (lf 8120639529) (lf 8120639529)) (node (lf 9150562459341049888920) (lf 8781596009781667708936) (lf 9150562459341049888920) (lf 9150562459341049888920)) (lf 140204578889951)) (node (node (lf 52228882915343) (lf 7379454317788934766616) (lf 52228882915343) (lf 52228882915343)) (node (lf 17114325179) (lf 8855419042361449857082) (lf 17114325179) (lf 17114325179)) (node (lf 778333) (lf 8781596017478249103382) (lf 778333) (lf 778333)) (lf 3522841))) (node (node (node (lf 110512261177481) (lf 3424597) (lf 110512261177481) (lf 110512261177481)) (node (lf 130304007577765) (lf 9371864809538799108124) (lf 130304007577765) (lf 130304007577765)) (node (lf 15906611405) (lf 1157509776159227918) (lf 15906611405) (lf 15906611405)) (node (lf 16175194287) (lf 137455329034356) (lf 16175194287) (lf 16175194287))) (node (node (lf 927837190414786698) (lf 3473791) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 12416622771) (lf 9372026940224896368670) (lf 12416622771) (lf 12416622771)) (node (lf 16443449557) (lf 17248993398) (lf 16443449557) (lf 16443449557)) (lf 1153058410315055288)) (node (node (lf 119307280507017) (lf 7379409277394614468624) (lf 119307280507017) (lf 119307280507017)) (node (lf 11585104751533025091610) (lf 7822320302841473335342) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 16846151899) (lf 97865930522636) (lf 16846151899) (lf 16846151899)) (lf 2105585)) (node (node (lf 8191210140627843104910) (lf 9298059816646293913624) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 96718788214909369626001440) (lf 8855401035659521736776) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1777873) (lf 129752707727386) (lf 1777873) (lf 1777873)) (lf 3260709))) (node (node (node (lf 1269899) (lf 3195235) (lf 1269899) (lf 1269899)) (node (lf 11142328850567662002190) (lf 6862945487022662680606) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 13893165199) (lf 1157540563022135318) (lf 13893165199) (lf 13893165199)) (lf 1153054011731607728)) (node (node (lf 97316511015049) (lf 783713199668355102) (lf 97316511015049) (lf 97316511015049)) (node (lf 34638307680295) (lf 8043618178033072422952) (lf 34638307680295) (lf 34638307680295)) (node (lf 135804653068499) (lf 1126030759531855982) (lf 135804653068499) (lf 135804653068499)) (lf 139654890217658)) (node (node (lf 10404369013426501148682) (lf 7822320286348798918672) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 4094124061) (lf 9372080992216517935150) (lf 4094124061) (lf 4094124061)) (node (lf 6241755165) (lf 90169483231246) (lf 6241755165) (lf 6241755165)) (lf 3514795)) (node (node (lf 1315075283132653602) (lf 6862900449926877265948) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 9445588753034933305504) (lf 9150548944137946316878) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 8121098281) (lf 115459727441956) (lf 8121098281) (lf 8121098281)) (lf 3440943))) (node (node (node (lf 95118293049483) (lf 3457393) (lf 95118293049483) (lf 95118293049483)) (node (lf 7583703085) (lf 8043591150937750011934) (lf 7583703085) (lf 7583703085)) (node (lf 14027448521) (lf 11141390374) (lf 14027448521) (lf 14027448521)) (lf 136355885252788)) (node (node (lf 14295670941) (lf 1116991671687872547) (lf 14295670941) (lf 14295670941)) (node (lf 105015642742935) (lf 7896161319033439420456) (lf 105015642742935) (lf 105015642742935)) (node (lf 8120901719) (lf 6567779555349635563528) (lf 8120901719) (lf 8120901719)) (lf 139105067180221)) (node (node (lf 1286173) (lf 9297861658262689251352) (lf 1286173) (lf 1286173)) (node (lf 16980091053) (lf 9150548930943806783542) (lf 16980091053) (lf 16980091053)) (node (lf 6376054863) (lf 7305649325995941199894) (lf 6376054863) (lf 6376054863)) (lf 3408145)) (node (node (lf 100617059377319) (lf 9297915703657241051164) (lf 100617059377319) (lf 100617059377319)) (node (lf 14430101703) (lf 9372026973210245202010) (lf 14430101703) (lf 14430101703)) (node (lf 68727060930637) (lf 129753513033766) (lf 68727060930637) (lf 68727060930637)) (lf 3350935)))) (node (node (node (node (lf 40133852274697) (lf 3457357) (lf 40133852274697) (lf 40133852274697)) (node (lf 6789194545579406164104) (lf 8855274910680699322396) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 14631420108) (lf 1125988426656464904) (lf 14631420108) (lf 14631420108)) (node (lf 62129856929839) (lf 130855977467986) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 43433863536651) (lf 3244411) (lf 43433863536651) (lf 43433863536651)) (node (lf 102816619602099) (lf 8855337962174994251806) (lf 102816619602099) (lf 102816619602099)) (node (lf 14631485651) (lf 15838576673) (lf 14631485651) (lf 14631485651)) (lf 1144050661371592886)) (node (node (lf 118209782210711) (lf 7600743184681767469072) (lf 118209782210711) (lf 118209782210711)) (node (lf 12416639129) (lf 9372026947921477763116) (lf 12416639129) (lf 12416639129)) (node (lf 67626341195803) (lf 6051171644292049518604) (lf 67626341195803) (lf 67626341195803)) (lf 9445881521099734106334)) (node (node (lf 86441664369572614550798350) (lf 9371729699350954491928) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 12819226783) (lf 9150666026733141884986) (lf 12819226783) (lf 12819226783)) (node (lf 761937) (lf 9224470997635414523926) (lf 761937) (lf 761937)) (lf 3293467))) (node (node (node (lf 900812294115631236) (lf 3539287) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 846773498580074636) (lf 8855392004271011168284) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1695823) (lf 10805690382) (lf 1695823) (lf 1695823)) (node (lf 17114718415) (lf 9076689894855773044786) (lf 17114718415) (lf 17114718415))) (node (node (lf 9346855575561) (lf 711647908310794256) (lf 9346855575561) (lf 9346855575561)) (node (lf 134702859460787) (lf 8043564134837543878696) (lf 134702859460787) (lf 134702859460787)) (node (lf 65426781003847) (lf 1157554858552557618) (lf 65426781003847) (lf 65426781003847)) (lf 69827377979451)) (node (node (lf 1269787) (lf 7379454313390888255504) (lf 1269787) (lf 1269787)) (node (lf 105015911276699) (lf 7896134300734210031662) (lf 105015911276699) (lf 105015911276699)) (node (lf 14698569883) (lf 130851279847436) (lf 14698569883) (lf 14698569883)) (lf 3219847)) (node (node (lf 270365) (lf 7896161310237346398232) (lf 270365) (lf 270365)) (node (lf 1564833) (lf 9150566955237920948296) (lf 1564833) (lf 1564833)) (node (lf 1712289) (lf 137449289236506) (lf 1712289) (lf 1712289)) (lf 3211559))) (node (node (node (lf 42332338626571) (lf 3342691) (lf 42332338626571) (lf 42332338626571)) (node (lf 131403384938639) (lf 9150341752166807830558) (lf 131403384938639) (lf 131403384938639)) (node (lf 122609439662223) (lf 1125988427595989014) (lf 122609439662223) (lf 122609439662223)) (lf 68727597867061)) (node (node (lf 7674566190327676371080) (lf 1080950779503992862) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 65424633159703) (lf 7600959370658021179432) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804116164759) (lf 5534662808028219293704) (lf 135804116164759) (lf 135804116164759)) (lf 2072701)) (node (node (lf 102814874558603) (lf 9371864802941729341456) (lf 102814874558603) (lf 102814874558603)) (node (lf 8389107765) (lf 9372026952319524274228) (lf 8389107765) (lf 8389107765)) (node (lf 16980353243) (lf 9076545759876487626766) (lf 16980353243) (lf 16980353243)) (lf 3211529)) (node (node (lf 99517145063557) (lf 7895918118056491204636) (lf 99517145063557) (lf 99517145063557)) (node (lf 21743894600) (lf 9372026966613175435342) (lf 21743894600) (lf 21743894600)) (node (lf 197920146980904) (lf 135250937036836) (lf 197920146980904) (lf 197920146980904)) (lf 3227955))) (node (node (node (lf 112710479126669) (lf 3178869) (lf 112710479126669) (lf 112710479126669)) (node (lf 11879702701) (lf 8043600158137004769310) (lf 11879702701) (lf 11879702701)) (node (lf 16174948557) (lf 1157533967026012198) (lf 16174948557) (lf 16174948557)) (lf 69827109511255)) (node (node (lf 116560313417880) (lf 1144014369366392867) (lf 116560313417880) (lf 116560313417880)) (node (lf 9076653869361651925158) (lf 9298122875837170237480) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 5973286937) (lf 91268592222216) (lf 5973286937) (lf 5973286937)) (lf 9445872513899808129212)) (node (node (lf 10478164998020239958028) (lf 6641539518842936737816) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 4228341807) (lf 9372062982216054931510) (lf 4228341807) (lf 4228341807)) (node (lf 6375989279) (lf 97866601611286) (lf 6375989279) (lf 6375989279)) (lf 3522833)) (node (node (lf 100067236446375) (lf 9297933718055750565916) (lf 100067236446375) (lf 100067236446375)) (node (lf 598087) (lf 9372081032898448162936) (lf 598087) (lf 598087)) (node (lf 13429788193594314408012) (lf 137450094542886) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3473729))))) (node (node (node (node (node (lf 17314365450) (lf 3195205) (lf 17314365450) (lf 17314365450)) (node (lf 3825541159) (lf 6862999529118679597084) (lf 3825541159) (lf 3825541159)) (node (lf 119310502125705) (lf 725162012505718792) (lf 119310502125705) (lf 119310502125705)) (node (lf 139104396091565) (lf 130853829984306) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 7527046280383705464964) (lf 3277175) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11879686289) (lf 7822257243650597011486) (lf 11879686289) (lf 11879686289)) (node (lf 1728595) (lf 11945787425) (lf 1728595) (lf 1728595)) (lf 1684412239320891446)) (node (node (lf 47830836387863) (lf 1080977167783411747) (lf 47830836387863) (lf 47830836387863)) (node (lf 1515577) (lf 9372026945722454507560) (lf 1515577) (lf 1515577)) (node (lf 14564384921) (lf 129751499767816) (lf 14564384921) (lf 14564384921)) (lf 69826975227999)) (node (node (lf 14832345229) (lf 7822131139562495524888) (lf 14832345229) (lf 14832345229)) (node (lf 8523341879) (lf 9150485882748046737466) (lf 8523341879) (lf 8523341879)) (node (lf 14967070879) (lf 134150485868566) (lf 14967070879) (lf 14967070879)) (lf 3293463))) (node (node (node (lf 1188989886728896521) (lf 3162451) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 828759099802157192) (lf 7600959364060951412764) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 1679437) (lf 1157509776025010188) (lf 1679437) (lf 1679437)) (node (lf 69826438094895) (lf 134156257230956) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 9961593105864873607183) (lf 3441021) (lf 9961593105864873607183) (lf 9961593105864873607183)) (node (lf 1482805) (lf 8043735266125826129950) (lf 1482805) (lf 1482805)) (node (lf 7852466261) (lf 15972966510) (lf 7852466261) (lf 7852466261)) (lf 113643749955258445950812216)) (node (node (lf 117659959279767) (lf 6198808649475800924176) (lf 117659959279767) (lf 117659959279767)) (node (lf 12416524441) (lf 7600896323561772761134) (lf 12416524441) (lf 12416524441)) (node (lf 14832853203) (lf 7305586270103599759372) (lf 14832853203) (lf 14832853203)) (lf 1056895)) (node (node (lf 122606218076303) (lf 9297978751853001097240) (lf 122606218076303) (lf 122606218076303)) (node (lf 516145) (lf 9371864833728054919240) (lf 516145) (lf 516145)) (node (lf 1827025) (lf 91269800181786) (lf 1827025) (lf 1827025)) (lf 3490077))) (node (node (node (lf 1812045835) (lf 3408225) (lf 1812045835) (lf 1812045835)) (node (lf 8707709976289488437388) (lf 9150566931048665137180) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 100949364644900102929432590) (lf 1107974028549603342) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7584211053) (lf 9224471013028577312818) (lf 7584211053) (lf 7584211053))) (node (node (lf 44531361882121) (lf 1080943082922598416) (lf 44531361882121) (lf 44531361882121)) (node (lf 134702591025317) (lf 6863008542915004121128) (lf 134702591025317) (lf 134702591025317)) (node (lf 103367511432038939215052822) (lf 1157555960211685458) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 67627146502203)) (node (node (lf 32437673615371) (lf 9371720687753653223440) (lf 32437673615371) (lf 32437673615371)) (node (lf 1126004373065261234) (lf 8855401021365870575662) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 6241869901) (lf 82472901722126) (lf 6241869901) (lf 6241869901)) (lf 3293443)) (node (node (lf 1319065) (lf 9298239960631389061144) (lf 1319065) (lf 1319065)) (node (lf 2105533) (lf 9372081006510169096264) (lf 2105533) (lf 2105533)) (node (lf 1958087) (lf 6567788577942053109796) (lf 1958087) (lf 1958087)) (lf 3375401))) (node (node (node (lf 42334217707533) (lf 3178861) (lf 42334217707533) (lf 42334217707533)) (node (lf 8781505959783715618958) (lf 9371720695450234617886) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 5436465169) (lf 1157555956453589018) (lf 5436465169) (lf 5436465169)) (lf 1675407238955171892)) (node (node (lf 12147990681) (lf 1116985074618007587) (lf 12147990681) (lf 12147990681)) (node (lf 101717107859607) (lf 9298059825442386935848) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076798002144061571222) (lf 82472499068936) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 114852675792889672658419772)) (node (node (lf 120409073901723) (lf 5829873772398985314328) (lf 120409073901723) (lf 120409073901723)) (node (lf 12685107373) (lf 7896107283534492270646) (lf 12685107373) (lf 12685107373)) (node (lf 16980353229) (lf 129751902421006) (lf 16980353229) (lf 16980353229)) (lf 3178765)) (node (node (lf 98967322140804) (lf 9371657643955939688476) (lf 98967322140804) (lf 98967322140804)) (node (lf 1468220762757857351) (lf 9298239993616737894484) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 8255299691) (lf 9076689887159191650340) (lf 8255299691) (lf 8255299691)) (lf 3424565)))) (node (node (node (node (lf 1122437) (lf 3162439) (lf 1122437) (lf 1122437)) (node (lf 97318121824421) (lf 8043600157037493141532) (lf 97318121824421) (lf 97318121824421)) (node (lf 118760746303624) (lf 10805641224) (lf 118760746303624) (lf 118760746303624)) (node (lf 138554573168812) (lf 115462009143366) (lf 138554573168812) (lf 138554573168812))) (node (node (lf 1171471) (lf 3408249) (lf 1171471) (lf 1171471)) (node (lf 16174686353) (lf 9150422816960100646942) (lf 16174686353) (lf 16174686353)) (node (lf 185823505580115) (lf 13288128545) (lf 185823505580115) (lf 185823505580115)) (lf 140204444672183)) (node (node (lf 1252047977422454807) (lf 1117024657037197347) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 3825639449) (lf 9371729710346070769708) (lf 3825639449) (lf 3825639449)) (node (lf 16711885001) (lf 137448081276936) (lf 16711885001) (lf 16711885001)) (lf 115457138711704186097745982)) (node (node (lf 34636696870935) (lf 9371657641756916432920) (lf 34636696870935) (lf 34636696870935)) (node (lf 12819325111) (lf 9371873833230728282170) (lf 12819325111) (lf 12819325111)) (node (lf 17114587343) (lf 7748434234160559046678) (lf 17114587343) (lf 17114587343)) (lf 3424537))) (node (node (node (lf 92919001325701) (lf 3293523) (lf 92919001325701) (lf 92919001325701)) (node (lf 11068532865974057410572) (lf 8855337961075482624028) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 12249124504285802504204) (lf 1157554856002420748) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 13503584176538449985582) (lf 135255903092846) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 113811198828687) (lf 3359103) (lf 113811198828687) (lf 113811198828687)) (node (lf 11363716797751741530148) (lf 9150566932148176764958) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 134705007206611) (lf 16509747233) (lf 134705007206611) (lf 134705007206611)) (lf 1153058410315284696)) (node (node (lf 10330573028833030774792) (lf 9371648630159615164432) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 67624059232283) (lf 9297996778346138517550) (lf 67624059232283) (lf 67624059232283)) (node (lf 14832853147) (lf 90169349013516) (lf 14832853147) (lf 14832853147)) (lf 2105599)) (node (node (lf 7010483411371519295630) (lf 7822320290746845429784) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 466993) (lf 7896161336625625464904) (lf 466993) (lf 466993)) (node (lf 1810641) (lf 97866870046746) (lf 1810641) (lf 1810641)) (lf 3178789))) (node (node (node (lf 1155211) (lf 3514795) (lf 1155211) (lf 1155211)) (node (lf 61026049777679) (lf 9372026939125384740892) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912858267791) (lf 10067386390) (lf 114912858267791) (lf 114912858267791)) (node (lf 1153054011731837136) (lf 9076897093423981297774) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 82209907429036952849055752) (lf 1143997876691820568) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 16443154597) (lf 9150404808059149271080) (lf 16443154597) (lf 16443154597)) (node (lf 119311441649815) (lf 1126029660020228204) (lf 119311441649815) (lf 119311441649815)) (lf 139105067032763)) (node (node (lf 10404224882845128286218) (lf 8043618164838932889616) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 1126004372998078618) (lf 9150666020136072118318) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 8389369941) (lf 6125012664882062114830) (lf 8389369941) (lf 8389369941)) (lf 3416479)) (node (node (lf 417827) (lf 6420178592157042720796) (lf 417827) (lf 417827)) (node (lf 1450145) (lf 9372081008709192351820) (lf 1450145) (lf 1450145)) (node (lf 1630375) (lf 9224119724561060380708) (lf 1630375) (lf 1630375)) (lf 3506477))) (node (node (node (lf 9887797121270329483274) (lf 3285391) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 3288719401) (lf 8043564129339985739806) (lf 3288719401) (lf 3288719401)) (node (lf 5436416017) (lf 11006910500) (lf 5436416017) (lf 5436416017)) (lf 139104664330421)) (node (node (lf 14295670937) (lf 1116988373152940067) (lf 14295670937) (lf 14295670937)) (node (lf 100617327796375) (lf 8855364989270316662824) (lf 100617327796375) (lf 100617327796375)) (node (lf 1777753) (lf 8781343808202534502408) (lf 1777753) (lf 1777753)) (lf 139105067245805)) (node (node (lf 981886983952629915) (lf 7895909108658213191704) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12685058205) (lf 9371864823832450269238) (lf 12685058205) (lf 12685058205)) (node (lf 6376087631) (lf 137448483930126) (lf 6376087631) (lf 6376087631)) (lf 3211535)) (node (node (lf 1324083581899038754) (lf 7822176177757792567324) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 118211393167559) (lf 9372026971011221946454) (lf 118211393167559) (lf 118211393167559)) (node (lf 68726792478797) (lf 97867675353126) (lf 68726792478797) (lf 68726792478797)) (lf 3440955)))) (node (node (node (node (lf 1351813) (lf 3293511) (lf 1351813) (lf 1351813)) (node (lf 101716168335497) (lf 7822257242551085383708) (lf 101716168335497) (lf 101716168335497)) (node (lf 13893214347) (lf 1098966828892192776) (lf 13893214347) (lf 13893214347)) (node (lf 1957999) (lf 135253218738246) (lf 1957999) (lf 1957999))) (node (node (lf 43433863553039) (lf 3539321) (lf 43433863553039) (lf 43433863553039)) (node (lf 1378131176279400482) (lf 7822320294045380313118) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 119861130461395) (lf 14093533217) (lf 119861130461395) (lf 119861130461395)) (lf 17114783927)) (node (node (lf 100615985504407) (lf 5829855753602429288464) (lf 100615985504407) (lf 100615985504407)) (node (lf 8120639513) (lf 9371873825534146887724) (lf 8120639513) (lf 8120639513)) (node (lf 1794139) (lf 9002956938666584981512) (lf 1794139) (lf 1794139)) (lf 140204578889919)) (node (node (lf 52231030431771) (lf 7895963151853741735960) (lf 52231030431771) (lf 52231030431771)) (node (lf 12819292335) (lf 9150566947541339553850) (lf 12819292335) (lf 12819292335)) (node (lf 778329) (lf 9076743922658138800150) (lf 778329) (lf 778329)) (lf 3195163))) (node (node (node (lf 110512261243017) (lf 3490133) (lf 110512261243017) (lf 110512261243017)) (node (lf 103915460010125) (lf 8043708243428550230044) (lf 103915460010125) (lf 103915460010125)) (node (lf 14832738445) (lf 738678859104550926) (lf 14832738445) (lf 14832738445)) (node (lf 140203907735759) (lf 137455463252086) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 927837191354318991) (lf 3506559) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 134702591025331) (lf 7379481348182792060968) (lf 134702591025331) (lf 134702591025331)) (node (lf 16443482325) (lf 16778215457) (lf 16443482325) (lf 16443482325)) (lf 1153058410180837560)) (node (node (lf 12416393353) (lf 7526983229984559317008) (lf 12416393353) (lf 12416393353)) (node (lf 103916399648923) (lf 8855337970971087274030) (lf 103916399648923) (lf 103916399648923)) (node (lf 14967070875) (lf 108861046964236) (lf 14967070875) (lf 14967070875)) (lf 3162371)) (node (node (lf 8191210140627843072142) (lf 9371864807339775852568) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1564861) (lf 9150548940839411433544) (lf 1564861) (lf 1564861)) (node (lf 2105561) (lf 130852219371546) (lf 2105561) (lf 2105561)) (lf 3309861))) (node (node (node (lf 1155085) (lf 3228003) (lf 1155085) (lf 1155085)) (node (lf 97318524477583) (lf 7379454321087469649950) (lf 97318524477583) (lf 97318524477583)) (node (lf 16040845519) (lf 1062938032812687382) (lf 16040845519) (lf 16040845519)) (lf 1153054011597390000)) (node (node (lf 97316510998665) (lf 819741997224189982) (lf 97316510998665) (lf 97316510998665)) (node (lf 30239992635415) (lf 8855274917277769089064) (lf 30239992635415) (lf 30239992635415)) (node (lf 122609976631447) (lf 1157562559563251828) (lf 122609976631447) (lf 122609976631447)) (lf 1144052860663316666)) (node (node (lf 87421711769739) (lf 7896107262643771342864) (lf 87421711769739) (lf 87421711769739)) (node (lf 8389107771) (lf 9371765743541136310324) (lf 8389107771) (lf 8389107771)) (node (lf 8389369885) (lf 8707601871202370748430) (lf 8389369885) (lf 8389369885)) (lf 3547567)) (node (node (lf 1315079681179164706) (lf 7379409283991684235292) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 5704884297) (lf 9371909873022863589454) (lf 5704884297) (lf 5704884297)) (node (lf 7583899689) (lf 129753378816036) (lf 7583899689) (lf 7583899689)) (lf 3506479))) (node (node (node (lf 112711552835723) (lf 3482023) (lf 112711552835723) (lf 112711552835723)) (node (lf 3288670225) (lf 6863008537417445982238) (lf 3288670225) (lf 3288670225)) (node (lf 16174948559) (lf 11141128230) (lf 16174948559) (lf 16174948559)) (lf 138554908508340)) (node (node (lf 14295670917) (lf 900819985864507427) (lf 14295670917) (lf 14295670917)) (node (lf 135802505322647) (lf 9298113868637915480104) (lf 135802505322647) (lf 135802505322647)) (node (lf 5973401625) (lf 7748371176069194350600) (lf 5973401625) (lf 5973401625)) (lf 139104664527037)) (node (node (lf 33537051025421) (lf 6198817661073102192664) (lf 33537051025421) (lf 33537051025421)) (node (lf 16980091037) (lf 9298122883533751631926) (lf 16980091037) (lf 16980091037)) (node (lf 8523604055) (lf 7748371183765775745046) (lf 8523604055) (lf 8523604055)) (lf 3440913)) (node (node (lf 11745435815) (lf 6420241642551826022428) (lf 11745435815) (lf 11745435815)) (node (lf 117661570236615) (lf 9298276037806919712880) (lf 117661570236615) (lf 117661570236615)) (node (lf 68727060930605) (lf 130853024677926) (lf 68727060930605) (lf 68727060930605)) (lf 3375425)))) (node (node (node (node (lf 40134926016521) (lf 3490125) (lf 40134926016521) (lf 40134926016521)) (node (lf 828759099802173604) (lf 9150422815860589019164) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 119860593524874) (lf 725157614727577612) (lf 119860593524874) (lf 119860593524874)) (node (lf 69826572574799) (lf 134154512400466) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 43433863667727) (lf 3277179) (lf 43433863667727) (lf 43433863667727)) (node (lf 102266796671155) (lf 9150485867354883948574) (lf 102266796671155) (lf 102266796671155)) (node (lf 1744981) (lf 15839010924) (lf 1744981) (lf 1744981)) (lf 2039929)) (node (node (lf 100066162573463) (lf 7822104113566684741648) (lf 100066162573463) (lf 100066162573463)) (node (lf 16711622839) (lf 9372080991117006307372) (lf 16711622839) (lf 16711622839)) (node (lf 67626072694811) (lf 6124958620587021942796) (lf 67626072694811) (lf 67626072694811)) (lf 9445881521099733975230)) (node (node (lf 86441664369572614550765582) (lf 7379517368183718068248) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 17114325167) (lf 9372026955618059157562) (lf 17114325167) (lf 17114325167)) (node (lf 1056857) (lf 6125057707475405668378) (lf 1056857) (lf 1056857)) (lf 3375389))) (node (node (node (lf 900812294652502148) (lf 3359067) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 1062952877965025444) (lf 8043744272225569259548) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 52232104501263) (lf 17248141326) (lf 52232104501263) (lf 52232104501263)) (node (lf 17114718383) (lf 8781596032871411892274) (lf 17114718383) (lf 17114718383))) (node (node (lf 44531361898509) (lf 756683904920084496) (lf 44531361898509) (lf 44531361898509)) (node (lf 12148170917) (lf 8855220874082240544808) (lf 12148170917) (lf 12148170917)) (node (lf 47834326425623) (lf 1157562555134066738) (lf 47834326425623) (lf 47834326425623)) (lf 68727731871803)) (node (node (lf 32437673631771) (lf 7600815242275805528080) (lf 32437673631771) (lf 32437673631771)) (node (lf 138001528610995) (lf 8855364992568851546158) (lf 138001528610995) (lf 138001528610995)) (node (lf 138003407855771) (lf 134149814779916) (lf 138003407855771) (lf 138003407855771)) (lf 3227907)) (node (node (lf 270361) (lf 8855392002071987912728) (lf 270361) (lf 270361)) (node (lf 2105535) (lf 9298239987019668127816) (lf 2105535) (lf 2105535)) (node (lf 9445732885817342951584) (lf 8781541976481743814682) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3227943))) (node (node (node (lf 42333143932939) (lf 3178857) (lf 42333143932939) (lf 42333143932939)) (node (lf 855780697969049742) (lf 6420241643651337650206) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 8781650092566125265038) (lf 10335035418) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 66528305913909)) (node (node (lf 7674638256168252850316) (lf 1116979577059827742) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 93694038668630720082395158) (lf 7896107275837910876200) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 122609976533143) (lf 5682236760618164142088) (lf 122609976533143) (lf 122609976533143)) (lf 68727732084845)) (node (node (lf 120407060603019) (lf 8855391997673941401616) (lf 120407060603019) (lf 120407060603019)) (node (lf 4094009373) (lf 7896044233139708969014) (lf 4094009373) (lf 4094009373)) (node (lf 14832853149) (lf 9224119712466432475150) (lf 14832853149) (lf 14832853149)) (lf 3227913)) (node (node (lf 99517413499013) (lf 8043492070646436053020) (lf 99517413499013) (lf 99517413499013)) (node (lf 21743960136) (lf 9372081009808703979598) (lf 21743960136) (lf 21743960136)) (node (lf 197919609782312) (lf 137449960325156) (lf 197919609782312) (lf 197919609782312)) (lf 3277107))) (node (node (node (lf 112711552868493) (lf 3277173) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879702697) (lf 9297978755151535980574) (lf 11879702697) (lf 11879702697)) (node (lf 14027432081) (lf 1157540564095877158) (lf 14027432081) (lf 14027432081)) (lf 69827109511223)) (node (node (lf 116560313385092) (lf 927851479636181027) (lf 116560313385092) (lf 116560313385092)) (node (lf 9076653869361651925142) (lf 8855419032465845207080) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8120901657) (lf 7748380183268449107976) (lf 8120901657) (lf 8120901657)) (lf 9445872510601273245884)) (node (node (lf 10537361549) (lf 6715326495137909162008) (lf 10537361549) (lf 10537361549)) (node (lf 4228341791) (lf 9372080996614564446262) (lf 4228341791) (lf 4228341791)) (node (lf 8523603999) (lf 108861718052886) (lf 8523603999) (lf 8523603999)) (lf 3162391)) (node (node (lf 1384489) (lf 9371720694350722990108) (lf 1384489) (lf 1384489)) (node (lf 4899528713) (lf 88520082333708) (lf 4899528713) (lf 4899528713)) (node (lf 13429788193594314407980) (lf 9076870032243798425638) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3506497))))) (node (node (node (node (node (lf 1138821) (lf 3260741) (lf 1138821) (lf 1138821)) (node (lf 2751782921) (lf 8043591149838238384156) (lf 2751782921) (lf 2751782921)) (node (lf 118761216090310) (lf 747686057956655112) (lf 118761216090310) (lf 118761216090310)) (node (lf 132507057627309) (lf 134152364916786) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 7527046286980976582794) (lf 3309943) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 16174686381) (lf 7896044219945569435678) (lf 16174686381) (lf 16174686381)) (node (lf 50033618231379) (lf 11946696754) (lf 50033618231379) (lf 50033618231379)) (lf 1684415537855774774)) (node (node (lf 47832447000599) (lf 1144027563506122787) (lf 47832447000599) (lf 47832447000599)) (node (lf 3825655861) (lf 9298275998224501112872) (lf 3825655861) (lf 3825655861)) (node (lf 14564368585) (lf 130851011411976) (lf 14564368585) (lf 14564368585)) (lf 115457138711704186634747998)) (node (node (lf 8117414157133615939724) (lf 8043492068447412797464) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 4228243487) (lf 8043699252721969889338) (lf 4228243487) (lf 4228243487)) (node (lf 14967038159) (lf 135249997512726) (lf 14967038159) (lf 14967038159)) (lf 3326231))) (node (node (node (lf 1188989886728962057) (lf 3195219) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 1417261) (lf 7822320292945868685340) (lf 1417261) (lf 1417261)) (node (lf 5436448781) (lf 9395511308) (lf 5436448781) (lf 5436448781)) (node (lf 13503584177088541573198) (lf 135255768875116) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 9961593105864873598986) (lf 3473789) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 31339638579237) (lf 8043744273325080887326) (lf 31339638579237) (lf 31339638579237)) (node (lf 12544308438262711230546) (lf 17248927854) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 136905775554777)) (node (node (lf 1253401) (lf 6862891436130552741904) (lf 1253401) (lf 1253401)) (node (lf 16711622825) (lf 8043618181331607306286) (lf 16711622825) (lf 16711622825)) (node (lf 138003542139091) (lf 6125012663782550487052) (lf 138003542139091) (lf 138003542139091)) (lf 1056893)) (node (node (lf 122608365592731) (lf 9371765728147973521432) (lf 122608365592731) (lf 122608365592731)) (node (lf 1056831) (lf 7822347338732888768584) (lf 1056831) (lf 1056831)) (node (lf 2105567) (lf 6567788572444494970906) (lf 2105567) (lf 2105567)) (lf 3359007))) (node (node (node (lf 1812062219) (lf 3440993) (lf 1812062219) (lf 1812062219)) (node (lf 1433647) (lf 9298140883638609985564) (lf 1433647) (lf 1433647)) (node (lf 14027448519) (lf 1157516373765963798) (lf 14027448519) (lf 14027448519)) (node (lf 7584210993) (lf 9002956972751445442630) (lf 7584210993) (lf 7584210993))) (node (node (lf 44533509398537) (lf 1116971880478433296) (lf 44533509398537) (lf 44533509398537)) (node (lf 16443187381) (lf 7379517376979811090472) (lf 16443187381) (lf 16443187381)) (node (lf 119311441748167) (lf 1126015366369067090) (lf 119311441748167) (lf 119311441748167)) (lf 13946306041455445885018)) (node (node (lf 50029859659787) (lf 7379481334988652527632) (lf 50029859659787) (lf 50029859659787)) (node (lf 9224227824150620029082) (lf 9150548926545760272430) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8389369947) (lf 7305586271203111387150) (lf 8389369947) (lf 8389369947)) (lf 3318163)) (node (node (lf 1319057) (lf 9372026936926361485336) (lf 1319057) (lf 1319057)) (node (lf 1515697) (lf 9371900864724097204300) (lf 1515697) (lf 1515697)) (node (lf 1958055) (lf 7305658340891777351716) (lf 1958055) (lf 1958055)) (lf 3424553))) (node (node (node (lf 42334217805837) (lf 3244397) (lf 42334217805837) (lf 42334217805837)) (node (lf 1071961176664227982) (lf 6862972508620426952734) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 5436448841) (lf 1157559254988521498) (lf 5436448841) (lf 5436448841)) (lf 139104933028053)) (node (node (lf 14295474329) (lf 900815587817930787) (lf 14295474329) (lf 14295474329)) (node (lf 135802102669463) (lf 9371846801737359360040) (lf 135802102669463) (lf 135802102669463)) (node (lf 9076770979996205891734) (lf 84671522357256) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 114852675792889672658288700)) (node (node (lf 120409073868939) (lf 6715317487938654404632) (lf 120409073868939) (lf 120409073868939)) (node (lf 12685107357) (lf 8855337975369133785142) (lf 12685107357) (lf 12685107357)) (node (lf 14832738461) (lf 130851414065166) (lf 14832738461) (lf 14832738461)) (lf 3244301)) (node (node (lf 98967590576260) (lf 6862945485923151052828) (lf 98967590576260) (lf 98967590576260)) (node (lf 179225630408775) (lf 9372026969911710318676) (lf 179225630408775) (lf 179225630408775)) (node (lf 1941613) (lf 9224263839749136498724) (lf 1941613) (lf 1941613)) (lf 3506485)))) (node (node (node (node (lf 11074084997) (lf 3211591) (lf 11074084997) (lf 11074084997)) (node (lf 101716168335525) (lf 7379535384781250838556) (lf 101716168335525) (lf 101716168335525)) (node (lf 972891882211819656) (lf 891801246032773128) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 131957301805228) (lf 129755660517446) (lf 131957301805228) (lf 131957301805228))) (node (node (lf 43431850270731) (lf 3424633) (lf 43431850270731) (lf 43431850270731)) (node (lf 1466419) (lf 9297996769550045495326) (lf 1466419) (lf 1466419)) (node (lf 185823505596499) (lf 13288874054) (lf 185823505596499) (lf 185823505596499)) (lf 16712130743)) (node (node (lf 10256777044239291973655) (lf 1144046255204073507) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 8120639541) (lf 9371765739143089799212) (lf 8120639541) (lf 8120639541)) (node (lf 14564270233) (lf 7748524298456525225992) (lf 14564270233) (lf 14564270233)) (lf 115457138711701987074490430)) (node (node (lf 52228882915351) (lf 6420223625954293252120) (lf 52228882915351) (lf 52228882915351)) (node (lf 12819325103) (lf 8043735281518988918842) (lf 12819325103) (lf 12819325103)) (node (lf 14966972575) (lf 7748524306153106620438) (lf 14966972575) (lf 14966972575)) (lf 3473689))) (node (node (node (lf 110512261111941) (lf 3342675) (lf 110512261111941) (lf 110512261111941)) (node (lf 90673421238059478307602444) (lf 9298059818845317169180) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 15906513101) (lf 1098966829160628236) (lf 15906513101) (lf 15906513101)) (node (lf 17114734831) (lf 137454926381166) (lf 17114734831) (lf 17114734831))) (node (node (lf 783713206245908618) (lf 3383707) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 11363716799950966136868) (lf 9298140884738121613342) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 14832804051) (lf 16510099574) (lf 14832804051) (lf 14832804051)) (lf 1153058410315284664)) (node (node (lf 10268893321) (lf 6346391609265000529936) (lf 10268893321) (lf 10268893321)) (node (lf 67624193450011) (lf 9371783754641110941742) (lf 67624193450011) (lf 67624193450011)) (node (lf 14967070931) (lf 6567779557548658819084) (lf 14967070931) (lf 14967070931)) (lf 2105597)) (node (node (lf 8191075032088930599054) (lf 7896107267041817853976) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1056825) (lf 8855392028460266979400) (lf 1056825) (lf 1056825)) (node (lf 2105565) (lf 108861986488346) (lf 2105565) (lf 2105565)) (lf 3195173))) (node (node (node (lf 10403045515) (lf 3539297) (lf 10403045515) (lf 10403045515)) (node (lf 61027123585039) (lf 9372080982320913285148) (lf 61027123585039) (lf 61027123585039)) (node (lf 14966972615) (lf 17248206870) (lf 14966972615) (lf 14966972615)) (node (lf 1153054011731837104) (lf 9224480053213180903534) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 79724190736521) (lf 711654505380560924) (lf 79724190736521) (lf 79724190736521)) (node (lf 9002857885867424759972) (lf 9371765736944066543656) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804250415255) (lf 1157559260625666158) (lf 135804250415255) (lf 135804250415255)) (lf 140204578660539)) (node (node (lf 10404368998033204142090) (lf 7527172381168909221904) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 4094124085) (lf 9298239972726016966702) (lf 4094124085) (lf 4094124085)) (node (lf 6241820701) (lf 84671925010446) (lf 6241820701) (lf 6241820701)) (lf 3449251)) (node (node (lf 1351717) (lf 6641539521041959993372) (lf 1351717) (lf 1351717)) (node (lf 2105521) (lf 8855392031758801862734) (lf 2105521) (lf 2105521)) (node (lf 135255903748262) (lf 97867541135396) (lf 135255903748262) (lf 135255903748262)) (lf 3522861))) (node (node (node (lf 86321394720907) (lf 3342703) (lf 86321394720907) (lf 86321394720907)) (node (lf 3288719377) (lf 9371729702649489375262) (lf 3288719377) (lf 3288719377)) (node (lf 7583965201) (lf 1157554857613033508) (lf 7583965201) (lf 7583965201)) (lf 138555110105300)) (node (node (lf 12147990661) (lf 1144009971319816227) (lf 12147990661) (lf 12147990661)) (node (lf 135801968418983) (lf 9150512894450206359592) (lf 135801968418983) (lf 135801968418983)) (node (lf 5973401685) (lf 9002704737087451774984) (lf 5973401685) (lf 5973401685)) (lf 139105067245757)) (node (node (lf 981886983818403978) (lf 8043483061248158040088) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 16980091061) (lf 7896134305132256542774) (lf 16980091061) (lf 16980091061)) (node (lf 8523604059) (lf 84672461881366) (lf 8523604059) (lf 8523604059)) (lf 3244303)) (node (node (lf 1324087979945549858) (lf 7895963154052764991516) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 13893181639) (lf 9372062999808240975958) (lf 13893181639) (lf 13893181639)) (node (lf 68726792478765) (lf 108862791794726) (lf 68726792478765) (lf 68726792478765)) (lf 3473723)))) (node (node (node (node (lf 1122313) (lf 3342663) (lf 1122313) (lf 1122313)) (node (lf 97318121808009) (lf 7896044218846057807900) (lf 97318121808009) (lf 97318121808009)) (node (lf 14698520715) (lf 1157559253780561928) (lf 14698520715) (lf 14698520715)) (node (lf 69826572574827) (lf 137452242026566) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 25840603750411) (lf 3187075) (lf 25840603750411) (lf 25840603750411)) (node (lf 1378133375302656034) (lf 7896107270340352737310) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 14363033811) (lf 14094180434) (lf 14363033811) (lf 14363033811)) (lf 140204310192311)) (node (node (lf 118208171548823) (lf 6420151563962208682000) (lf 118208171548823) (lf 118208171548823)) (node (lf 12416639157) (lf 7896161321232462676012) (lf 12416639157) (lf 12416639157)) (node (lf 51133398278171) (lf 9076870015751124008968) (lf 51133398278171) (lf 51133398278171)) (lf 140204578824415)) (node (node (lf 34636696838159) (lf 7895981166252251250712) (lf 34636696838159) (lf 34636696838159)) (node (lf 12819292319) (lf 9298140900131284402234) (lf 12819292319) (lf 12819292319)) (node (lf 778321) (lf 9003083047152732979222) (lf 778321) (lf 778321)) (lf 3244315))) (node (node (node (lf 756688309946753156) (lf 3359063) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 130304812884133) (lf 8855364982673246896156) (lf 130304812884133) (lf 130304812884133)) (node (lf 15906480269) (lf 747686058359308302) (lf 15906480269) (lf 15906480269)) (node (lf 140203907735727) (lf 7748524321546269409330) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 927837191354310794) (lf 3539327) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 103915996995749) (lf 7600842277067709333544) (lf 103915996995749) (lf 103915996995749)) (node (lf 1098999269854716114) (lf 16778535034) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 2056315)) (node (node (lf 14563877001) (lf 8043492064049366286352) (lf 14563877001) (lf 14563877001)) (node (lf 138001394393267) (lf 9150485876150976970798) (lf 138001394393267) (lf 138001394393267)) (node (lf 138003676356763) (lf 115458116829196) (lf 138003676356763) (lf 138003676356763)) (lf 3187075)) (node (node (lf 1318945) (lf 7822347312344609701912) (lf 1318945) (lf 1318945)) (node (lf 1564857) (lf 9298122893429356281928) (lf 1564857) (lf 1564857)) (node (lf 1777825) (lf 134150754304026) (lf 1777825) (lf 1777825)) (lf 3326245))) (node (node (node (lf 15944059559947) (lf 3260771) (lf 15944059559947) (lf 15944059559947)) (node (lf 131403519221927) (lf 7895963155152276619294) (lf 131403519221927) (lf 131403519221927)) (node (lf 14966972559) (lf 1071945232067444758) (lf 14966972559) (lf 14966972559)) (lf 2007157)) (node (node (lf 114908697043081) (lf 900806791724818462) (lf 114908697043081) (lf 114908697043081)) (node (lf 65424633258023) (lf 9150422822457658785832) (lf 65424633258023) (lf 65424633258023)) (node (lf 135804116164807) (lf 76974940848136) (lf 135804116164807) (lf 135804116164807)) (lf 138555311210682)) (node (node (lf 102815008792731) (lf 8855337954478412857360) (lf 102815008792731) (lf 102815008792731)) (node (lf 4094074925) (lf 8043618184630142189620) (lf 4094074925) (lf 4094074925)) (node (lf 14832853205) (lf 9002749776382260445198) (lf 14832853205) (lf 14832853205)) (lf 3383707)) (node (node (lf 1315079681447600162) (lf 7526983236581629083676) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 178126521466952) (lf 9150666037728258162766) (lf 178126521466952) (lf 178126521466952)) (node (lf 8120770601) (lf 130852890460196) (lf 8120770601) (lf 8120770601)) (lf 3162419))) (node (node (node (lf 112709673787525) (lf 3506545) (lf 112709673787525) (lf 112709673787525)) (node (lf 7583703081) (lf 7379517371482252951582) (lf 7583703081) (lf 7583703081)) (node (lf 14027448465) (lf 17248337958) (lf 14027448465) (lf 14027448465)) (lf 1135043461982617780)) (node (node (lf 98966516727940) (lf 1080963973643681827) (lf 98966516727940) (lf 98966516727940)) (node (lf 135801968320663) (lf 8855401018067335692328) (lf 135801968320663) (lf 135801968320663)) (node (lf 8120901717) (lf 8707601867903835865096) (lf 8120901717) (lf 8120901717)) (lf 9445872513900345131196)) (node (node (lf 51129237069837) (lf 6346391613663047041048) (lf 51129237069837) (lf 51129237069837)) (node (lf 1564735) (lf 9150666024534118629430) (lf 1564735) (lf 1564735)) (node (lf 6376054815) (lf 91269531746326) (lf 6376054815) (lf 6376054815)) (lf 3457297)) (node (node (lf 12282306727) (lf 6862963500321660567580) (lf 12282306727) (lf 12282306727)) (node (lf 1646665) (lf 9372063014101892137072) (lf 1646665) (lf 1646665)) (node (lf 62129722466349) (lf 134151559610406) (lf 62129722466349) (lf 62129722466349)) (lf 3408193)))) (node (node (node (node (lf 40134926082057) (lf 3539277) (lf 40134926082057) (lf 40134926082057)) (node (lf 792726454291169416) (lf 9297996768450533867548) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 13826097290) (lf 1157503178955145228) (lf 13826097290) (lf 13826097290)) (node (lf 69826572574767) (lf 135254024044626) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 9961448981879765196810) (lf 3375485) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 12215287987) (lf 8043699237328807100446) (lf 12215287987) (lf 12215287987)) (node (lf 5973385299) (lf 17248911468) (lf 5973385299) (lf 5973385299)) (lf 8121147509)) (node (node (lf 117658348617879) (lf 7895891089861657165840) (lf 117658348617879) (lf 117658348617879)) (node (lf 12416622761) (lf 6863008546213539004462) (lf 12416622761) (lf 12416622761)) (node (lf 12765696389844770185298) (lf 78074720927756) (lf 12765696389844770185298) (lf 12765696389844770185298)) (lf 9445881521099197104318)) (node (node (lf 87421577519247) (lf 7600878297068635340824) (lf 87421577519247) (lf 87421577519247)) (node (lf 17114325151) (lf 9372062984415078187066) (lf 17114325151) (lf 17114325151)) (node (lf 106390194915959185433296928) (lf 90170288537626) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3391773))) (node (node (node (lf 900812294652559497) (lf 3490139) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 1062946280693858444) (lf 8855401011470265925660) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 61028197523471) (lf 891801246435426318) (lf 61028197523471) (lf 61028197523471)) (node (lf 140203773255855) (lf 9003074055346641010738) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 26939175854089) (lf 783705503086960656) (lf 26939175854089) (lf 26939175854089)) (node (lf 134702322573477) (lf 9150368779262130241576) (lf 134702322573477) (lf 134702322573477)) (node (lf 65426781003799) (lf 945864784204152902) (lf 65426781003799) (lf 65426781003799)) (lf 69827243630683)) (node (node (lf 50029859676187) (lf 7895963147455695224848) (lf 50029859676187) (lf 50029859676187)) (node (lf 138001528610971) (lf 9150512897748741242926) (lf 138001528610971) (lf 138001528610971)) (node (lf 16846119067) (lf 135249326424076) (lf 16846119067) (lf 16846119067)) (lf 3252619)) (node (node (lf 270353) (lf 9150539907251877609496) (lf 270353) (lf 270353)) (node (lf 1548473) (lf 9372026963314640552008) (lf 1548473) (lf 1548473)) (node (lf 876579) (lf 9003083049351756234778) (lf 876579) (lf 876579)) (lf 3260711))) (node (node (node (lf 42334217674763) (lf 3211625) (lf 42334217674763) (lf 42334217674763)) (node (lf 1071961176731410598) (lf 6862963501421172195358) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 5436465229) (lf 10805788698) (lf 5436465229) (lf 5436465229)) (lf 1675407239156768852)) (node (node (lf 7674638256168252850312) (lf 1144001175226703902) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 101717107957927) (lf 8043681228427855724584) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804116066455) (lf 78074452492296) (lf 135804116066455) (lf 135804116066455)) (lf 68727732084797)) (node (node (lf 120409073885339) (lf 9298239956233342550032) (lf 120409073885339) (lf 120409073885339)) (node (lf 8389107757) (lf 8043618185729653817398) (lf 8389107757) (lf 8389107757)) (node (lf 14832804045) (lf 97866064740366) (lf 14832804045) (lf 14832804045)) (lf 3260681)) (node (node (lf 810742502202318980) (lf 8855148809891132719132) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 21743960140) (lf 8855401042256591503444) (lf 21743960140) (lf 21743960140)) (node (lf 197920146653224) (lf 7305712384087305895972) (lf 197920146653224) (lf 197920146653224)) (lf 3309875))) (node (node (node (lf 112711552966797) (lf 3309941) (lf 112711552966797) (lf 112711552966797)) (node (lf 11879702673) (lf 7379535385880762466334) (lf 11879702673) (lf 11879702673)) (node (lf 16174948553) (lf 1157554857747251238) (lf 16174948553) (lf 16174948553)) (lf 66528440148023)) (node (node (lf 116560313417860) (lf 1080973869248479267) (lf 116560313417860) (lf 116560313417860)) (node (lf 9076626847213796245654) (lf 9150566937645734903848) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14564384981) (lf 97865662087176) (lf 14564384981) (lf 14564384981)) (lf 2089087)) (node (node (lf 12684861595) (lf 6862900447727854010392) (lf 12684861595) (lf 12684861595)) (node (lf 8523341883) (lf 7527172404258653405242) (lf 8523341883) (lf 8523341883)) (node (lf 14967070935) (lf 115458787917846) (lf 14967070935) (lf 14967070935)) (lf 3211543)) (node (node (lf 22542605918217) (lf 6862972507520915324956) (lf 22542605918217) (lf 22542605918217)) (node (lf 4899528713) (lf 137449759055994) (lf 4899528713) (lf 4899528713)) (node (lf 13429734148749316948012) (lf 108863597101106) (lf 13429734148749316948012) (lf 13429734148749316948012)) (lf 3522881))))) (node (node (node (node (node (lf 1130628) (lf 3293509) (lf 1130628) (lf 1130628)) (node (lf 2751766537) (lf 6863008536317934354460) (lf 2751766537) (lf 2751766537)) (node (lf 972891882211819656) (lf 1157516372826439688) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 139104127393965) (lf 135251876560946) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 7527046286980775231620) (lf 3342711) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11879653521) (lf 8043618172535514284062) (lf 11879653521) (lf 11879653521)) (node (lf 1522266157846528083) (lf 11946434610) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 17114800375)) (node (node (lf 47832447049751) (lf 963886874261880867) (lf 47832447049751) (lf 47832447049751)) (node (lf 3825655833) (lf 9372062974519473537064) (lf 3825655833) (lf 3825655833)) (node (lf 16711885013) (lf 134149546344456) (lf 16711885013) (lf 16711885013)) (lf 115457138711704186634747966)) (node (node (lf 1302559) (lf 9150296712871999160344) (lf 1302559) (lf 1302559)) (node (lf 8523341871) (lf 8043708259921224646714) (lf 8523341871) (lf 8523341871)) (node (lf 17114587351) (lf 137449020801046) (lf 17114587351) (lf 17114587351)) (lf 3375385))) (node (node (node (lf 84122371432581) (lf 3227987) (lf 84122371432581) (lf 84122371432581)) (node (lf 33538124849165) (lf 7896107269240841109532) (lf 33538124849165) (lf 33538124849165)) (node (lf 6241755149) (lf 10805673996) (lf 6241755149) (lf 6241755149)) (node (lf 13503584177088541573166) (lf 137454792163436) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 87420906365067) (lf 3506557) (lf 87420906365067) (lf 87420906365067)) (node (lf 33538661834789) (lf 9298122870339612098590) (lf 33538661834789) (lf 33538661834789)) (node (lf 134704738771155) (lf 16375513121) (lf 134704738771155) (lf 134704738771155)) (lf 136905775554745)) (node (node (lf 10330573028833030774806) (lf 7379400270195359711248) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 16711622809) (lf 8855274920576303972398) (lf 16711622809) (lf 16711622809)) (node (lf 121510733439131) (lf 84671790792716) (lf 121510733439131) (lf 121510733439131)) (lf 1056889)) (node (node (lf 105014031999119) (lf 8043618169236979400728) (lf 105014031999119) (lf 105014031999119)) (node (lf 499769) (lf 8855365006862502707272) (lf 499769) (lf 499769)) (node (lf 1826977) (lf 7305658335394219212826) (lf 1826977) (lf 1826977)) (lf 3408159))) (node (node (node (lf 9597722763) (lf 3473761) (lf 9597722763) (lf 9597722763)) (node (lf 26941189316623) (lf 9371927859933582409756) (lf 26941189316623) (lf 26941189316623)) (node (lf 16040730831) (lf 10066599958) (lf 16040730831) (lf 16040730831)) (node (lf 111225898279995991998988336) (lf 9076897071433748742214) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 82209907429036952849072140) (lf 900803493189935128) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12685058213) (lf 7896026211044618059816) (lf 12685058213) (lf 12685058213)) (node (lf 135804250415315) (lf 1157559260491448428) (lf 135804250415315) (lf 135804250415315)) (lf 13946297033705294348346)) (node (node (lf 50031738740763) (lf 9371729694952907980816) (lf 50031738740763) (lf 50031738740763)) (node (lf 1126004373065261210) (lf 9298122879135705120814) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 6241869853) (lf 9076473702282449567758) (lf 6241869853) (lf 6241869853)) (lf 3326211)) (node (node (lf 303139) (lf 6198817663272125448220) (lf 303139) (lf 303139)) (node (lf 1515681) (lf 9372026965513663807564) (lf 1515681) (lf 1515681)) (node (lf 2023623) (lf 8781397866791225835556) (lf 2023623) (lf 2023623)) (lf 3391789))) (node (node (node (lf 9887652997286160605194) (lf 3211631) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 1450033) (lf 7379481342685233922078) (lf 1450033) (lf 1450033)) (node (lf 7583965261) (lf 11006148641) (lf 7583965261) (lf 7583965261)) (lf 139104933028021)) (node (node (lf 12147957893) (lf 927837185984806947) (lf 12147957893) (lf 12147957893)) (node (lf 105015642841255) (lf 9371864816135868874792) (lf 105015642841255) (lf 105015642841255)) (node (lf 9076798002144061472918) (lf 7305604282303086018568) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 114852675792889672121417788)) (node (node (lf 837756402579759242) (lf 6862891440528599253016) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 16980091067) (lf 9150485880549023481910) (lf 16980091067) (lf 16980091067)) (node (lf 16980353181) (lf 134149948997646) (lf 16980353181) (lf 16980353181)) (lf 3293453)) (node (node (lf 1368103) (lf 7379454319987958022172) (lf 1368103) (lf 1368103)) (node (lf 179226167279687) (lf 9150666042126304673878) (lf 179226167279687) (lf 179226167279687)) (node (lf 68727060930667) (lf 9076743930354720194596) (lf 68727060930667) (lf 68727060930667)) (lf 3359031)))) (node (node (node (node (lf 1155205) (lf 3227975) (lf 1155205) (lf 1155205)) (node (lf 92919941079177) (lf 7527109337371195686940) (lf 92919941079177) (lf 92919941079177)) (node (lf 118761216090248) (lf 1157533965012746248) (lf 118761216090248) (lf 118761216090248)) (node (lf 138554371571884) (lf 130855172161606) (lf 138554371571884) (lf 138554371571884))) (node (node (lf 25840603766799) (lf 3449251) (lf 25840603766799) (lf 25840603766799)) (node (lf 32439284441139) (lf 9371783745845017919518) (lf 32439284441139) (lf 32439284441139)) (node (lf 120410953392339) (lf 13288611910) (lf 120410953392339) (lf 120410953392339)) (lf 136905775308983)) (node (node (lf 1252047979033067543) (lf 1144050653250650147) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 3825541145) (lf 8043618180232095678508) (lf 3825541145) (lf 3825541145)) (node (lf 16711884953) (lf 8781541966586139164680) (lf 16711884953) (lf 16711884953)) (lf 140204578889967)) (node (node (lf 34636696870927) (lf 6715371531134182948888) (lf 34636696870927) (lf 34636696870927)) (node (lf 12819325087) (lf 8043744288718243676218) (lf 12819325087) (lf 12819325087)) (node (lf 17114587295) (lf 9002902903167637831702) (lf 17114587295) (lf 17114587295)) (lf 3490073))) (node (node (node (lf 110511187435657) (lf 3375445) (lf 110511187435657) (lf 110511187435657)) (node (lf 97318390243469) (lf 8043699236229295472668) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027432077) (lf 1157559254048997388) (lf 14027432077) (lf 14027432077)) (node (lf 16175194319) (lf 135256305746036) (lf 16175194319) (lf 16175194319))) (node (node (lf 927828394321764490) (lf 3408255) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 101716973740197) (lf 9371927861033094037534) (lf 101716973740197) (lf 101716973740197)) (node (lf 16443416787) (lf 16509837430) (lf 16443416787) (lf 16443416787)) (lf 9445854497302812229816)) (node (node (lf 14563877015) (lf 6862900443329807499280) (lf 14563877015) (lf 14563877015)) (node (lf 67623924949019) (lf 7600959373956556062766) (lf 67623924949019) (lf 67623924949019)) (node (lf 138003676356819) (lf 91268860657676) (lf 138003676356819) (lf 138003676356819)) (lf 2105593)) (node (node (lf 8191210140627843104918) (lf 8855337958876459368472) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1056817) (lf 9298113886230101524552) (lf 1056817) (lf 1056817)) (node (lf 1810593) (lf 115459056353306) (lf 1810593) (lf 1810593)) (lf 3227941))) (node (node (node (lf 1171595) (lf 3162467) (lf 1171595) (lf 1171595)) (node (lf 11142112670088899641358) (lf 6715371534432717832222) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 16040714439) (lf 1157533965952270358) (lf 16040714439) (lf 16040714439)) (node (lf 9445818464107209818288) (lf 9224480056511715786868) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 97316511015053) (lf 1080949679992365084) (lf 97316511015053) (lf 97316511015053)) (node (lf 1499191) (lf 7379535391378320605224) (lf 1499191) (lf 1499191)) (node (lf 122609976631495) (lf 1157560360137310318) (lf 122609976631495) (lf 122609976631495)) (lf 139654890217690)) (node (node (lf 85232590957989897477251082) (lf 7600959357463881646096) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 4094124077) (lf 9372062977818008420398) (lf 4094124077) (lf 4094124077)) (node (lf 8389369933) (lf 7748326143371455447054) (lf 8389369933) (lf 8389369933)) (lf 3482023)) (node (node (lf 29140078370853) (lf 6715326497336932417564) (lf 29140078370853) (lf 29140078370853)) (node (lf 2105505) (lf 8855401038958056620110) (lf 2105505) (lf 2105505)) (node (lf 8121098313) (lf 108862657576996) (lf 8121098313) (lf 8121098313)) (lf 3359023))) (node (node (node (lf 95117487743115) (lf 3408241) (lf 95117487743115) (lf 95117487743115)) (node (lf 3288702993) (lf 6862999530218191224862) (lf 3288702993) (lf 3288702993)) (node (lf 14027448525) (lf 11140382753) (lf 14027448525) (lf 14027448525)) (lf 138555110105268)) (node (node (lf 14295474309) (lf 963869282075574307) (lf 14295474309) (lf 14295474309)) (node (lf 135801968418967) (lf 9298086847040151207976) (lf 135801968418967) (lf 135801968418967)) (node (lf 5973401673) (lf 90169080578056) (lf 5973401673) (lf 5973401673)) (lf 139105067180253)) (node (node (lf 981886983952621706) (lf 9150287705672744402968) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 12684992669) (lf 8855401025763917086774) (lf 12684992669) (lf 12684992669)) (node (lf 6376087583) (lf 90170020102166) (lf 6376087583) (lf 6376087583)) (lf 3375377)) (node (node (lf 1324087980348203042) (lf 8043537106642709839900) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 14430052551) (lf 9372081014206750490710) (lf 14430052551) (lf 14430052551)) (node (lf 59930564993069) (lf 115459861659686) (lf 59930564993069) (lf 59930564993069)) (lf 3506491)))) (node (node (node (node (lf 22541666230281) (lf 3391821) (lf 22541666230281) (lf 22541666230281)) (node (lf 101716168319113) (lf 8043618171436002656284) (lf 101716168319113) (lf 101716168319113)) (node (lf 14698537099) (lf 1107974028146950152) (lf 14698537099) (lf 14698537099)) (node (lf 62129856929871) (lf 129756465823826) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 43432789794827) (lf 3219847) (lf 43432789794827) (lf 43432789794827)) (node (lf 1378133375436873762) (lf 8043681222930297585694) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 14631469267) (lf 17248698450) (lf 14631469267) (lf 14631469267)) (lf 16577650871)) (node (node (lf 118209782161559) (lf 7379382255796850196496) (lf 118209782161559) (lf 118209782161559)) (node (lf 12416639145) (lf 9371927868729675431980) (lf 12416639145) (lf 12416639145)) (node (lf 67626206978075) (lf 9224470989938833129480) (lf 67626206978075) (lf 67626206978075)) (lf 140204578824383)) (node (node (lf 86441664234464075638292494) (lf 7379481339386699038744) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 17114325175) (lf 9371927876426256826426) (lf 17114325175) (lf 17114325175)) (node (lf 761945) (lf 9076870023447705403414) (lf 761945) (lf 761945)) (lf 3277083))) (node (node (node (lf 900803498022609028) (lf 3424599) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 130303739076749) (lf 8043735265026314502172) (lf 130303739076749) (lf 130303739076749)) (node (lf 1062970472298815628) (lf 9529729038) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 132507191861423) (lf 9002902918560800620594) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 1187857) (lf 684626310546522128) (lf 1187857) (lf 1187857)) (node (lf 12685058227) (lf 7895990182247599030312) (lf 12685058227) (lf 12685058227)) (node (lf 1761367) (lf 17249026170) (lf 1761367) (lf 1761367)) (lf 69827377979483)) (node (node (lf 7969822190145161576584) (lf 6420223621556246741008) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 138001394393243) (lf 9371846805035894243374) (lf 138001394393243) (lf 138001394393243)) (node (lf 16846119123) (lf 129751768203276) (lf 16846119123) (lf 16846119123)) (lf 3195139)) (node (node (lf 270367) (lf 8855364980474223640600) (lf 270367) (lf 270367)) (node (lf 1564849) (lf 9371909869724328706120) (lf 1564849) (lf 1564849)) (node (lf 2105553) (lf 135250265948186) (lf 2105553) (lf 2105553)) (lf 3162407))) (node (node (node (lf 24740152582155) (lf 3309923) (lf 24740152582155) (lf 24740152582155)) (node (lf 105015105872015) (lf 8043537107742221467678) (lf 105015105872015) (lf 105015105872015)) (node (lf 16040714383) (lf 1157559254720086038) (lf 16040714383) (lf 16040714383)) (lf 68727597867093)) (node (node (lf 114910844559497) (lf 927828389891694622) (lf 114910844559497) (lf 114910844559497)) (node (lf 65424633258007) (lf 9371783751342576058408) (lf 65424633258007) (lf 65424633258007)) (node (lf 118211661586583) (lf 8781280757807751200776) (lf 118211661586583) (lf 118211661586583)) (lf 139654822838458)) (node (node (lf 120407194837147) (lf 9150485859658302554128) (lf 120407194837147) (lf 120407194837147)) (node (lf 4094074909) (lf 9371864822732938641460) (lf 4094074909) (lf 4094074909)) (node (lf 14832853197) (lf 91268994875406) (lf 14832853197) (lf 14832853197)) (lf 3178761)) (node (node (lf 99517413531813) (lf 7600770212876601507868) (lf 99517413531813) (lf 99517413531813)) (node (lf 178126521466952) (lf 9298239990318203011150) (lf 178126521466952) (lf 178126521466952)) (node (lf 197920146980936) (lf 134151425392676) (lf 197920146980936) (lf 197920146980936)) (lf 3195187))) (node (node (node (lf 95118293082253) (lf 3539313) (lf 95118293082253) (lf 95118293082253)) (node (lf 7583703057) (lf 7600878300367170224158) (lf 7583703057) (lf 7583703057)) (node (lf 14027432137) (lf 891803996489564198) (lf 14027432137) (lf 14027432137)) (lf 2023543)) (node (node (lf 116558702772356) (lf 1116992771199516707) (lf 116558702772356) (lf 116558702772356)) (node (lf 7010591510958326464662) (lf 9150548923247225389096) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5973385241) (lf 9002749773083725561864) (lf 5973385241) (lf 5973385241)) (lf 9445872513900345000124)) (node (node (lf 10478164998020239958042) (lf 6420178589958019465240) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 4228341815) (lf 9372026953419035902006) (lf 4228341815) (lf 4228341815)) (node (lf 8523604047) (lf 7748380190965030502422) (lf 8523604047) (lf 8523604047)) (lf 3490065)) (node (node (lf 12282355879) (lf 8043555121041219354652) (lf 12282355879) (lf 12282355879)) (node (lf 5973286983) (lf 9372081028500401651824) (lf 5973286983) (lf 5973286983)) (node (lf 68726792233005) (lf 135251071254566) (lf 68726792233005) (lf 68726792233005)) (lf 3440961)))) (node (node (node (node (lf 1188972293469110281) (lf 3359055) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 828755251310133384) (lf 9371783744745506291740) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 14631403658) (lf 725162012774154252) (lf 14631403658) (lf 14631403658)) (node (lf 62129856700463) (lf 137453047332946) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 9961593097067841052682) (lf 3391869) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 12483723443) (lf 9371864810638310735902) (lf 12483723443) (lf 12483723443)) (node (lf 6241820755) (lf 15972810785) (lf 6241820755) (lf 6241820755)) (lf 8121147481)) (node (node (lf 117659959230615) (lf 9297843639466133225488) (lf 117659959230615) (lf 117659959230615)) (node (lf 12416622745) (lf 7896026214343152943150) (lf 12416622745) (lf 12416622745)) (node (lf 12765570287955625000986) (lf 7748272099076415275020) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 9445881518900173848766)) (node (node (lf 105014032031895) (lf 7896026202248525037592) (lf 105014032031895) (lf 105014032031895)) (node (lf 516157) (lf 8043699260418551283784) (lf 516157) (lf 516157)) (node (lf 1827037) (lf 7305649328194964455450) (lf 1827037) (lf 1827037)) (lf 3440925))) (node (node (node (lf 1138699) (lf 3318163) (lf 1138699) (lf 1138699)) (node (lf 1062952877965025420) (lf 9298122869240100470812) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 12322920488879407095878) (lf 945844441963970574) (lf 12322920488879407095878) (lf 12322920488879407095878)) (node (lf 1144046262788145326) (lf 9003083062545895768114) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 44531361898505) (lf 900799095143424016) (lf 44531361898505) (lf 44531361898505)) (node (lf 16443154611) (lf 9297942731852075089960) (lf 16443154611) (lf 16443154611)) (node (lf 65426780905495) (lf 1157540566243360838) (lf 65426780905495) (lf 65426780905495)) (lf 69827243630651)) (node (node (lf 50029725442059) (lf 9150341744470226436112) (lf 50029725442059) (lf 50029725442059)) (node (lf 138001260109979) (lf 9371873826633658515502) (lf 138001260109979) (lf 138001260109979)) (node (lf 9224371956933029675162) (lf 137448349712396) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3260675)) (node (node (lf 1319071) (lf 9298113859841822457880) (lf 1319071) (lf 1319071)) (node (lf 1548465) (lf 9298276015816687157320) (lf 1548465) (lf 1548465)) (node (lf 23757406242) (lf 9076870025646728658970) (lf 23757406242) (lf 23757406242)) (lf 3309863))) (node (node (node (lf 24740957921293) (lf 3309929) (lf 24740957921293) (lf 24740957921293)) (node (lf 1071953480082833550) (lf 7527046288075924013086) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 5436465225) (lf 17248239642) (lf 5436465225) (lf 5436465225)) (lf 1675407239156768820)) (node (node (lf 7674638256168252833928) (lf 900812289282998307) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 101717107957911) (lf 8855337967672552390696) (lf 101717107957911) (lf 101717107957911)) (node (lf 9076798002144061571270) (lf 6567680476157833232392) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 68727732019261)) (node (node (lf 102815008776331) (lf 9372026932528314974224) (lf 102815008776331) (lf 102815008776331)) (node (lf 8389107741) (lf 8855274924974350483510) (lf 8389107741) (lf 8389107741)) (node (lf 16980353237) (lf 108861181181966) (lf 16980353237) (lf 16980353237)) (lf 3293449)) (node (node (lf 98967590600869) (lf 9150296715071022415900) (lf 98967590600869) (lf 98967590600869)) (node (lf 1630279) (lf 9298122900026426048596) (lf 1630279) (lf 1630279)) (node (lf 7449976939) (lf 7748524313849688014884) (lf 7449976939) (lf 7449976939)) (lf 3326259))) (node (node (node (lf 6346382602072256233604) (lf 3211639) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16174686383) (lf 7527109338470707314718) (lf 16174686383) (lf 16174686383)) (node (lf 14027399313) (lf 1157555957258895398) (lf 14027399313) (lf 14027399313)) (lf 69826975031351)) (node (node (lf 1237015) (lf 1117002666804314147) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651826838) (lf 9150666016837537234984) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14564384969) (lf 108860778528776) (lf 14564384969) (lf 14564384969)) (lf 69827243729007)) (node (node (lf 14832345243) (lf 7379409281792660979736) (lf 14832345243) (lf 14832345243)) (node (lf 4228309039) (lf 8043681238323460374586) (lf 4228309039) (lf 4228309039)) (node (lf 14967070927) (lf 129752439291926) (lf 14967070927) (lf 14967070927)) (lf 3227927)) (node (node (lf 2751782949) (lf 7600842270470639566876) (lf 2751782949) (lf 2751782949)) (node (lf 598025) (lf 1157502079175065608) (lf 598025) (lf 598025)) (node (lf 13429788191944845393964) (lf 115460666966066) (lf 13429788191944845393964) (lf 13429788191944845393964)) (lf 3547567))))))
set_option maxRecDepth 524288 in
private def p32120 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1cb45e583590e622f1c2368277037a2dec02981cd0e4216941e783bb055a1f843a587710f121fd406381270762022c07f819503662a7a5bdcf31079a0f0c11f8b7b0e561cc45e38f310e5a2f2c58885f3198e3d161658e9096f71cac3978bc90e622f1c2e78ba30ba22b9c7ab89591e621cb45e586590cae2d5c5e281d703b22c445bd8f449eaf16dc1e783cd0062037a63ecc7d1eab0be416a802c909f213c2df4f518e5e1cb43374f4581e228c2450c79d11421e22438c74f10e13d0e1e683c31e86076c00482429e870f341e18007181e075c01c806f047d303e1e683c304752dee0b882250be6017c0448c2a96f30fe46074b77879a2dae1e48b69843608840068006805b1cc4397872b16ee2de401685cf16d100b62db85b3005a2c3600a840e959b1cbc396866c9293172c110402d8b6e16cc207872b0e622ddc3978b790ba22b343968b7b1e8600cc01889a5129206ec2368f4516d6153c2f8802d00a6032c3b888178e96205c215402d8e561cc45bb872d16f617c401683cd078630ac031823f16193d16395873116ee1cbc5bc85d1159a00c44a48033134a3d147a1802d0b6e16b47a884369ea701440034f518e561cc45bb846d0e5e2de427d81bb00a63d3e0658f4d8ee61d343c5812a9e970f9c7a4c3db1e8f39b44054f4586220c4c566803313493d0e13a8277159a00c44a44f418d6a0d1a79fc3590dd13ce6450889e96a71ecc403c83f100d00b6395872f16f21cc45bb872d0b6e16cc2e885cf159a2da479f802d0e561cbc5bc872d0e622ddc2e88acd0792182c77b872b0e5e2de43968b7b1e722d4a016c72b0e622ddc3978b790b9e2da42e88acd053a1cc439683cd0792182c30481d7044600b400380731df91e463a987909e7f182c202872f0e5a0f341e4866f0b96075c10d4f3d805a001a79dc2cb0cdd3ce632c8ca89e6f154c0bc48018b7e200444a884e9e6b0cfc1504f33809a05ba798c7310e5a1822797c48d000620a4435873e9e5b0cfc0b34f2b833a05a2794c0230f6e1d5e44a87569d771f0475d83e69e4f01340034f258e56162c2dd4f238ab6056c0c24f21871e057c0d849f99e420d4c1a789f89e4327d41ae8a1c9e3f22343fb4f1d88ee101a78dc3bb0b4a06c20acc159000d3c6602580069e2f0dbc0f24f1583820d941c583d09e2709e411f4f118b4a169c1e846538e62194a597c7f507612a46321862894cf2a44049809114cd2a46548808f165d3c2678483b09e1f075c11142f785f6172417b4f0d809201fa785c75310993a1612d85c504c11df6742877c911b1d34446407d8382159403e818490931d44424859c9037212c40d4f098fe622ae45688aa9e0f1e4c782c8970ef93c0e45087e08f2b22043ca4f0186760b9c1504eff931219644c34efd85020da40eb82389df7070c09b85b307a13be60bc82ad0f3e223c3f14ef783ae0da41664ef586d20a041e84ef385820792778c5630df53bbe6448c8507a13bb66388c7507a13bae1c583409dd30b04773c20d03c53a7e74f877c9dcb0aec14f4ee3857603d209bc1c3026d3b861c68346835706fc1c781aa9dbf1eec3b6c8810ed93b7615d829c9db7135424c4ed98b86171c715470d8e461c3276bc7250aa60ec40bc87f51dab22843ce4ed3876221c443987f89da308dc0f2486f914221ba767c881113120d64568834903f22b440f4863912a218a766c2cb03c93b2e74781ea90a321442df4ec98f7a1e0643587809d8f092c61d4ec58b6e16b40038009086d2b5628d8eae95a71cc43978ad5159e173c5694ec39d6a0f92760c83f10251cee39d80029d7f1eac3db4ebd808e39c600780069caf39c43ca47b987f20f9239ccebd1cae170c2e0872d0e561b3c28981c90b66169429b84df1d7e3b0465884b9091a209439c87b9101a07ac1f38eb18e621cbc7584ec18e621cac122863f08723abc6584ebf8e5a1cac3678537192d3af672b85c319211d1600187438e8a1d0a3a4c7490f813aee3a488149d731ce440683e88ed7225c3b54eb789ae048a75ac813107e1efa759c013000d2dd6398872f0ba617545ba4eb18ba617545f34eaf89723ab61f48eab891a3aa64068e9f912e209272bc72d0e56395c3674e8d87ba1cd640087350e671ccc0014e7b839239ea3dac7490f69395e29b8c970e5a3a343978e6b194a32a428981c91d52395c3a0c5bf10aa1d044148e9e9d531cc4396860908463a9e2508ea589163a8e1ee8ea19cda208a74fc4a109153a36396872b1d1939960018e6503a93a7630b85be9d0f07247434e9b907e20aa74cc06318553a5674a85be9d2f16fc2458e9590aa3a4e43588289d23004c0f24e8f8b7e1ee444b88509d1b0f0c1dd83410da13a2e24682971d1320ac41f87dc9d0f092c0f74e85912e1f5a741c1ff03d93a060e482d51ce716fc73982969cff004c07e4e7d9cb61f5a149c2930fae1ce43dc81ec9cf70b5414b4e7990aa16fa3d5c8950f5539de73a8e730b7d39d615482948ec722543b14e7390aa1f6e43587da9ce3220439d467f8cfe2d3a737c7310e5e1cac5838aff0c3a2af2736c895100139ae15f866e9cd3074c733c0031ccb1eac44a87329cc7011c0034e6190a2397e44b880c8e7b1cf4429c8530b7d397626b84989cb7225c3dc4e59839231d272bc5df193939560e481ee8523072c1484e5383960a4a728c3eb0809) (ReplayFast.packedGroup 6 0xb4247869709c500c63a5867711161a8a017c72d0e561cc45fb835f0aa606e45fc872f17ea1c842db83cf079a195c27a86e5113e229c3a587510f12210c3d1859d17861094018841117b2118c22f895f177a037c7ab802f002a2c0c4e283110255044e1e183cd04721cc43968cb881771cac3988bf9079a0f0c08980bb04722c6205dc72d0e561cc45fb8553037202ec3a5879d0e421cbc5fa889f061217945188b5906be1ba45e1865717ca03cc5fc85b7079e0f3402f895f178a036a089c72d0e620c243048113001a2fe45e4430997f216dc2d684370e561cc43968bf701761d2c3f0879d0aa606e45fc83cd07862f0c032823f1631044e05d874b0f3a1cb4395873117ee154c0dc8bf90e5e2fd42db83cf079a037c4af81130cb22d645e1805f1632075c61087e282271cc439580bb0e96227c3ce872d17ee0d7c2a987210dd2179439587310b6e0f341e78bf901be257c3968bf70aa606e42d68112832f1cac39885b7079a0f3c5fc80df12be227c3ce872d17ee0d7c2a981b90e5e2fd439085ad0cae1ba42f281139786018421b8030817f06e40bc40bb8e561cc40dc872f17ea1e2405d89c509f60c4c09340bb8e561cc454f8b590e5e1cb405d8bcb01d619b462b40bb97f21cac39885b7079e0f3405d895f025a037a05dc72b0e5e1cc45fa8e6917d613c442187a70e5a2fdc2a981b917f21c840cb83a1061200b4089812d156215d42ce819b017e02ec5ff419791161cac3988a9f16b21cbc5fa8e6917d613c45d188430fea1e9c3968bf706be154c0dc8bf90e420f0c1dd83b1179604b4351867d005a044c558857506f616745cd8299068204e47308197017e2ffa5d1c7310e5609cc1378b03163204b45d14e698e561cc454f8b590fea1cb45fb835f03722fe43978bf50e4216dc1e783cd022a045c558802d06120e041d8812d01be257c139826f16062e8c58c4e6190861e9c396872b0e622fdc2a981b917f21cbc5fa87210b6e0f3c1e6867d005a044c55885750b3a065c04580bb01b6257a54fc72b0e5e1cc45fa87891cc2271454f872d0e561cc45fb872f17ea19645fc83cd07920f0c1dd8e691df6315c0058bc90f8d39a6395872f0e622fd45fc85b7079e0f341e4812d01be257c030803118422564111801317932f240034c218b6e16cc2074a9f8e561cbc3988bf5061a1cb45fb865906be154c5fc83cd0792308454f812d039a2ffc11182071605398618681b909f6049a664c5b70b66172c20248a1837622823fbc3b102521fdc3c5c88f0f15331e3fb83b099731f843088779193931f678f83b098db06ec7a74c318f16223c3b94c1197ca03c45ac4c0f8b6e16cc1e683c9044210343f148338ea220ca5fcc00f1e312f2e396872b0e622fdc3978bf50cae19645f280eb16b11f9e45687e697931cc439585b70b5a0f3c1e683c3082a013c028841317e2036c0c28f1b17b2257c5258ab1012204f46184bc78bca10da3c7c84b0f1d2f160278006966f2cdc59f83e116912f0e1af81789463196479f49598e621cac4ac85cf14612566398872b12b22ef25d1c3cd07923c3a5bdc7a510812de62ce87758f16223c422474f8e9e1dd23d2c8ad0f492b9e0b08006914304ac4508178959b1f5c43fc89710fd1f1e3e38acc90df083c0f1473f8e7e000a3e3c7c70b962c443e38ae70b8e21ba573c72f0e5a3cea437c7e10e621cb4304886f15cd1f1e2db85b3080a1f1a149c1c905252c6e096811e8f8f1f843e38f311ea2002c16580eb007607ec1518f43000e1de401f8c6d1293071c73447c78fc21cc4396894916ae18242d985b7080e2c6c397872d079a0f243e38f3b04452d5e1ff8b7896371cc4396872b178617c45de486f981e1de6398872d0e561de44378bf696231cbc3968e6a95cf32e466483c9077631f24d9c0df12bd25263f08f3112911f1e2db85b3081e1cc4397872b13661f1a518c5d5160525261e683c9129216dc2d9840f0e5e1cb439587e3136617c45fc85cf178526ce2db85b3081e1cbc3958c1107fe2f044acc5d115c921be2fa8b1a8ef31cc439587788fc71cc4397872b0f8f2fd458185d517791de62f885f716311d4e1ee8b5303a5090e3a9877880630f34018872b1e621cb45e58731178e0f0c12187c68fc300c43f08f31181d1f86798872b0e5a2f2c3988bc70f8f2c442f98c9c845b39842df40318e5e1cac5e48731178e00c42e88ae680631cac3978bc90e622f1c01885cf1745065643787c680632dec02981cd0e561cb45e58731178e1f8400a803112b206f413b846d01961dc43a587c7032a2d5c0eb8b110be60d7411641958e561f8401989b3006225643978bc90e5a2f2c32c81948fc32dec008872b0e5e2f243968bcb0fc2196432b8b57178a075c07885b7079e0f340448087008e03723f0cb7b0022014c0e6872f0e562f243968bcb0b6e0f3c1e687e112b2037402387e31462021c2a9835f03ae2d5c1868a9f83723be23f1cb7b00223cc4395872d17961cc45e38077162217cc7668cc68fc33cc4395872d17961cc45e387e103ae2c442f982cb198d1f86398872b178e11b413b81bd16f6014c0e6872f17921cb45e5872116ae0d64186819513660ab43f087e30e961d343b887f50f3e031c1d88a9f1e6e28c254fc08b0e5e1cb439583cf02f6039478d8675153e063c63241958e5e1cac5e484fb061a)) (q (ReplayFast.packedGroup 6 0xb6425f8b6f158e17445b8402d996e0d0c77782f905aa2c640168c9119621cb42d985a5189a139c25f8b5b0d722dca576caeb15da173c56c4b078e5e1cac4ac8b068c571bfc3154b19833a055c0038167162f038408d467f8e5e1cac33f4b1397a618745e7467f8cfe2c4c33d8679163d2c4e395872f0cfe00b433e8b489623067405a4867912e219a585c157016a058c56b4af78b9e2bda56bc15707920eec56b4b0390b216fa56bc29f05420bfc0ce800701da059a558cbf3160217545dd49ff8c46187c017419783923b2a0abc04b0e5e1cac1e785b70b5a0f341e483c30776013c02880db187606140ab8a4d13fe3294130843d1922172c2e38eed19623b1c39c8cb70dfe2d3c0cb8a9f8d3a32a20abc5ad07860f3c0288185079a16dc02780db18521cc4396872b0b660eec20984170c121b3c64e823f196e0d1c2148157153e113c648840507f22e7c5d086bb16f92a7e2db85a5194a116c37f8a698b8e32c24ffcc5f18760f3c78d85b70b660f341dd8a4d194a09844ff8c750b96324420283f914c7299c4a749ff879e3c6c1e183bb1d8e1ce453489ff068e04ec5914a4d8e621cac1e683bb0c7e171412d4a4b83720c3c0954a47803209bc02f8c6c943f0a0c06d49fb8b021c7a33fcb210cfe2d124e2c13301f5102e17482a1071e046a204c4090b62102a4d9c1c3022a06ca4b0c47f01b5257e335855f0ded250e39683210cce1aba495c35f0dcd227e2ce8b7b0335222e0af80069063004c0f14179837a01842a881788feb06e41ad805f02f11f8e0018e5702951f8625784968f8f0c4c27d87758b3a1dd409347a79d7607b23d1c1bd062613ec7a680c88f3b172c10d479b8b6e16cc202477790961dda3bcc27708da031a039c0731ce11d362a98bc30e9a1ba23aac0491ce11d4626b811c82ef154c1af86e902ee1d36453874b90961e8a079c0f3000d0bde17b8a47143e051c4f142f785ee2a3c09e8b96805300a406f4721857e0a7a33ac4510841147e62f8cb7065e32220cbc5ad07860f3c02881850e621cb42db83cd0776036c0cb8157082a104c2e182610a3e182c64e451f8b5a0f0c1e78185005e1cb4395851f149a17cc4fd451f879e3c6c2db83cd01b600bc396872b0a3e17cc4b08b5117b6017c0498c1c8a3f00bc3958b131616298c58b861f027a318a0abc7310e5a1f84308877902ad0c26017872f0e562e742e88ad685ef050409d8aae832f1cb4397866f079a0f0c05d41578e560f341e18c2b047e055c49580651285055e030806313f502ee1658238805f2fe401787c70176002c5e4402f87862fe42d683cf0e561cc40178a4b0176002c0cb81850e5a2fdc00381591e462e6c5f886bb0da6334a05dc19717f202ec0ab8c2e817702ec5fc872b0e6200bc5258bc90e5e1cb407680ef0ce9055e39587310b6e0f341e78bf901be257c0cb85ad078600bc52581850b66305405c8c41009a0bdc4e28019177a101c228842102ae02ba17bc72b0e6200bc17b8a4a81771cac39885b7079a0f3c5fc80df12be065c2d683c3005e292c0c287c7182a30bc05c8c41017601345818017138a0bde0708006832f1cac398802f14961cb45fb872f17ea195c32c8c1081771cac39885b7079a0f3c5fc80df12be02ec1e185ad005e292c3e381850e5a2fdc3978bf51dfa2d6432c8c15185e02e4620804d000e004c11c40bb8fc22fe4398872d0e562c6430887791d3100be05d802f02270144061c00b000d02ee398872b0176030c5f240bb8e561cbc3988bf5079a0eec1e183c9017603fc77d89c5062613ec2db83cf17f2037c4af81b90b66065c3a58789025600642078bbc818700bc02880070e561cc401780c317e214e4397872d0b6616b425a80f30cdd030e0178051017603fc39587310b6616941e783bb018615ac2b7856917b22ac45f581b308a2139c00385c90016303a061c02f00a204e4396872b0e622fdc1af855303722fe42db85ad02ee1e6c3d187550ea220ec453851f0906030c0038013086e044a061c72d0e561cc45fb835f0aa61cbc5fa87210b6616b42f286e90caa195c25a8be480630f241dd82f6805f02ec07f8bf90e621cac2d283cf077606bc558802f17e204f42b78c2300622714395872f0e622fd418984fb0e5a2fdc1af855303722fe439085b7079e0f340bb879d0e961e24421812b0b3a005406189b280631cac39883bb0b4a02ec07f83cf035e2ac42b7813d0e5a2fdc1af855303720f0c5e5817718ca1e6c3aa883b0a421ad435d8b9b16220d12017c72d0e561cc45fb835f0aa606e45fc87210b6e16b40178031138a2f2c0bb8c650f461f1c3a888a7178e1ba2018c02f0e561cc41dd85a5017603fc1e781af15621cb45fb872f17ea16b4081810117d600b4184803117ca123c368853e80630c4c27d835f0aa606e4397872d0e420f241dd849b0cae31940bb8675057e1e7401882fa861302ec39587310776169407f83cf035e2ac408081030e5e2fd427d802f0a261cb45fb835f0aa606e4486832906122f9432b8c6502ee19d415f879f18c21d347458831094900be39587310776169405d80ff079e06bc55883c3031a04ec5cd87a717ca3d0401747a78e561cc41dd85a5017603fc1e781af15620c244e28189179603a4003804f082a1f1c62043098e561cc41dd85a5017603fc1e781af156216cc081810117d6) (ReplayFast.packedGroup 6 0x2f542e98ba8913714e42104883957e00ba42cc7310e5e1cb456281e905aa19ec5828aff090e1adc65d485587d21a0c40887c190d6220a0eac1c703a907be435889a81cf001c074811c80632964047893e805f00bc01885cb15ed00be01885c7196200c42e585c7004e022c1dd83cd0b86098c0738b1303de27fc017872f0e56320442a8ac1156900be4ff81ef004e00c42e585c31626396407384b701160eec1e682630cfe0b3c74387c10fe2216455b8ac11d3a00ba560c7310e5e19e430d8b4a956f1cbc3958b3f0cf22cf255ac02f169e174456049ff804e00c42e585c31626022c1dd83cd04c60fb441541ef8062170c65240e78062172c1e6815707922da401380310b96170c589808b07760f3413180e707de20aa073c0270116172c1dd83cd0b86098c55b403183de172455a83cd03de17141dd8027011609842d985a50b92137c2db845b0062039c0fa8ca513fe10f433f8cc081cf16940f785b30b92137c07340318b921714398872f0e562f3c5e98bd10062333c33d85d116da07d457441ef804e07bc2e08b1301160eec1e682630f362bdc415c72f10552af6398872f15d92ad65838cb081cf1e6c0734a9f8e5a1cac1e183bb06862a7c1a048138e5e204c56948558e621cbc59d8b3d0ba22ad20f7c1ef196120ae42a8b23157a173c559448795fa173c56e41ef8b66169426f802701160f341dd825b1cb22c2c5898b070cfe0b3c2d285b7004e022c22d81570e621cbc396872b16722d0c5a48b47168a186c63f8cc303de1efc41f84211056144c243849b0cae19b46664b1398ea092c6524b0b8b66169426f8b5915ee039c583cc970972324257bc15716ed039e39780e7160d01e61e785b7079a01e406d4a9b8e621cb41e683c3047608e421a860881cf1cbc0738eb115ed255e54d8b35011e255a14bc1cb052d2c1e0738bb30ba22b6a3a9c1c70ea52bee005840e95ab03840b34abb87d218a44078869910221a2558ce5b1005226637f86c88e7b1b2439e889890db072c73948558e621cbc55d482983de1d0e00187430f7d204e2e88b828e7316fc001874310ad00c6398872b16262ce2013c72d0e560f0c1dd80270da21b3c28987390b9617246488cb115620d0455f8c9709721234414886b10aa172c64885c91962325c25c85b30b4a137c2e28ca50e5e1e6c018886d03ee07cc4098ac50c2a19ec48485be957f1cac39685370d9d2ac6395872d153f14f436747398e561cb436783cd07760f241e18eed0a7a1ce2436c72f0e5600bc5f685cf176d204e398872f17ce19ec5b740318b9600c417581f510da204c65f84bd189d21b64ac8ab70c3a039a409c4b9097e3142073c731160d00c60ab8b2680530bac0914027879a0eec0138c3b196e329401885cb0b8e0974658802916161bfc5904031996e32942f1872f0e560f341e483c30776324454f85c91cb20974776803101ce1a6416782ef189a204c64b84bb02ae1cc43cd8b7710da256430e8b06902739642f1815707860eec58f879b16ee0d1c4ac85ad0c36187440945ad92b21cc439785ad0d722b4c5cc85d5170116b6398872f0e5a2ac2073c5c90bc6055c39785b30b4a0f0c1dd84b70d2e0a841a380e709c21e6c5bb853912b22b14210843907d2203c44088690b5a2afc59186288b5b1cc439681e90c3a2c0435b8afa80630f341dd83c907862a7c2e4825d1cb232dc65285e30e5e1cac1a18eef0b5a1a64167803115aa147c73945ad8d2e0f341e183c907763bbc1a185c91dda055c3cd8b7712b22b141698c4d09b22c6464b83c307760d0c65b87310b5a169462f853f0a3e146c5c8861d16492a7e6488ca5196e1cc4397872d0e5616dc2d983cd078632c437f802f0c863274304860b086a101411c83f912b2075c5e0866f153d2ca676083e8960f2bd47588bb092b31cbc395802f12b22c1c2e98bc0964f001c14e83cd079207e40ecc1d90016088a585c5c702ae1144585842090db2adc398872b10da204c21c83e1166e186c599486d988a12ec63d481383de1efc3e0883f0fe2204c43683e50c52173c2e98e6e956f1cc43978ab6964717442e98b34957f1cb43958ac1157e1adc55c4abb96962aec2ea8b32963f14e424c40e7833a039a56bc19d02452b560ab819d000e059c070811c959710e456a4ab7968a2adc2e88b4280eb27fc398872b171218745c5402982ae0f3c2db85ad0b4a0f341dd84510842107405880b50a7e06bc26b800707e601d40144ac387d22036001880d112e1cda016c7310e5e1cac5918b2d16522c9c58e867b0c36333a013c1570b6616942e285c10b8630ec22b8421158614e401684df15ae2ddc0b18027163d2b0e398872b08ae18fc1228157083a0f341dd83c90b8a0f0c7768cb71cb21cb41a38ac3053e0a8416781ef000e1f043f888590b7e178464e860b086a076c11c4ac387860eec1a385c119620f341e485c51dda3bbc17c851f05aa2b0a564ce950919009e0ab83cf0b6e0f3408e8007015e003c01380de958b1cc43978ac516ea2d942e88b66958717140ab87310e5e2d7c5b085d116ee2b0a562c7310e5e2b2456585cf15892d662e1879a96a33a3c0f64b2199620f341dd83c907863bb47aa8eee805b32c41e683bb07920f0c0168eec81cf055c003829d01ce046a58fcc9119620f341dd83c907863bb4398872f0b66169462684e705fe))) (q (q (ReplayFast.packedGroup 6 0x1b442ac8b5896fb1a742ee4b7b8942198a5bbc2d51ca5197e34e865e856b0ad45234b758546078a5b9c2d5166f07b40fd8b3696e31f043de4b37966e078a5b7c11b0a06137a58cc4bd16312db625c83e696d73c243854b69850a07825b3c0111cc52d9625b83e881131f6c39f4085811200140424b619cce07425afc6d50da20e5c3954b5b8dae1b3c1b386fa96b30db437d4b5786361aba180c3d916a6074217ec301076a0bf25a7c2451ca92d2e16b886c969308140f64b47895a125a5a2c47d0a0a1012297c5250a5e16ea5a1c6d50df60ecc38f4b3d90c6213a59dc7ab16212ce639a83d8966f0a8c7294b35876e0f1417d4b279d820f9a591c6430bb52c8616b8adc963f126c2454b1985b204423b4c76910112c4e189862a962307f40e84b0b85b23952583cf0502212c163d483b095ff1f0443948819102221257ec7a90fdd08b611683e695f714043574af78a261232576c12d15d3002c01d4add8552394a569c1fd032d2b1634185d503d92b061fc83e6957f07ec0f04abd87fe339a55bc69d0cc12ad644085be953f0f9c54dcea9091129a63c0873e94b31d14526c7dd1ca5292e0ce80ac948f0cd414f4a31866e28c2161c2c31dcd28c619e83d0943f143c07d49fb858e07924e2c395036501ae05c806a93670a8c338496187f60f9a4afc4b9097a35c24acc20703a124fe2448e891ca524ae17582a0915b214443f8682913712842444897825a03da44ac8491165223e0bd808691070cfc14f48819d36122243dcea3091116de02485b690f3191c438884290e71a1424686fd0a261b5a03ac05100e921be2358a468f8f06ec3e3474d83721d32435c1b91dad05de0dc817690cb014444d485d89ee292a425c00b138920fe392892a907b1c9c51847ff863a3bd2384c7230e111c2e391870a8e0b1c8c38247078e461c1a351c7270d451b8e39286e283a3071c0e841d3838e074a065c1bd0195031e0de80c6825706ec09541278376049a094c1bb02511b9639286e48dd31c9437446e18e4a1b82373c7250dcd191e39486468f9b1ffc3e647f1909620f23d4c84b0f51000e3f880028fbf1fc43ef47858fe21e123b4c7f10ed11d863f887608f3320fc3cc4783907e1e0a3b3c83f0ecd1d7e41f875e904321cc410481990e620623e4c8730f9120de44788368fd3223c3f4483b915a20ea42dc86b10f51e5e435879690af2204432476591021d92426c89710b91d6644b8758908f225443c4845912a216a2dfc8570b7d1676426859c9087211c2ce4841908a16723fdc8430b391fe6420859c87631fec1d847478ff20ec2001c74700051cde39b8002833306dc0cc40c9837a032242cc1cb1ce90a560e5829483db07240f641eb839207aa0cdc1b703350f262f183c88e571cac4fd472d8e5a257a415c1c5143d204e0e289608ef306f43bc47fd801a21ba3f9c5051e391f3e0e08f228f8b06fc790479b8e5a3bc2398c31d1ded1cbe0098ee881bf071406f40d9838a036206ec1c501b9036e0e280da830b07040c241b3837e06ca0d7c1bf035d194639886508c9f1cc4327464d8e621932325c7310c951bee39686fa8d671cbc359471f8e561c7a358c72f0d611abe39786ae8d5b1cbc35646ab8e5e1aaa0d6c1bf035906c60df81b08e3b1cac38e471b8e561c6a38cc72b0e311be639686f88def1cb437b46f58e5a1bd203ec36f00f91cf644787c48cff1b6436a462b8762167478587fc8b6f05ec0b645b38fe60ec22d6c3b10ffe1ff22d2c19d015d147e0ce8f32879f072474143cd819a02b21e4c5df1c4d0f0e0268b1084cb092c6f6425f84be0edc13243bb8bc618aa184c8ad0f9d07ce72f87ac83b307243d3415783963a2a03ac42102c602d2018c43d1d5d00be2f186ff0e7900b625f83e8804f0f341e481570062009c2e58b68804f00bc013808b02ae16dc2d283cf0b8a116c44d83c30776076418483430b4a16dc013808b079e171422d803103ea07cc2e4851f00ea00b20ecc03102ae0f341e483cf03ea001c0ec829c879f0f34018815716d501e6005821880eb01d46524031806233242e585a50b6e009c04585c508b601e449f4309805e1cb439583c307761b44367853b068101e6648843d194900c60188a69079a0eec013808b04b600c403c8b130f3620aa03cc5c1196100c61e683bb004e022c12d83c90cee00c417c80790b862c4c41583ef0cfd01e633b83bb079200c417c83cd004e022c12d802f02ae169454f88830612147c58f8539083e05bc0b6879b136601e44ac882b158a216401e8cb70cf631e460383fd079d0c2633b888300622a7c1dd83c905f21cbc184879b158a2b4c65b867b0b5a174c5c14031879a0eec013808b04b6055c2db85b300622934589882b15f6001a018c3cd0776009c045825b0062170c1f68b13105500c6441802f0cee055c2d985a500622c7c29c84e7092e32dc409811902d203bc0034813805e1e6c4ac81570a72107c398872d053a2b1433d83cf10262a6c3058ec516ad204e0ab8006879f1cbc3968bbf0d6e2ee2018c3cd0776009c045825b02ae0f3c1e18f1b068e1e6c65b803114b2001a018c82b0e5e16b440985cf0ba600c2409c5ad12b21cbc396881312ad2a6e0ed8a9a94b30f3c2db83cd01ba002406d48139026174435c8ae293ff1a74341493f8e622af449f85d50ba22e9a49fc7310e5e) (ReplayFast.packedGroup 6 0x21147b180111c063e344738e010c862c8c0fd81f903c21724167822f1c0e3d4432680171185239e40588451ec600447c681cb046e07840fd85dd1e8a381434e85c91c0d192e0e58e031c02192c4734083802210d411b80829183072c6ae8dfd1c0610f46988f991f3633f405c88c108e2116c2d0840c9f373d8c7c681cb1bfa35746988f99041e003401a81251c0610f41fa83e5101e21a4405884703c62cf47b7831f1f3607e42e482cf1c0e3d440968d789ea312fc7a84f9b8546072c79f8f8d048a3c4c013838d0736172470383bb1c121b4437586d90cbe38127cccf8d1ec6072c7cc8cfd001a083c01c4f9981720fec45f4f95801a3e547cbc31f03c53e5601a881318c11f9e37a86fb0b3e156438f86d68f870b6c3f387c29f270e742c781b09207126c07d48e98ab21be2473c64312052366006803491af0b040ee48bb87f21a7447f48b7817222dc45f801d117523462148be6917b23a404788d8917322f446b88d1117122f647388bd01362302473c08f11a2239a7c8c18501f13e3e37c86729f1b072c0e48dea9f170fe41ec490d87f22402476c8ed121a23a43118902921b187430d88e6920b1604366871a91db2414486861f11d93e261cd8be49f0f16245e448d1812602444684f85983a1b927c1c75910060f6a7c0c2c11efd39be2458e6f156d3dfe006821703c53df61ff83d89ef713f42734f7987f637f27bbc75900453dd60e581c90b8a37aa7b6c0b900453a460e58f63039237ac7b785c51eda3a447004f19809e3c6420e4f7388fa1942748cf63046a0efc7488f1a9ee30db478d4f6f801a083c7b44f6d839633f42f281c91bd6171470183bf0b96193420483ff0c8623f27b5c01303b93da60f0836903c53d9e7b182350c163a467b1823506da3a427b2c5cb1bf93d8e0e381cb1b993d8628086b29ebf1d844044f5d87f60f625f2c58b17c923d647a890d0cf6242a7adc21303f13d6634e8f1d0bb9134626884989eaf0fe41ed4f558a6e12627a8c3e91e173c2c0874f4f801e03727a6c3171e813d0e1ca81190b1206ca7a0c28106c60d2a65fc1bf038632fa79fc1c718d2072c6428ee3802607040e18ee29e773d1425a4f3783f60fd401e4f3389763ab2798c34302cd2cee0fe81eb16761eda791c1c50386002c01a45638c1618341b685630ded3c86239863704fe194278fc3f90bb60f9478ecec110bd3c6e3078f198c1611e4328464b88fa192a78ac11107d23c2e3c288149e1313f477dc58507a13be672f87591cb60f9c01281ed096e0494167811e9def14dc20f4ef5871e160c0b181ae8cfb396c72f83e70cfa07b25fac1c905a62fd2778c04f083d3ba63468b569dcf1a3c5ab4ed78a021ac2766c4d909293b2e19286b29d8f0c3432c86a29d77161c75d4ec5816602c42c48119072a01340d74ebb872e1a5438d4eb18516037a754c2050bba315c0f6450d89fe143408f4ea38302003c07a47c58b121f1274ec50f0d653a6629b84969703155c2ae849681bb021c040828301b9009e0138b808a5f009c2974a31804e28c23ffc0270ffd16ee0138f1487a3009c2dd434b804e0f421a4c34907660d2a74ac05106813a2e2118e838872107273accc3155939ce09e8a1c965b01043a24b2b96562cb435b8b249cdf3a6c43e4e6987b62d4e5a981d2957f176c55f85fc9ccf07ec0f14e6187121c2a72cc7810211395e250887a99a7334c1ee4d7190a22134591496b93b204044b54965939e040c4b24ce7945e2a7409d8b8494c314ec0b44a5d939229840a08a5c99a7071c4004b5183922d42667c20503d51e9e0e484bf05b21e9a666c2d31ca5169602685a49993137417c4cc3972a04ec5224cc18ed6028265fc2eb023532ee3d581d2997312841ed4cb79cf232c63ed8e5297ff238c5ff488f8092223a654c00f02f603f2652c189008a05447838110993b07247478e86959312f45644c978f560752648c0510a72107a644c43702f605a2640ca8514e604144be4a8f8d6e2a3a63fc4af092922b616b88ac98f719dc3844c79807e001a630c00d041e00ea59ec00d18c117fe59e85fe98eb075c11d4c6583e20782631c1ff03d5318610781e098bf3afc0f54c578e922182628c2cf05460a725bac1fb16e9313e0e38c20989b108c1ec48b19162191a622ca9b07d131062288bec98773b041f24c2f896e226a615c7b303a130a612581ea984701143a24c2190020f6a60ecf390ff530560e585be98230b4c436406b808201aa607c6150b7d301e3d68e5b03d92ffe4288bf7909a17725fac74303d92fce3b08814916321c445847738ee62fc63c5812a82cb05940034bed809610d420e4beb87f22f9e1ec87019e8e0f92350c27708da0d7c2a981b9114e21d437386e90c8e1a8438083b097cb18f438f4bdb86361ac2421c1bd108621043a7878b01920eac0954bd9800a036c06c828700752f560c2836b01f52f4e2b08bd186ca06125e7cbc503612f2e1b7823e97930e640d84bc78c862cf42fe4bc38a76125a5e0c80d07c92efe00981e0977b02d40578bb984fa037a5dbc69b0d052ece25c83e897530c5417d4ba39e722cba5d0c4bd09112e7e24d8513092d2e7616a81ec97370b640f64b99896e1fc624d84948fdf1fc43f74b97896e126c2484b8b8a76126255fc225157d2e2616b8296970706bc05a4b8186d209e41e84b598dae)) (q (ReplayFast.packedGroup 6 0x125a472c5df109d23560048e628477214c4348a9083330dec1988afd0331020675c882480ab08a40e8400198f2144c11d8001082223940408439037e070c75684b7097604740058054810310e40e281bf0382070c01f8ead096e12ec46a8081023a307a46ac3df0b6a06fc2dc81c3023a307c004840718060fec46a405587be16d42dc840718060fec02a48e5991a0004208804711ca23f255fc3c7037e0ee40e1811b19920472000c03f00b60002510c2bd03c525361948294800300fc20e8423000223f45f6894d1872011462e8c9b0a7a32d42f0884f1cda0f641fc85c31919253647e803f038207144a6807f044a2fb401f841d084600046508c9b0bbe2f1a4a6c00f11f9235602a88d4920312dc08e48fd984e010461c48fb89760b4c0ab405b838a06fc0574055838a070402d894d00aa288247bc1c5037e23ce22880ae91cf3afc0e8423b91ce30e40e281c107820f2c01f8c950a7231740218c2711ee23cc11d843511aa0202479c1c5037e0704479808491ef00fc29c8c5d0086309c0e281c1037e004404088f3882202ba473c04518ba14e464a48e5838a070401f88df801e02023a8c1bf03861d4246ac00f184d2346093878b198d233e1af86e4918f16d42d388c38b9223062e584e68113022414b4079878e0f2c009807880b707140e0805900b6249a45fc3ff07f230323f4c3350da11f4e1ff869d07b603342ee47d180223b423e1c2bb10611cf61fd87a68e07146c246469f84ae0d02120c035007611fc415423d847a0efc120464d862a078a274c43d0f71139618984fb025230c406443cd89d21684272431189fe137a181c08f070a066a16dc31704f607c411042c386261a8a0d5c2db054206ac1c781b109a60b0a16dc3951e8606c4161c5830931093e28d848a849b08d4118834a845f08bc119834a80733e342e5803884931224104cea107b5077e1b6872c819b201c42f406f9eda3572023c04f08a2107201ccf8d1ec6077c006820f008e17145b48f730ca2120401c404783963d8c7c681df041e01bc6fe8047019a095c0fc85c50b920b3c1cb82f10716380c70388ed1af210e425f802d10aa204434e87c11c0a1a1437f8e090dd61b42066c0471ec6077c7c68b3d0462003410781e31ede072c00a806f038e07242de83111dde3d6c2e2830305860c7c1908e030b92381401a8c611c0e1a7405483f512162ffc47b88c911b61914104838102021f0a023cf631f1a077c107800d00de092402383b7078a094c06881f9006a172409682fa808f3d8c7c681df041e003403780cd04ae07840fc823f072a011c1e642499ec63e347b781de819b3d8c7c681df041e003403781cb1dde2cf411f80cd1f2e00d20efc1cb19fa0b6c1248f7500de093c0ef804f17da107421686511d6209fc05841df839633f416d82491eea380c7c6806f0c9a093c0e58cfd05b609247ba806f1f1a3d8c79f825704a6093434f834b046a077c1b68f188d3f3e340378257049a094c12781cb19fa0b6c124804f17da1074204842d11fa237c06f85d1117e23fc00b8327118d093e204824e849b3a44126464d809e23b405a839d0b1e0372127c1cb1eea380c700864319fa0b6c124806f11fa193413f828b009e02c2124c1cb0492380421c8f751c0637f41f2880b108a093c7c681cb1ec62c8c32181fb0bae1724703869d1c0a099e16581e2849f3d8c0e5801111a234c2124c43903963dd47018cfd1f1a01bc0458dfd190e320c7b181c90b7a0924320847305b60f94405880f108a21a43148625070e19442eb826704160a1412781e10fa617240088e071a621a7c3818be7084e109442442db83963de2124c1cb19fa37f41fe8f630872072c6fe83e510163d9c3ab82db0026092216dc1cb1eea380c67e806f01163e340e4840911fa23fc32285d111be0094126831306ea095c472861d049e24043e88397073a1fa447988d502020b6a124c1cb1bfa10e41f2880b108a3d8c7ba8e031f1a01bc79f869b081217742eb81fb03c2078c11883210696095c47281f90c3a092448043119ec6072c12681e103c608c418a8eee849b3e347b181cb0416083477742498b160e5c06ec5c90e3d036622b841c80df3e342e2806e814b1d5c011407789761222037c1cb1aba37f47c68f631c0610f4052806f07f201dc4158b3d01b101de23f847511f501be1fc8f631f1a004405b81cb1aba380c21e800107ca202c4078757108a218c3b680a1049209340378237167a078467e81fb004501be0e58e011ec600447018c871906071c0e485bd0c862c8c55f85d703f6108c18881e1044a08bc03b806f0bf6193446788fd06be11fc66380dd0e7a005410448bd88ea192e2bf845a814b072c7c68f63118200440528cfd041e07840e58d5d1bfa380c21e8f8d014a33f47b188c10022083c01c83f507ca203c43485bd046e08bc700864d0c96190c54888c308e2091422d858d1179029646081cb1bfa239c1fe824503963574701843d1ec600042de83e51016203c3ab876d10d202943148c65046e190c7004c659ec600447c68c651ec600440f08187039607ec0128125023635e40c487551b55239e46081cb1aba37f4701843d1ec60ff41f2880b108a239c6bc8f5103f62c8c2ed8e010c8208dc21a860c9ea33d8c0088f8d039607e40f082e305e208cc1178eee91cf072c1fe83e51016) (ReplayFast.packedGroup 6 0x6fc0da81c1112a094409d8351126a17cc2c9859b0b2e13dc27984fb15462a9455586df0d120bdc41b8be50dba16b25f2c5b5037e0c3c1858a5714e219a476548378b6a0f1c0df88b511521c2433b86af0caa199441b46898b6a0f1c34486b08dbf06fc0e0837706fa29e434582f68be706fc128813b038a24d444a80c5036a07041e085af0dbe17cc1d0830706260c2c53c8aab14e23bbc554846d0d160bdc52286770d1e2a942b98709116621245958b8f8cce1bea522c5b5078e1ac2345c5b5078e1a2c35845f384a204ec0df81c10be60de41bb837d14d629e444982f694870f2c1dc825c9127169c1dc863b10731a4c38f45f384a204ec0e281bf126a17cc36ec2770db920de3728aac8be706d4128813b0dbe0d44663878b112a17cc095470d82f22ce2383c01902551b7e0df87290dbb3bbc55445f384a206fc09d8895038a24d400c8a97065700542da85b9081d09460e083c10b5e070c1958a450df60944184c6670cca03e2128c5af078207041958a450df606fc4ed837b112a16e41e58a430ca629042f98251069e0d344fb8a05061217444f7430987820f2c63a425183820714494827709f60c4c3938655037e276c2d381b5077216b42d9889306120b0c33b871f04a2023c0488a0117ca28ca128c6130382094431d8a008cff005420645f383820cac52285af078213d636b86f8865706fc0e089db06f622541a9832b14860c4c27d867f09e914660c6812689eb1c940e081c5125206fc4ed80c50b4e06d42dc83cb0772332c27a871b05ee15ec3298a4104ee190c5b544f58cee031466587250382071449485b5037e06d42dc85af0796194c520864304ee17442f985ad13de27dc45a88930e0e1a8c27a8ec705ee195451b8a050e6212d4150869509310cae1a987250db206fc0e089db06f607144948895018a16d41e381b50b720f2c19586d305ee332c32986b10d66290433b86550c8609dc38388af116a3ce42d686e50616152c50283a58cd228da195c6d90b4e0ee419586d50e350cae0df81c113b622540e1868b0d12282c0908101189103162d381bf03820ee40e186b50e1a1c6c195868b0d12048406283a5112a146409d8a3b1416041c6244519837e070c0908a79154a041462443a5837e070c2d783c10d6a1be40e281b5038216e41e58a8712962e5450b89a7171e2d74392855306be13cc2ba83070702194c5c8827708da18aa062c6b50b4e0ee438d86770e3a16bc1e086f9037e06d40e185170a3614641d28f2b0fd21c94062813d1e92320454284f30983210441b84c0818b1c940df81c3024207140da81c113a224945038a1502020c1c1c084f30982314c41c88350dbe1e442d987f9018a04a21d2c1bf03821b72195c70d0b5e0f0435a86f9037e070419583a50dbb051c0a086bb13c10e9635a85a707721c6c33b871d038a070450d83a50dba3d2409e892508da118c50c863314211b7679584fb062616bc1e086b50df21fa439285190a2e07140da81c10b720f2c42488910ca61a8c36e862b1e9a04f4492827714313d360e281bf125e09dc54443a58b5e0f0435a86f90fd23cac2d383b90e3a184c38d86771e9a0e9250dc1bf03822a2c09e8a1a8fd306fc0e087e89e9b07140e08f49027a0e1449289fd08da18d450c4f49838a06fc497846d08c62a243198a809e5706fc0e081c312ce04f44be43a587460e841d285190a2e06fc0da81c10b720f2c27d8849112221d432986a30db6191c544813d14310cae35a85a707721c3438e86130e3619dc2d783c10df207140df81b50b720f2c0e186531e9a0cac543894b172a269c5c98b910e4a0d7c18984fb04ee11b479587910b5a062c093432b838a06fc0da832b065a225409d8aab155a24d47a48aa89e9b07140da81c10386285c5228a43125225b4520832b065a3d26392831309f609dc23685ad1e57224c43b86a30db6191a784ca4302762aaa595c13b0aa62ab244ac1bf0382070c4c2813b12d91c362d783c10d6a1be40e281bf038216e41e582f71da239cc4a58b2b0e1a09dc78c470d8382285c2d783c10d6a1be45ca855306be06fc543857b07121c8c0da85b9079622542d688b50e1a19dc7848f198ca62e42784c1b50386269c0e2894b0b6a0f1c236862b09f61ac45c94895837e2a1c2bd83890386269c0e2894b0e4616d41e381b5060e0c4c1858b5d17262d547778b9108da1ac464386770d1e2e343868b8f09da2252777c5b90796194a595c5af07821ad437c81bf03820bdc7688e73142e2e541af8a870af60e240e2894b0e4616e41e586130c9e2e4430e827708da2cac0e189a7038a252c0df8a87036a0f2c1dc825d04c2022c5828b5d03e22b4400b830f01921d3c3a34b0582020c1c582819a9da306fc0e086c10d7239d2739c1bf03821adc3f4ce7315190a6e19a87e906da0a6a75fc31505fd3ae6618881507c903761cd863b01ba098a758c333053d3a860dd81b70976042a116c3f9045913d627a86570d453a462ad8184999304642c481ae990f0c8433486b298cb0a0c06f4c61808a000a618c1c9000517b62f68662983f0624084482b905611d4240863e87c73d241f14c0d883e11bc2104c038dd61b525ffc3ff040e25642ed8be7909a1eb2317c62f178f11cc3284b69800a3caa57ec5a10b46103c1f94a91871607947a681e291fb11bc5c084991e12)))) (q (q (q (ReplayFast.packedGroup 6 0x7044f7813b14ad224652288798b720f2c435c5c10ca1219e2d383b90d0e1c6a386c6530e1a2e4a420c653037e070473a472d9cfa07b2386c1bf03823c22382c653037e07045ae8a73027a281a372c1bf03860472369c04b083d1a8636b86938b4e0ee42e485c50e3d194e0df81c102d63172327c457084118ee1e583b91d09189e13b86468be709dc23688788bcf13ec58945198542126417588c6887f1bfc3424303809610d420f42c3853e1cb424b40b3837e07040b580b318b909464338626818b031435d86b9155d03165478a86816716d41e381c5037e06d40e083c10b5e070c06282510586051c0a0896312423bbc4ee872908da0c0c21f861301660bdc36b837d0df21c2c4f088af115615141a98f390ff21b9427d86550d66277a059c43f038209441618147037e050477789dd029202ca27acbf1108102ce0e081c5037e248479f85b5078e170c2e285c10c7618e435889cb0166275c4ef8093188630f461a85cf0ba219f439b443f837e070412882c3028e050477789dd0386258c2d383b9087e1c7c3488693024227644e7810511a110fe0e082510586051c0df81411dde277406286d70be50e7e36a871c860709441618147038206fc0a085a7077215a42b689d905ee0d640e08251058605040a381bf0ad6275c2b6863905ed0b0e0e281bf0b720f2c161892f0e1a3bbc1288f2b0606286c27d81b5037e070416189d10a8e194c21f82f70ada212445388b3018a0f042d784f50c261b5c38587050df20e7c34e86e50fd113d60df81c5058624bc1288f2b038227441818a1b09f6194c2a381b5087e0bdc2b68a89109203141e085af09ea06fc0e082f70fd21b4c28c86a0887f09447958303143613ec1898653037e070416189d1027e151c0628f3f0b4e06d41e085b90b5e0f2c1dc886b10922244453843f0c9e1c7c54486770d46195437d87e9107e179c39c443f837e0b0c31c8a810c26194c1288f2b0606286c27d81c113a2151c0da886b0b3a1e443fc881f0626071449785b50b721c1c4448a7d002a10341ef843e91131e44095486b84a206fc16185690ad62a14540870f8c721c3a3d2c1bf07d6173c53e470f8b4e0ee41acc6910e3d0c0e32981bf058609440e0870f06b20c0c2b4856d150a1a2417b4653837e0b0c2dc83cb0e52194a1acc1bf058607044e882511e5616d41e384f709e62a0c542868905ee3bbc7a687a50d621acc643868f0cca29bc53987e906b20c2c1c1886a8f4b06fc0e2892f038227442dc85af00a6018421b8a7e8e1f06fc0e2892f0b720f2c386c46d0ca7194c544430384a206fc0e082c313a2151c0da88490ff616744538ed50f2209440df81c10586274409f85471e5603142da83c7060619543594303837e071449781c113a23cfc1e085af119e2a3437d866714de0c2c1ab87070e190b0e16185af078213d418181c104a204f47778a190586031436985f3999614663218cd0860707140e08251027a24947778a1908da06fc16182f70e4614642b78f2b018a16d41e381b5078216bc309870b11661b5c37c87e90a8a212427d8a1b0d6619544578f39116606d40e085450dca21241ac84f7140619a450942c38382094409e85b907960b0c2f98a1885870704128813d1e5603142da83c7037e070c161830314361a2c3448a070242040462c870f0d610c0e09e81c10b6a16e42e185cf080a2832161c251027a070462a89fd038a24942b78f2b0b4e0f042d783b90e3e2e3c33b8a1b09f6314c2a28a1d0df6195416186910d26222450a8a070f4a041c1814c558a3209442b7813d1e56169c0e083c10b5e0f2c1dc863b0e3e19dc5c78a1b09f6314c2a28a1d0df61954161869101ba1a4c4448a150116281c3d281070335314e1288f2b09f60c4c0e281c1027a249423682770e5214642b781b5078216bc1e5862b1092174444889e50d46195437d87e913f20d6463a8a02971f070409e8f2b037e070c3458689140e048408088d198a6190c62a45198382094409e81bf07120e141c082f713fa224c503425184a216e41e585191e311b762bd8e608a33070c12889a70a322e4c27d83130dba070450b81c5129606fc54381b507820f2c13b846d11a2064c1ab835b02e62d545878c6d002e31d456848d18386269c0e2894b037e2a1c0c7818b070a0e042728b2516ba1de600a801705b62b420c9c19308da09dc31583b102ea1ddc3c787790312049a0c9c27703251f1e13b84fb06260d7c3e381938326063446847c786be154c236827709f60c4c315818b0f8d146636e82510386269c0e081c5129606fc54380c50b6a2e3c28c830f060e0c2c5688b5d16aa3bbc3458b9105ee11b42bd8ecb0386269c0e08a17037e2a1c0da86550cd2199c5c68cc30a9a13dc7c246dd84a206fc0e085b907961ca43918b9105ee17ce316864e8a3309446408b8f0be6070c4d381c1142e07144a581bf150e03142da83c7036a0ec4597878f1e721464568801710ba2e3436e86b28a3309446408b8f0be607144a580c51dde14642368b90990306fc54381c107120e0417b868b16b92e3e0e08251142e06fc54383c10b5e0d5c1af8b55171e330a28cc1c3134e070450b81bf150e16d40da83b1165e1e3c79c8ecb0dba2e342a684f70a3218aa555c78f09f21c1a36ec6550cca330c2a986e48be707144a582771dde2e42128c0c5038a) (ReplayFast.packedGroup 6 0x16d41e381b50ee21ddc79c83b10dc60c4c32a86af0e19063e0df81c1010a276c0e2892907960ee4045808f1402098404281c1037e276c0e28929012228cc0478a010ca605e417b813b018a285c05985e50c2618dc36e88b1116505e60e081bf010a276c0e289290b4e0ee40bc8a33031e023c500863d14861a8438e418f810a07040bc8a331082031c2a58a37037e194c2a78ce70b22285c1a98725018a276c1bd81c312da071449481b5160a282c345870d06261d1c1d8874f0f5203240cd80150032040c5148a3b07d61fca0bcc1c1010a2104063854b146e06fc329854f19ce164450b83530e4a03144ed837b038625b40e28929036a02445828a0b0d161c3418987470e9e20840648015003228a43f983df0881031e42080c702771ad42d383b9037e07043298841010a285c35c871b05ed031e0e08085142e0d4c39280c5037e276c1bd81c312da194c05985e50b6a0f1c0da86e7113a229c45488ab0b5a0c1c189830b14161c34502868b05ee15ec38488490cee13dc1d286ae818b07040428a17038a24a432983cb08da118c459862f146502fe17b86330e39021632980b30bca06fc05f8895027603140bc80c707420cb436f870d09f602144208b2b107e228c3c5812b0ca602fc09d81bf038a24d444a80c502f2031c1bc8a6b06ee063c53c40858ca602fc44a813b018a05e406386df0e1a06fc0e0837914d60ddc53c81c5126a0d4405985e5010a22cc236819314ba181c54e80610aa20b6c43a881b08550b6e0e281bf126a11b41e583b90c4e17443098a5703e209720c9c46d00be08ac3e587770196063e00a801705b6295a042c1bf038a24d40e086010c062a740428061184d05e60e281bf0ca602fc09d893501660704394872511662ab43008603153a02140308bfa818b07140df8653017e04ec49a80b30b4e07041dc826f04da09dc52e8a6b1166180c0628635073d03160e281bf0ca602fc09d893504ee22cc05981c104de29743028a9d0c062cac42083510bca031441f88a70e9605e2063c1bf0ca602fc09d8351112a06d40e083c10b5e031c2c9859709e613dc27d8aa515461c343448be505ee16b441b86b51da2199437b40c7837e194c05f813b112a02cc2f281c1018e0c1c189830b14f21c34538868b05ee05d44208b2b1da220fc44e88ab031e15cc552868f1489063e3848677148905d61e085af0cce05ce36b86f6818f07140df8653017e04ec49a8351112a16d40da85b907621e3c5558a97161a04aa05fc653016607140df81b503820f2c0e18a87134e252c0b986690e9a1c3439384fb017e300c50382f70712064c5c880c70c5e2e1a063c1b50ca606fc54381c51296070c4d3874d0e1a1c9c27d866902e6070405980bf1806281c17b838903262e442bd859b0bca118c04880c704de2c3c30188410aa6212445386e8818f1d1c315874f02ea031a05fc1c3134e1d3438684fb0e4e19a40b981c5129606fc5438653036a02fc5c8827708da064c0c7818b070a0e042728b250ef21c1205fc1bf150e194c0e085b9079602fc1c4838505ee2c941abc6350ca102fe3a6870d0e4e19a42cd8173038a252c05985e5036a07042dc83cb0ca202fc2d6835711522c3c02f8c2d010a1804420879f8aa61ba205fc1c3134e1d3438684fb0e4e166c0b981c5129606fc5438653016617940da81c104de09b45878b25017e181431a8841170a0bdc2a986e908d215ec60e474d8b6a0f1c3598653190219a42cd8173038a252c0e189a7037e2a1c05985e5036a07046018a0705ee1c8c4488b9104ee064c2d6859709ee22a45c686e90cca2e52334c59b02e607144a581c3134e06fc5438653016617940da81c1075a0c1c189830b0e0a1c345aa868b05ee15ec3cf86670cd221045c6855309ee1ba43a688a700be01844248b0f19ce11b43028b908f3f070c4d383130e1a0c1c38285b51dd1166e0e189a70b6a19542cd830706261c14774870c8b3707144a587a1161e09bc0b981c3134e194c0da879f0b36165c27d87f50e1a1d2c64083b08f3f07144a587a1161e017c13781c3134e16d42dc886f16fe1e7c2cc8b0d18d91e7e0e2894b0386269c3d08b0f00be09bc32a8173037e2a1c32985b5036a1fd4450879f0e96005c3c58ad1024e3b2c0c5870d0e4e0ec23d0c65506af02fc4208553038a252c05985e50f8e2e443028b8508d201841ab81c5129602cc05f88410f8e2e443028b8502e61e840bc47c78e4a07144a581c3134e06fc54386530b6a0f1c0da87c70d661c3205fc173038a252c05986030c0e2e445c280610aa220643d080be903307144a5846d016617941abc819085505ce32980b3074e0ea41ad817306ae0d7c5878b55172a180c5c88a1d038a252c23681c3134e16d463684f709f62e34643870c943b2c3c5aa81c51296070c4d383c70796005400b8f0f15a1285637484691839284e0e081c51252285c32980b304de09dc4fb86031165281e2d383b90e371c742e0871a91a31804739481788d2018440b87fa90cf194c50380b3180619542f281bf0382070c43382f7061206fc0e089d1071215bc2da83c70fd239cc2a288d10dc1281e0598c030caa194c2f285b5078e06fc0e08141028e219c17b86c10ada0df446389e106a61b8c468c89d1156233e38486770d61231e0e181c1061122ce0df81c1148204ec55448af837e)) (q (ReplayFast.packedGroup 6 0x32e0e281c1124a16d42dc826f00c6032c0bac0150032103c50640c982f217940e086050c0227e437387e8818f021432980dd027a07040e28925017a3cac1898727016606fc2348463141e284430289f5018e09bc17b838902ea05ca05fc0b30ca6021409e8179038a0704492856f017a3cac18984fb0e4e169c0df81b5077203242348463141e284430087e903161ad435b80be831704f40e081c5124a06d4795856f02f203242348a0f0c021fa430289f9002e09cc2f281730dce062c451878b025105e60e085450a861fa43008a0e8193005c13980c18182167412180c882e707140e089250bca06d42cc8469141e181430089f90fd216b445486e681bb02f432980851e560c4c27d80b3038a06fc0e0892f13a2151c06e8a51002e05e40b9846908da29fc544860514ba0d6c02f88a082f306fc06e8a51038a24bc05e80850ca602cc2d383b902f211a42368f4914fe2a2438e86010da905e679581bf038a24bc00b81c113a2151c18984fb0e4e06d4444859d0ad62a042e880c7151103760df81c5125e194c05981c10b720f2c06e8f4d04de09b452e8a650c0a29fc234835702e5037604281bf038227442a381c5125e02f43298f2b06261c9c05985e5036a037417b817502e611a4236846314fe2a2454086050c023c8452e87e914ca0d6c3738387174505ce3298085037e070417b81750ada27442a380bd1e5613ec39380b30bca06d41e085af1092229c41f81730fd105d61e085af0d6a1bdc739413b803211ac27a40dd810a06fc0e089d10a8e02f43298f2b062613ec39380b301ba06fc0e2892f0b6a06d42dc83cb02762a2432880c70c263d2431a8a810ff21674532881f0f22222404984430e0e00541ef840d14f904ee2f285a7078e06d41e583b908da17cc2ce861311121c7c00a85c9044103760df8653010a3cac05e80b30bca169c1dc85950ad615a45408a85018e2a241ac81bf038a24bc18984fb0b6a16e430987a50c4e21d443b8aab111219fc53e40c78b720f2c3198650817b021432985b5078e06fc05e813d02822a2c35980850ca602f409e81bf02822a2c2a380b30bca07042dc83cb0caa300c50388c705ee1fa42b68e7306be1ba444e88ab018e0e8c7a6870b0c261942063c655017a194c0428141027a06fc54588c70fd20d7c2a380b30bca1ba444e88ab0382300c50382f71ce615b42da83c7018e0e8446740c78caa02f43298085028204f40df8a8b118e1fa41af85470166179437488a90382300c50382f70e46031c0da85ad01ba0e0c38240dd8e4606fc2da83c7036a0f2c1dc85ad070e299435881f10b820972063c0850ca602f409e81bf02822a2c0e1897d038a24bc05981c114a2005c0638c03140e231c17b8e731e463062063c653010a02f40a081bf027a031c54540bd810a194c05e8867018f0f1c2da86b2818b1dcc06440bd837e070450d814713bd021632985b5078e07140e08085142e24a40628277116602f438688790d6102f60598085018a194c0e08a17038a24a413b88b3017a09cc4f7826d14020eac0df89db038625b41e383b909f6031c09480ff0202040c5058a3b03e21a5c17f40c7810a0314509884103820714494826f13ee02cc3298a1704ee22cc3028a2f0a9e0ea42f287891e7204ec37340c1831206445bc8128817b07040e2892904e627bc1368a0104de27dc1e385b90796005406080bd04460884328823704b2306a062c1bf038202144ed81c312da07144948a170ca6031c062808b0312023c0488a011466063406e83a7069a28140ba870d09f6049c05981c1010a031c062808b037e276c0e28929011e28040488a33031a285c06e834d140a05d43868653069e27dc30188b305ee063c0c8837b0f0e22ac0c985d1115d03760df81c10ca6021406380c50116276c0e28929011e28040488a33031a0bdc391818f0322062450b837b038625b42da83c7036a03740cd870d02f216cc66388ab0f161c24094867709ee1abc3328a36833713ec18987f6831b0f2c1dc863d04c103760c781c1010a06fc4ed81c5125203140478a010ca6064404580c7142e0dec0e1896d0b4e06d41e5801713de06343868727062616cc455819301ba0bda0c9c1c107960ee4384870b0cf6184c50581f104c5063e0e08085037e276c3298a1702863cfc0c740c58382021450b8653037e276c0a18f3f018a063e35a8a0705ee1afc39c40c583860704042896d038a24a40628019065628a20c6c1c3038216d41848eca818b031c06281c1010a285c0df89db06f6071449480b30b6a0f1c0da80c90eee06340c7870d0d5e05e44a18c03140a2ff41a683b0831f07040e28085125203140df89db038625b42da85a7078e0ee427280ff0202040c5058a3b05f60bfc28c84e2831b07040e2808512520314064876f11561ddc50b81bf13b60dec0e1896d0ca619dc0c7870d09ca0404081818d141628ec384869505ed063e06381c1010a285c0df89db06f606d40bc818f07620d34502868702e9063e0e08653037e1c8c34382f682f3070c0e0808512da0c1c1858a0b140a1a2c0ba40c7818a07040428a170ca606fc4ed814306f607144948841018e16442a7813b02f20bdc0c7819b01921dbc0c988ab18f5066e0e181c112da07144948f3f00322ce20c9c13b0382021450b884106a61c940df89db06f6070c4b680b30bca) (ReplayFast.packedGroup 6 0x173e0f983e48b673a24244418387f639a2043c183010d16b640a83e6885f0e2c1a54357885e0d5a2cec44d099e2bf21bbc3771ab9166e10387d28b3310846068efa8b2f20241ed45958386070407a459383a632c43d845918baa198228ac4230a2915ce176829c8adb0bac14e456b9aca15462f18d6a8a8f162c22d45458aaa157420f451d83fe146616c81ed16e227fa28bc4c90952125228ac5130da513ee00780fa89eb125c2be84e689e71d8443044e58096111c217841c89c71d5c40583e688d304d407d444397da0c0c21c85131d5911061f4843388722bdc210440d87f20fae38083da87573d1c1f343a987f205021d3c5371dee0e9647e842087470aa466643a18cb617721cfcab107b50e1e1cf838707ba202440287b510b617b40ea43878bde17ac0ea83870cc50e7e0e38e791606334c42d87b50cc617dc0ea438998622c0a1c3c85b0f610e0e1fc8c20870307fc1fc8e6886ef0aa46b3435b88460f721acc32f0a36055a1abc43307a10d4629f8084869f012c29b8ef7060610cc5ad432d8a260cae211841e8627128424488251046397c73683dd1d160fa2184c1bb0bcd0c1e0e58cb685ef012c46f423b8bbe08ea16dc1cb11590b0e0de85f284e7072c797426f838e39da136c5df1ae102f613780bc84c7072c6304259841e3e52121c1c70e89087e18b864c82ef1c940bb421d88da189a0f8c21f078a08720ebc04f11e5066e007888e8107012c04141938aa620fa059c391016506461ca8cc8831f141c643418d809e23da0c5c3271d3905e62808ee682eb0e4448241738cfa17720a0c4a1027f2db425c8a9a82770ffc1ed412b825a2c6c3e2811a825312fc1f340dd90d21eea065c2ef053903262ac86f6818f09e412d40c1851218ba05fc011046e0782059c6cd0b021c72042c1bf0382194c06082f7010a02fc0a38141018e02cc2b589d70ad21c3c4ec40c78d6a281a059c653010a02fc0a08147037e070405980c105ee0ddc4e783791126272a05ec063045502ce0df81c10ca6030417b80bd010a02fc0a081c3028e258c27d81c512421c9c05985e50b6a169c2dc83b9019221dc0658a5d069e09bc06385990a8a150c4f089d50c02277432385cf0c26274c38f85c70809031e45485e5037e06d40e0859d0dce031c4f040cb838207140df8921036a032c2ce846908da275430289dc819706fc0e080dc819302f43298085017e05040df81c30382051c4b18313038a248439380b3036a032c52e80c901bb15142a189e10c0e2752064c653038206fc04280bf028e06d405e87270282071449081c312c60c4c0658a5d01820bdc27d80b30bca169c1e383cb077203244f080c70c06277413b85f30ba218ac30989c7069a1c7c4e681d70b92086a065c34f04de16b2064c0bd0ca6021405f8141037e070c0e0814712c60c4c27d81c512421c9c05985e5036a0d4c37385ad114e09dc137884913ba2974234860513a9030605e8653010a02fc0a081bf038607040a38963062613ec0e289210e4e02cc2f281b50d8215b41be80c113c215141a986e7114e22a442485ad08d211b413789d513ba181452e40c1817e0df4042856d0d8202f43298141037e070c0e0814712c60c4c0e289210e4e02cc2da81b50b7203042a189d50c02181c4ee8a5d04ee0d3c2d685cf116a274c38587090c3619e420289d707d62762060c0b30ca6021405f8141028e031c1be856d0d8202f40df81c30382258c27d81490e4e06d406089d30ff222ac41d870b0e1219dc33c89d90192120c28e40c9837e070479f85b50b4e137c1f589d70c421ce2063c1c1038a06fc490846908da275430089dc818302fc1be80850ada1b0437e80bd0ca605040df81c30382051c4b1831309f6071449087270b6a169c1e381b507820ee400c846b0ff2167445587910e1204a433b867b0cf203fc4e789d909c60bec36b82c2817f02f439380850ca602cc0e281bf036a070479584fb062602fc60180c1027a151c4978a0705ee15b409d8085037e070432980b3017e300c060813d140e0bdc2b681c5125e151c05e8f2b09f61c9c2f281b5102e021432980c1027e3cfc59c40c18ca602147958f3f038a06fc0e0892513a205140608019018e150c59c40c7810a194c0df81c113a23cfc0e289251e5603040a287450032005c05980bf1806281c17b856f017a179442f84fb0e4e3cfc0da85db181e17ca060c1bf0382194c05980bf1806281c17b808513a215bc0e289250caa02f4795831309f61c9c2f281b5018e032450c80c1075209bc4fa86050c06283c50a87e8818307040da8f2b038a24940df89d10ade032450c8389018211a40b988d1141d032613b846d0181031e32980b3017e300c04285170a2a1f8466240bf810a194c06e813d1e56031c0598653010a037409e81c1038a249405f8a1908da09dc0a280bd1e560c4c27d85e51e7e06fc064808b0312023c048812913fa28443c6818d10e20bdc32386150e7103260e281c1124a11b413b87a2818f07140e089250b6a16e40ba40bf838a0704042865301ba04f4492856f017a3cac18984fb0e4e02cc2d381bf036a0ee40bc80bf13ca031c2ce884904861e44453812b13ea09bc0658a0f0c0203243f489f90d6a1adc31582f7070a1c7431a89fc825705e40e08f2b062613ec2f283c70796180c3f4883d1406075c09580150445))) (q (q (ReplayFast.packedGroup 6 0x72c16988671c2628546ec8a971ad2011439b8e5b1d0e170c7154a97809e3aca50ac1cb0e3a07fc3df8bf50f8a00fc7388d3c8f431e8407d47af83fe275a0a1c5c702851d2e6a888771ba9050e6f681431b9e170437e80431a6600440a3868f11ed1bf64588bf5054607ec10281e3001a33fa139c5df1ac5050e2e38142829301146ab41439bda072c16982730e3a07fc3df87b717ea1e0c74d87c50f56050c0a48109091634cc0e9812509360a8c27d427385a61ebc14b414785a628520a2c4bb05a6051c37e8149028a1d2a0a3c2d30976072c39f8273028e0222547c2a3024a03ea433c4bd0396219c50687dd17122a3c0a48f05104a1232547cb1902862832546c04b018522c60e588b0951700340f14a89807e3aca543c82d10120cb2542c6eb0c1d2a0e29e8c028ee73b043b94a818972376253fc125024104fe1fc813e94fb0fe45b68811102a1f6c53cc74916e524be16a81cb1d020c1c4288e5b125d16ce25c85b294e7128454f4a71876e0d022f5c2a30bd5051e3c08147022129be289841f084229ae2118a6588722faa3f4c3f90fd11bf625d86fd0919297674583dc90f33834345887894b317146f64a578ce619b4151869b1ca62b343414a5197da10d437586090c1e0a143174a4583fe373a2d9c5b3091220944168e5b0fbe24bc5bb4a4387f207fc0ec4a4185a62cda497c2a3051e24ba2d9c4b90b6639ea51dc1b7037604224d9c7850e9226ca41ac641106928de289830291bf170470946c78fb607bc14a88df0d8d28ce2f08e0c945f38542f18e0e8a3312f428c486790ce1d12362c6ff0d8928a6211860e943b161c38c4a1b9d3e122250cc6eb18061b4478d8a17876e1caa4fec66f1efe27f250ac7d1017e284e15181fb0525219e25e886694230c5c17c4a0f873a1c7a433c7831d36219a467c49b119d283625e82d703961cfc13987810fb604440a38b889133178c44c493f85ae12f449f49358bc624d243cc4bd05ae072c43c49258dd6249460147438e863a1a505c40307e5281e3758672940b0b547434a0380823482500c4bd03962d2c2df8e9b091a05243a249fd8a0e1ac24fccdf90bc637ca4fac5e31a151e964fa87a493ef387c2f18e1893eb072c3a24089839602224f7c32f1c4d2796222844d07a210c4295841e8e9b0a8c3a68670906b108c30644c3906a130a2cbc2630b2d0d4635d8b7a868b0ee42d783c1068a0d424eec5e31b0d276e250824e93b3201c09d49d7980e07424e9cbdb0ce1273e38f86ce8ba317440e849cb98fa1a8a433c8671631271e022818912861cfa43cc879060e0b6c3f7c49b1295148629087ef0661223e0228189111e1cfa4d9cb191616025400149a7860e252e34d89b292871e0408849359cf21f0421f488989422222497ce6703d924a62e18e1891ef072c74788f6924b1b3c482c3910e3d23de169830716ea07b2479c6730cda239e1908ed691bf1b6446748d7976e19c2468c32f1bb5233e1518672918f108c02348b58d3619ba414c2d31051228e0e381ff114517f621482290bf922ce42685da91630b4c52c48af81a60d2a044c2d3011122b61ff8b3881bb177c06e418183020d2a454c3d10a5e12ac24848a38e8630a2225c45908960f42450c53d060522760e38738912b14f420f48938f7e07b2448c42900823a3231ac4a11c09185630a85310a5218d2447c79702a1222625e82d7110322044ff46158842185420f4879897a2ad2196c3dd065a122a43bc2d31d0d21d62ef8df290df0cbc70a4867828a1232420c1ff16c1037632180dc907f36042e08d84907b1ca439385d88e971d2c14b483b89422ad241bc10702a120861fc864c901b2034326481f8ece1eca3d1c1890f45206e0228d28903316340d7481788722d92402c1ff11ce318a400c4a100ed1fde02180028feb00d4409803a8fd31934386880b0a2639b4626841e8fcf010400147918f2222a23e5c4291f151f1e2508f568f8b010c3a247b19be208a469743a387461ebe73e871c8f531dac04f47a58fba0a523d1c4bf02211e8609281088f1b1efc72a478b8bbe1ce23c4c53d08411e1e4008f8a8ef307f43bbcc0703a51c061fd87008ee7108c74183e48ee30fe440a88090edf0f947458f8a8e9f129c248474d8d36177238ec1ff0e391d2e58387d68e8f3b2458c4217842e235a39ac1fb17391c7616981ec8e37205441684408e1f0b540ec470d89763aac326470b9c02177c70147018e023d72384cef501691c1e1028dc28e0b0ffc10383008bfb16fc429884f100e215c3d583d90bfa174c0e845d18ba217f237ec82502ae3c140a181108dd317a42ed46e3865e1784137465392b2194c1ec46df87f61b0625086608d7f0fec1f246b78bbe385a314c3fb07d5037631480dd18c51a860ff820719f51a563cd86d48d1f3834345c5df1c1d1a2625d83e88cff12ec04080768cfb10e41f546698e6a04ea333c399035d1996210841d0a26108c75246638fce2d7a330c3db1e8e193232dc3f90f5639b442281d11f16194e2fa85da8c9b12ec1f3463d825a2c6c7c3811a8c6f108c669463580960d5c1e884450839189e210841d0afa155c29f4615889a0d5a301c00f0a0613fc07b806d006d17de18f8503026d01fe0e081c500fd17ce3af87b28bdb10742bf853e8bd707ec0e9420980ee0fec10445e7868e0a822e8c8570f5d) (ReplayFast.packedGroup 6 0x144c0a784ab0299053e3ca87d91ca5039606a8c8318b60a8c0dd81b9036e0b3c07289630956064472987dd0f3204ce0a6851309310396078836b092e3a440728191092903960dd81bd036e00543c940d5859e059462d80d505620adc0728133029e03c47488496829f06ec0dc81b5037a06dc4b18911072a06ac068834a826712ac0dd81b9036e03ac0968495092e311c25b8513021a3c1c0a640e58576319c0e38c5b037606e40db88d5186e06ac072896301d604b424a8c47096e271a072c1bb037a06dc00a80e30f2503560b28c5b00160b3c14f832901aa125424b80fd01f612dc28983651d2204b446a8c47194a30da06ac1650cae0a7c1c58c5b001606e40da81bd036e0b3c2578ca701aa126425b81790cb20d9c0728bd3150623344908133025a0d2c62380d1138e30da072c1bb037a06dc00a814f01ca1e4e489806d04e1053e00581b9036a06f40db80f5124204cc45740d5853e0ca462d84ab001606ec0dc81b70a26053c3c98f05111630dc4c380d501ea04b460f8c4681ab12a40dd81b5037a06dc1b280e5068e244c06a852e930f316c0db81b9053e0ca44458c3700162f4c07a88cd025a223c623488b80162f1232bc29f001606440d58499092a235477a8bd3025a03d20b2c00b0cae0a7c758888302ca1f8424c8497168e329c0bc86f7111619660dc81b7103a03944e689e10cb2277a40ec1bb036e3bfc4bc4657837606dc15b82bf0532329c3e6853b019232cc40e89d101e2038c24a8983131205e432b898693a306ec0dc81b712c627444f080eb0d72125475d89e2903b002c57347cd8532126424b80f102d605b40268f428957010c0228c2511aa30da215c4ab092d0596005816484e3030c604422b83fe0fe45f58f1f155e0f941f5880b0a921eac0e983551d7201742338271085620743e6822a810f012c03f83d106ae021a557cbeb0bea3c7a545c04d01ea0dbc541442f862a10ba43fc87f1cb6397c25c82d5158a2db2170c2e1143d28563af8807004a28541ed4241801604b4120477d9ca61df40844a8381ea03ec2b081848e1f12e438748dd853a0a7c0f181e505be0ba47a048db83fa317c0e9416382c606aa469c5c90b960f3233dc8d311b619ec46e4a5785ce07e2354c5450d5120a616e88290539287e158829c91630a8475f829e911b0aec01c482985be0c7c08d4821872a0a8240cc0ad103202c23f6c4810ca1159e2b381848fd70bac0fc47c9825a04723d0c28b01b51d2e14e874395220a7a38ece530fae397c09446fd8ce619b428583210d610e0e0e38382874b0e9420f46a989fa1662351c3fd178115562aa84fd0afa0f42322ca1f0ce1127e354850f023e04741ca82f8890b12841244469859e2c6a1bdcb5307b10de60e480410e850cc61258e02855b0724410819906620ab437e434d89422a1a156c5c306622fd40fd81c90e8a1efc45882a303320b4c5458a9705590cc601f8eb303310ab65a48e5519ba092c682419985a6050c0e481991162000c39f808917ea20a41a6878103fe0804101837914762aac6358b2f150e3c0c25082ac83330b4c0a1803f0332170c6e78dad191a07fc38e87af0b261efc3a482a3100e2a1c24d8ca91a66010402e82291abe0f64706845707fe108420e8cff0a6614ac216800b08d20f420ccc03f03320e8c2508665150e1d2c152c4511b9d06661698143039206646e78dad1c221c743de8e5b0fb6214414b8a2f0d160ca429e8c031c1906660a181c9155e12145e28a83160606646ce8d5114ae2b320ccc1c91606177c2f18861105a00fc169814303fe1c743d78a870b261efc3de83550936127415287830fb60a5c3d0849f0aea0dec25e8199066201043f587ed111a1f24351822b0c8a1762541c7490e3a1d2a242caaf05a6079c007800b03e212146778d2b07fe2d2402087bf1aa2201c5824485807e0b4c0a181e7039207fc38e87af0b261efc3de8e5b0e920d543c18e9b0fb6214454382970bc6177c194849f097a12145868b0f04be2a0c1258041157214f46934b0f88a2171c3c48db69507358c6a68a831acd2c362f185c71c652abe01f82d3028637546d981ff0e3a1ebc2c987bf0e920a8c4038a87093632a469c805d00820f646b283ff155e2f12583c4510f112c1646383d88a4300fc332449f8a42127c2444ad18b86373a566c0411a551486088848d06f615bc2904ab580163372557c00b1a092ab61fd870c955701446ce474b8e921d2a554c3fb03fa07624f2c05113c9180e27e860285871ca41614259878a096210bc013042d225602888948f1301443c44a8f80a2368a52bc5df0bc6374c4508dda94a3043c5478e52942b049448141438286072c410c3f910421c3440588150a2639b40018f8b065700fc1954a138b863752506c1e514260782444c28106e208fa43cc3630681219e37586ce9053072c414435996922ac409d41438286172c50a8359008a283470943599abe2aa416b84bd06b2050c5e285c51112072c43c8e1514a21bac6998a570086126c3348866955328547094889942a38444448e128f430a8c14787a0954b0ffc1038f6c9547018c0114a9d99fe00346e74a9b808a357a50ac5c9028528060078d3290cf002c67f41438286219c50a8a0102922a6a500c5c308a22a6c0218df71be634bc50085df17da37c254dca0d1bed28566f688678286)) (q (ReplayFast.packedGroup 6 0x12520dac039038e374415d81c71ba2068601c8f3f00261d2a0c0c4ff1ca105fe14380de82cb13f42af83d082c30e5408f81ac82b3047c0d7415585322ea20a7c153036104360058a8281e70dbc11c40d582b6001a069c00b01f501b624087a080cf0434623812d01e6035424d81bb037206f40db82cf001603ec15182cb057e319c6418e530fba1d9c0698913000e01b401f8c2500d2019c2118225045232641e9897f08fe013c3d0860c81a70b3c07980d50936002c07d82bf19060a8c72987dd100e0b2c63382c9062a03dc0da8395029e0d2c2c981fb007600d41fa80d305160f6461284230852183464c40d5821a311c06a82eb18de0604612821718ce071c0ac82cf000e07fc08c804f186d0466596889281ab060406a8c9302b203cc0868c47036a04b413880fb01ea1584258817f05c60bc408c8a830696084401d803507ea11fc12483d1096e068408e4119836a0434623815902fe0b8c1678c8301aa324c0aa8cab042e319c096827101ea0bc40a780f305be1f7414b8329030230941b9817d18b60cbc65981cf023205940dd8995091208a4003882719321e540b08c02839f06ec0db811d12ea12dc114887b145232620bfc2cf01aa324c0aa8c83042e319c0ac810d188e04b413882df0fba394c3df8181038e31bc0bf81df039e0be41de8317150600ec1fa88130492067448041cf98ce06ec0db82cf07660e5411c8975039e07b216fc10d188e03546498155195604b40ac88071d360f6c24483f5097200dc01d8c8b050e0c5c3ce4271821a311c1678c8301aa324c0aa8cab025a0a8c18a8e530fba3a6c24484b70972047464583950b960be210bc0f3059606d40798159042e087c0aa87fd03ca0be41c98395072e001c637818102aa05640868c47037606dc0968a8b02fe25dc61b882b0496327a10bc2bd0e8506060868c470302320c17482df02b203cc0da8217025a034c01a4217821a311c0c08c8305d20b7c0ac80f3025a06d40698217006d06060ac80f3021a311c0dd81b9036a06f413882e305e204b40698035122208440c04271821a311c096815902aa0a340bf80f311aa30dc036839505f20b1418b80f5007605ec1fa859718b501b60dd81b9036e258c03680c282ff06ec0de81b7122600d41ca8a1082ab0564079810d188e06d416782ef05ea0b941798039190604b40bf827101a7034c0aa82c9069509c601b8035042f012c79e417f836a04b40dd81b9037a30940bf82a30592394c1a587dd165a30dc068891b01e224420bfc1b5025a05fc6338c6f037606dc07d84b30962077c10d81ff007600d44b9847f102606a41e841df825a03d461281bb037a06dc1df8a8303be0a1c01b891302a63cf20efc03b006a0fd406883db186e1f9c404414f86de0d2c140814e82ff0b2c7a281e301ea0934117817985022f2a0acc01502b103ce00a80f302b3001413840f3994e035464984a102b231bc0868c47036a03cc16f82e903be05e40bf82bb056e319c1a5828700760fd415181ff1cd1077e0868c47025a03540dd81b9037a00dc488891b0a0a06162b084b482f3043462380f305de0ba416f8ca7036a05fc07d80f502aa15840bc834b030a035c143888300761bdc2828b5707a2068440e4179877e05e20bfc10d025a311a0bcc5bb053d03ce0868c4701aa04b407982a301f603d42b08179023a13f425a4179821a311c6538c83025a03cc15180f50552319c10f81b5072a05e401a821502fd05e607a81b502f205fe78b834a82f30a0c14381dc82ab3a8c45740f3821a311c1678ca719060354649812d02b231bc72987dd0faa3a6c4238489091612dc0798ab7195503ce08e82cf1906394c3eb8e5b037606e40de815501ea03dc48880f3014e30dc74385c1193d055628982cf1906394c3ea88470fb607240aa81790a3e05ec61b8c2500821cfa0bcc513194e316c28d8cb30daa1b645bd415582aa0d947754159821a311c06a8c93059e0bac17182f505e232ac653812d02b222040b2c4b902bf172c6454159836a126c07d80f706d60b341a5820f167a053e1418034821b035464982cf018600fc0868c8b029e29a451d414f8392052e2e58c6e821b3a8478288251002329c0868c67038e1cda086c00b05960562072c5c7195503560dd81b7059e035464180e50296053c623800b02be319c1548ca7095e1f8407e8495096e04343bf8795000e058628981b9036e00fc0ad814d18b5057e16780e5029e311c005815983c607ec1078c6f14761e043de81ec829f052c07280d51906002c09680fb01ea12b42578ca70552319c7598051029e0e540ac818511aa01b403881b1006a085c10a8f1082b3002c78b414f81ea03ec0dd81bd036e244c08e806d02f22a0c1b9865882970b3c06a8c8301ca06ec0db8e530fba1e640ac8cb3029e002c0dd81b9036e04b407a8979018600fc0a98c5b065e052a0acc2cf01aa320c07281bb036e12ac623812d12f204647aa40e58546035464181bb037206dc167801501ca05940ac80f112c612ac62382710232057c0b08b8b12ce25b465981df0d7625c20acc2cf01aa320c072816500162f0c07b8cb306d6002c07b8bc302f605fc0dd81b7000e05640a987cf12fa26143f086bb0dee2622255c1bb036e1df20b2c2a3037606dc096814f8efa311a072c2a301aa320c0dc81b7059e316c07280eb092e) (ReplayFast.packedGroup 6 0x71c6ec8c6b18ce07246e0869b007200ac24181cb07be12e40da8655053a15b41678d6f079a1a0c42a88ef110a3b043c18e9b0c9a0444087848d091213e422f856f0616150442487e5055506d6019802b038e375c57d86af0a0e06d20fac033038e37640e48dc1005600e419082bf1bae2bec35785070b96373c25c81b58942241a019c1c7039200cc0d0c5c91b8100ce0198038826f04dc0d0403385763cfc14f82e1053a0e2c01941a18392071c6e0803902c70aec0d04137826e00e415d801303c607d414e4137826e00e40158483038e06d42b98dd90b96058c14e856d1b9e0f344af8dd703ea35bc47086710baa126c33041b58072071c15f8dd702c7071c2e4869d1bb104de01c802b1e7e071c0e4813711e20ac415d82b71b8206d413f85cb0b92373c6ec82bd069612e40e381c91b82172c6e7803902c61fac0fd821119de0b7e1fe85dd1e3a0f9a15ec2a1076e0e3420587eb025a088a13fc0390576071c0e48dc10056120c6b788d30392071c6e0802b121212f4124c5c91bb106d601c88f10576071c0e48dc10056120c17582ed1ade376425e88d3121104de1518039053a00e415181370ae6071c0da8dd900560b3c1758d6f097a1a0c4428e9b0912126c25086711bad06d615181a0826f0a8c0e381c903423702015c1c90056071c6e08039026e0abc0d04137839200ac0e38dc100720aec0e4802b038e370400981370072072401581c71b823cfc46e41378392071c0158dc100723b74015824905fe04dc12481c9038e00ac6e08039036a3cfc15d8ee5002603d407d8365093609fc24c815d150608bc0f2427f839200ac0da84b709aa37b4138c3f91e9504de01581c9038e370401c81b504aa04dc15d8ee5001600ac0e48249038e370413f82711dd909fe0e481c7005637041b181e484e308540f142498392071c0158dc100723b740e4802b038e370401c838b1dc9077e1c7882082ab14240904033802620c47a081e4805706d4015815504fe082c16f828311b200ca0c8c581093100ce13f820b00720b7c13c87eb050a0a0c1db8f3f006608bc12683bf049200ac2e285c903f209c42e582bd053e078c204800506d619bc0ef88830d96126421581911d8a23b445c8d6486d70dac2158ef5015a0eec1e9436b91da02c41dd8e2a857b00e413882bd03b612ac4768e2b1a0a0dac71444ab800e105c215c499092e13f42c284e687770eec34e890b11fe174c47142df80720aec16f43d39ad2342445b8d3c86d71a741b543bb9a76359c45b8d0686d72324462801711c50b9621e83ea85371bd437d852505350b7e13f820b1ed50a6e2af849684ff004c4468039053a0a7c01985bb005603d2124c2170ae6063c15e8f61092905560da803302aa172410bc6b11dae141c24a415582aa06d20efc6f511d210ac37c41cf8abe1b3a0aac1c70072172c2e485c51b9e37646ea8155053e0a742b682cf03ee35bc25f81cf1aa2077c21c804f0e1210820efc039053a0b3c0e388550d3a375c338849b0819073e25f8039038e10f41f48f15102206243e08d9d087e220c6ed4155849200e40aa82e703bd05560e382490b96373c2e48dd9039e35bc25f82a30b8a375401980391e7e09c40aa8dd70d3a243c37f8ddb042e07dc0b1829b0695085e0fc88eb059e188c42a4155807217242e28271042e071c12485cb1b9e37640e78d6f097e0a8c6ea80331e7e0ae41a5816303f20b3c0aa827f1bb61bfc21f890f110a1754593427f8a6e1b5a138c71f0e56161c24c4217838e09242e48dd90072085c4714249838e073c6b785c51baa17246ec85cb1b9e00cc01580391e7e07ec0fa82a106c20924677821106963c041c8838f1bb619ec37f88cb020223e2124c4bf0072071c1fe83e7101621142ee82178d3a0afc6eb41cf8546071c2e28dd50b923764019802b00723cfc175840b0236047c1508589141e12dc26483610696058c3f587ff051223d447686431ba618345c0846f07a1058e0e385c51baa17246ec85cb1b9e091413c827f04a6092421e8d50806700e416e8a1e805700e401582dd063e0a72015c03904aa00ac2b68033039e136426b8216806700e412a802b05d60a840e784d904e2125c0ba84d70ada0d840b18f3f038e083c10880331b9e37641a58f011bb617146ea86ff121909c601c8255005603ac2b641cf8072095401581cf0ad909562818509092900ae0b181250072071c09b820f005608446b78255096e09c414e80eb092e15f4461427180723cfc0e382cf05ce0bb4087834b1bb21e0c15b8885053e27fc2dd8dd7095e03f212ac039092a172c07584af0ae60a745ab82e482c7049401c816305d60bb413882550a1203a42578b5705be172c0f182e5838e373c6ec8d6f1bae12fc34e890885bf00e41768b5705d60b3c0e384b70b960b7c0f18dcf1bb222ec6eb42df838e0fd44188dcf1ade3c2c1f342558072058c17682eb04a909c601c816305da0bac0758255892e12542be85031181058e01c8f3f038e0a7415082a306c2077c1a581f9048a009c12a827f04a6172c2e48217167a373c6a88dd51bb210f412484b7097e12646b78163024509260e385bd15760fa4321880b101e374c42388690c160eec36c8ddb0cbe1bac6eb42178072071c07584951dae0aec15f8dcf19de37646eb83fd0d3a102447f41df85420e3452b41cf81d6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1fa02dc74107820f2c3ea805300c201940c4805f0472016c00981c880b7016c771873680cb016c44a8c5c80c3016c44a8c5d00c2013c61c40618faa010c02d8ef7083a10e40308c3f031a32f400188150f7101863ca874100c212ec6464061883e144c3ea80430f25017e03081c5037e070403289d500be24ca032c1c5037e070403280631241016e3ea8741037e070402d874300a232540b4851300020bb420e844f191a12ec3c942ed996a3284042c5e30ae5016e3c68085031a016c21c830900020bdc3a083c107720d1c64682a104fe0bb425f8cac81b3013c06c42f7810a016c21c8c5d031a1bd440a82f718ee0f941fd888b1809016e027805a85ef1a4c3df808505ee2d3c02787e685ef1e341e083b9059e179a042cc5d05ee1d041e083b9068e30e40428513038d01860e281bf0382297c4e4806112591bde1fd8eb886130f041dc808506120d1a2ffc00b01ed0bde3c68329053e0a8c0428001078216bc1e582bf05ee3b8c37b823918d2309c2ff82290c1e326a3f3c1bf038a02b23bfc0850b4e06fc0e085af0efe14fa3c6c3450f191f5617b8c268f2b063461c478d87820ee41a18c85010a00042898741038a06fc65a8c5d065e071c61c804f031a323405781db087210543ee8795052e20dc13f42f7838a070417b477d8f6a102a3a8c76d08290d160df81c100a20d140b44743837e07043a1474b800620223a1c5390fa91d0603c8c4880ff003c03f46e583b61e3234fc757090d16560fe8f2903d90f8e15581ea861306fc0e087428557396c25540798dca0aac04281bf0386046c14c8079000a165200ccab3126e00644c6408f90221f044ff407985561b940df81c302360b3c08e84b70e820f2c1dc869f197e096c2da85a7000e107c21084390e96113c26f849709361f8406180790fe622fc184808f07c631da047c1c5037e08140ec89391566294c0478c3c8e970aac0df84210386047434f85a70b720fc422d469f855602140e281bf03820f041e583b9009e02b4057845704ba32fc0b4869e855707140df83cb07721b9465f82ab0dca1f9c3a885370a720ee41e0834705420b3c64687fd0fee1d2c3ff877d18011ffe7718aa918651d2e3f386e50ffa1fdc3a885370a720ee41e0834705420b3c64680010e9607140df81c303b616b413f87bf1caa07b404d809318160074489474b8ffa1fdc37287e70ea214dc29c83b907820d1c15082cf191a00043a58009184e07140e1802b1e6e16b23fec6e5197e31c23fbc1bf038624023f3c1c3037e240400085130f2632523f2ce9307cd1f6619482a08f8b397c18546e58dca32121a2c5390a7a0d123c9c78b09191cde1e083b90a6e02141a087c50e6d0aae02780af055602b2372c7930fb206fc0e1811b0dca123c1678001038203e415187e383b629323ecc28d07820ee40428341037e07043eac05102d11f161e083b91d2902860508edf03d51e860fe8948830712840c1479d8f0e21623ccc1fd03d51e4e14687930b962afa3c9c5b50b4e06fc0e186e502361a5c26f478b800620b23c3c1db0fb90d161a281bf03820f041dc83430eff01440b343458b4e0d123bec00b0e9707140e18035006e07ec1fa81d88b5b000c2d64741837e070c3a04745837e070c3a2899b12fe041c4d647458e8a2d8c0818a748e8b04140808a948e8701340b446799342267c33c89a48e830bbc08d473f8d3a3aa239dc7c107cd006e00e801b12291ce61f280031029004600880068e6f06fc0e083c107722984798411983b61eca015c02b02311cce0158b2c8d4700ac351472b805620ea384c02b13651bd601587f68d7700ac49a469380561f121c4c02b071119ee01588ac8cd300ac3a0466180562b2232cc02b138d195e015878a8c7700ac4484623805621022fec02b0bf9181601587868bff00ac73245d58056308a2dfc02b18c116f6015880c8b7700ac334422d805608b22cbc02b0bfd15ce01587388adf00ac74b45418056239211dc02b047509b6015826c805f00ac01744ab80561cda243c02b0e651056015873a881f00ac39f440b80562c0a1f3c02b1cf10f4e015884e877700ac429436b805616fa185c02b10a1000e015800284ff00ac561427780561f8a0fac43d07d1076e0158744838f00ac44740c787f60aba039c5a7037e07041e083cb077201cc11f82390c0e031c2088413010a05a400383470682076c14e86cf0c7220e2063c3c1079601cc11c80c7002609fa063c3cb078201cc11c801303ea16e403983cb078208fc30286070b6a169c1e383b9000e3d4c20a804f010a0d1c367863b081e1acc34980c7117e170c2e3871e818f0f1c1e5822104ee0ee406381c7186a081460041c7838a06fc0e343098b6a0f1c35981c5037e300460b8c130d3a255a13bc1c5037e07040e18adf1322294c4f38ae315c224e4559872904ee154c1af846d070a0c242b78579090e104456c42af80562ce20fac07303e90aae22b825c83eb0f2c1e0823903ea003413fc2cb0b2907d61e583c104723b8c00681c5038616543988034839700ac74641c98b6a07042d781c30b2a03dc16584b4838f299c0e38945013624c20e3c1c5037e298a0dac32502c70a04110413787220d1a01cc2af053900ae01c8163026e00e40e381c91b8207d401582dd053900ae0e481c71b8200ac019c5cb1b9d00ae09b81f50066) (ReplayFast.packedGroup 6 0x394637815f01ca31bc27184b90b9232aa072c153181206ec0de875d194e1f6463381fd003e1d643ab88030956202c01f80e519160fec35f8e8b07b10396072875d194e054c30147d9837606f413381fb003e1d64469475d82a63024250875d0fb2319a418c3fb103b3e0c01047d98942054c6048eb30f8700fc2dd475d837606f40fe801f0eb2200c09d4603981206ec0de860304ce319c0fe801f0eb21d7c3d687bf03a607b415182cf05aa232a301cc0903ce06ec0de81fb003e1d64255803f1d6607c2271c15318120b160dd81bd07f6138c01041538eba311c241806702a6322c58d812d001612dc08d85890f86126c25080fb194e0a8c15f82cb1906319c1628c6f0c0613343ec81d303f620723ecc7ad0f66397c74d81db07d2123401f84390a261082301ccab06220b5401d81fb0eed0b16005812d01f60b2416280f71636046c2c485c9000e3b5c26f88310cda180c2b347c38eba311c0338b1b096e12244118e6d02a63d5c64544dd857e032a0a9c1531116319c61b85c30b96327c63788c31145054e3ae8c47001a001c0338b1b025a132c26e811b0f860b2c7a280f502a601c23e1ccab090606ec0dc8ca70d56128434e89bd030a25ba3aec75d18ce1f6460488c919161f0c469ca8909551f0e0dd81bd036e1d64782801f021207ec3e185cb19060b4c63748cd89563c14085475d8eba1f6460448c5857e0a723aec1bb037a06dc46287ad1192322c2e58c6f03fa007c0e9875d05461e0408482cf05a6232e14e8c82919306ec0de81b709760fec08580210eae1dea462c1bb037a1d6400f802103fa0fec0af8c6e918700fc06147d98016019c0dc81b71ea6030c62d803f028609dc3ec8c8291831efc1678b48814706f40db824b1d0e3b7c05148bf837606f40108bf30d7d22ee15d829f06120a7245cc2bb0ad906c61fc81b0916f338466c8cdf0286336a38ec2d70e3922be2e28d04915b0fe45b648a988f6183240bc3c3102e2b5a01cc2dd0071224e2c188930a7e013c05585570839224e2c18bc89123010405c87a98f5212aa33ac04f0ce9223e2f1836a911b070c1268f7103c90d5e0258356878f0d841e348818afe11bc0e2487b8576078a42cc7810fb6294242ac04b0695214e3c5848889b7136c22683f290a3094c0fc425b87660efc12d484f892e125429184c7038921262c688649087014429c83a4908310a47ae483b857e1bac2588672862b1a745fb830a859b0c5417c83b3059920e614c8b5e8f2b1e540f542678026099a41bc2d5169120c60a9811501ed20ae028841e8b9f0ff42e78958904f17cc011482187f22af240fc00b103b04b401ac03b006a11fc202461b83fe0b543bb45b787fe204a0b4c1690c3605b2024c049001e05ec2db8e630c3605a2409c2d50e7d203e25b880d8fe20f6a400c3bf078a0b321bdc3ff040e0dea3ffc42317d51ff60ff81d28fef108c44a476f9d82201c3b745e9884617a420e84391e3d1fce6ef82a91c891f9e0618d128fab10e43c447cd9f160f641ff8d0c8a4f149c5a347b9908e0f4a3cfcbd501ed17de2fb80f687570fe41d587ca8f2b024c011478d89f63e423bfc0431cb2103a0d7c39d035d0ebe19d86d7072e0a82130cf1304f20ecc13043ad90860eb41d780c48e8b0c940e1435f86be1e7a3a1c1b90aa630740c9457985123dca203c40708b22bf2231c1b708c602442bc889e8d73136c57e461b871e06ca0d7c58f035d15de5b48f268abb157423b81c480f711ec03d41018aee04044c98107131d04060808103158d15de52a8973020a293a1bec72906fa186c35c857716d51d066e78e0d045234ca39bce0d0c86383a359c6b303e208841408f448e0f0d841c681c28d530a8c481464f8f8a2db20bfc47502fd18ce21e824b014118560ce811a8bcf123c33945b9840e1c1a2dac32f1a1516be2c484de83631f141f2416182c206c22d3c27904b914ee69382291b610bd631986ce824714ec79a87cd1105043617a84d91d9a047c091849901d22b9a038c005025a03d4038836f021916660ce811c8aab05a41b283428a5f3954764811089c3178c64e42518c860944185444f8422084c0e1444b877a0c74541442f89fa137a1eac3f907a90f5e27285290389059610287d2800300040b243d180021aa21e5c0010b310e9600083a4878f000421743c1800227921dcc00111510e9e000844a86af000430a434b80020e9a1a2c00106ad08be000822e849b0004126430980022a4217bc00111f9009e000802685db00042974223800228c20e4c0011e49071600083d0838700041a541c18002013c1f98555084106fe027864e80f701ec63241a3809a068c5de418d87ba01fe73683d280f3207c035407392d6282202fcf890d9d016e3e28688800300041e385cb0796171c03f818d077201e417f829d037e07040288f2d00b601cc2e185af0b72017c21b8651057e158a000c00100fe063402883c707963b8c0618222800316e42da840500f2169c03f874309c2016c0df81c100a206340b480011e5a1dfc2118741038a070c01e88bf0e8a0a6407c849b0e960f5a0c6c34500ff063402d842300fe07040e181cb093603da0c6c05b084601fc33d800b1815021e1fc82ae80ff01fc62e405f80b601cc02f407f8086016c03985b50b4e16e4613800f010d019621181ca80c3177c1b5405f8096)) (q (ReplayFast.packedGroup 6 0x281c15f8a8502ba219c2ab80730dd6182c23c81c50cda281c19086b10a6a170436883610c5901ce50382bf0dd619b4280850b0a1e13ac542815d10ce144c50386d106c20ca4083860b08f20c8415185e50caa1ad407b8005001e03b40db853d082203fc31685c31dea19242e28631016a0f1c08280730596002c10d8101038e05dc4108bb4838f03fc2418143038e16e445b41b78d4a140454283290dd6182c23c853d0c5a171424f8d79052a1f6c6b6840f02eb010c69040f78c1611e4287855701ee10d43cf415d950a1bac30584790cda281c190815d0aae05d20aeca850dd6182c23c832118060d841c881c30c920574343892482bb16841e240f78a6a05740e2850f01ed05d62c081c50d4a05d438b86490592070a0baca170ca1041e375866d020e1b54368868702e9041e375866d0c162a1423c8a0706c20afc083850f064e1a1c4358867076e155c0e285350681041e0db84b7092a281c16582bf06c21bac336860b150a11e419082a30bca1ad413583b707220cf41c7865110d618bc43385c50d6210d4748838b096e04840838d8b1ae6364c30d8d7684d7281c15f83610dd619b43058321038619241ba826b10cd0dd629e8340820f13ac285810586ea041c082898112fe258c1ae898886eb25941ba857502061d8c4cd899d13461c8c22f874286eb29dc53a8a7b06bb15c422f87250e8509ae34386b10b4224920dbc6eb0cda281c19081b709d609ac43386870d6109ae0db8a850dd6182c23c84eb0aae14c40e241b7940e0afc164881d140e0b2c15f82c9150a1bac30584790cda0c842f286550d6a20c42ab81c50a1e140435281750da214f431684350c26171432486311d220a240e18375071e06dc135854d0a9628fa135c6dd094906de5a081b717be2a845f08af113722c54135835d0af60c3c34c46dd905e20cc45588a70dc22a9c36e8bee8c5b29c432841758dd6182c0ba862d143120c650382c90dd6182c336832110ce300c1c881c30c921a1c38f481d950a1bac30584790cda168440e83c510cd20762d08a850dd6182c23c866d140e0c8429a85810da21ac4538886a867310f42f182ef8f8a0fa20c7cb2706d502ce17784d9053a126424a818f01650cce175804d033a20a419982a10672070c4288253050e02b2199c17d0666059a2fbc5f709290ae60058f2685670acc15c81c2874f0afc14f8c7f095e1f8407c84fb074e156c5e8480d8a6e10623ecc3f90ee718143b9836a8023012c00841dd838608bc10a81dc8f730b2c73f47a983da1dfe62881d28ef70fe4591476b82f63c323b4c12d0eb5199e057866701611d8e4d2810713151d7607d800502dd06de0db81bb13051d6e0028036878b1c4438a86b1078a1942144c28904351d463e281288d331c8c5b543278a1e0c9c358415995ae056233ccdd10942375a2f3cf8b1e8e2b02271c1ff0eed1246283818f17b60a72059c2a10d321704059423b849608ea247c43d0cfd06d61658f4504ce06d4338445993ea34121f6c3f90b590ade15b8a46874f123c0ae80f8858b013c1a542778f722ada0dcc5370fc1054e36585e6829b340c2118a848297018421e8b2882170fe44078ac08213112420e40a381ca324c0338c09021606ec0de849509360ffc40e40678216019c58d809f1916311c0a5809f1916042c03380e51926028c2008403029a30dc0848c8309320a8428982ed0652171c6598cab005e054a084c09f191606ec0db82d302121e043de887702a5053604f8c8b0146100c200810b01ca324c0dd81b70b86327c2e38cab05b2053424882ed021232cc3c1888e829b027c645814d0146100c0728c93009e107433a852d0ab9053604f8c8b07da028e04f8c8b0216019c0728c9307e6171c2e184391956327c16c80a3186e125404f8c8b08b232ac08581bb036e05341d385090a0e25ec5078678829b03942568c928217042c60488c3013e322c0728c9309ae09dc623410b813e322c0728c9309ae311c25b81bb037a06dc085877b0eae0ffc010413388721afa04fc0e51926027c60482c5037606f41fd80210eb2200c406409f918604cc61281bb037a06dc0dc8c9f029a30241fd80210eb61db4271843908ae027c61b44e3837606f41fd80210eb2200c025841d08463d7213bc4b70ea106e60998c25037606f40a68c0907f6008445f875f08722fb40308c98829b04cc5468c24826706e40de81b704ee30dc09984b709c6316c207848704fe1e5c3b18439029a01a42898423009e106a3a8c1bb036e2332162c4b70589138e09984b704ee30dc0dd81bd09c6126c3a8883118111d4603381bb036e103c3c0810b188e06741e8c12d023504ce0728c93037206dc1e88c5b081e1e5c09943d181ca324c24c80e50a72324a13bc2770ed610e43ae849b01ca324c0dc81bd091e1da420c4277837a06dc045875d07a2316c3b584390ea20274122843d193e014c0728c9303723d546598277190606ac3bf829d05420d8409b8bd30c7e01b4490477f837606f40db82cf00ce1dfc6048c4707f600a40108c6f0ebe23023b5c1bd036e1ea21e8c75d01ca324c29c805107a212623b4c42300d21da41ee475d837206f40db84e318b6103c25584870f2e1dac3b1814d013e01a428984390c07108c20c44e381ca324c29c849684ef06e40db832f04ed057e25e8a1b1631054e2e18c9e81cb) (ReplayFast.packedGroup 6 0x7b41fc839e8afb0b546b442c38afa0b0a04ac2d901291f965198e148aab15540b747278e4e0aa415389ca8f230cbc6a6477782c204723b5c3fd1d86333a3b1ce0113de36c22c5c8670b1624922b3cdd11ade39746e7437386e6159a3adc84f0a5a125a275c419088e13aa3a2c32f0529142e224850a81931834304837101911d0e6f7824b1ac1099602782651abd1cee3da83d68e5b107420f844709011be633686b1077a0c847c7466d8ce21be4336472985420d8477047258e4a37f237cc36d0df111de23b84048e4b21bc6d6472398ae1a6238dcb5b018a2d0a26ac5c309a91c5e2e18e0a8797199c06f8bb9076e2e0a080c051020201441e0841c820310c42168101079514962928b4689ab135406245858afa161420c4109809e0422388c0470aae19d21b4c36904710bb60e282ed09a6126237ec061087a30ea1b0c2a106c20a72376c2291a691b9e70b85e11c3d1b965588f7c890314b424046e1886210b40e246c585b21b1458546dd85b22e6c362cb710d091ace03f83d88d4b36ac6b68daf055a368a350c6a103a51a6610285da8d0f07f40e9425b9a3a096c6a8420d841608340e14633808202e431944679b1e12846c6415589fa05520aec46702b91a06376866e8cbb0a043a24649801a0782323c04f01b206fc22b8557078602d40d4853e837b06f471f4645808a346a318c1ff0bed18be25f822c84a31bfc128462d87f2193a047c2d9097e023c560460b807e076a2ffc12d0bfd17de1e9840b0f561d243d443b598a207b206bc44501ad0c7625084bd10a50b7e1eb81f383e625820a7c20705bd035e216841c814f1d6c57480d7043500ee096876900760a1c053821b076a0c740a780f48beb16a43cf45f18456173a2e9c4b718fd16e60ff82d90eed0ace15985348b0f0a6c1b68a4681db001419f88830a7a03b40b6458189720dac74d87028af70844428457580a20d2a2aec4b90e35154e28b881e8947014429e816e87ef128c1fb83da8a9f1c94393865c82330464588454d886a066a27cc4bd1cad049e27c8126826f1b3409b452f862e0c7414e44c38ce6183c1adc49b06b501e6214822900f201521f4c3b70985026e21a80d8812f0ffc7b64095812a14bc0888f150f0202642074095812a20541f4809b012e1b9204ac7491862025472a454b8d3a1cec340402d887a00b229aca47053a0b740e1450f981a107c21881c482bf06240af450b88aa0712283c8d11b3913ae22981c489870a1c40c42518bbe094200dc2d50035129625e82d70221090e1eb82430f65006e3968adc8033081461440178032006c4a28017132d03f62fb80fc8903148c0e2447988520104157446d85520f5a235c66f0ce6141c5ed4463909a05ca22fcd271a620cbc69f40bd8bea02f21bec37d0709101e00988ba87af081c0e9437d8b46101a174c35306f90af617482bc878b12c43224325864a1aca0e0c4510381068e2d181a2875b178c362439d8a620f5a1cdc00f0ed5060623881808727155c44043858a0a15721bac58f141d03960728c9280cf019c604409f813e322a1afcf2903d50d7614e80eb02350b261d789ce806f2f14003803700962f62161c50103890a2e23d8bb8850b08a4588427587320e4c08d426b8fca123212dc2291ac507261148e20838f120445441bd9b2a36f40a18e4883773b4c32341b787f616b20d7c28b0fd9064e13d825c82bb153c39485f1183a1b9a0acc20519dd041e6d684b91b5d03de0ed8c1481b70e3412d834080e7130c3fc401d80e60074142862f00e60074503828506d20b2c5f68238818b161c48240bb90ce161c492407d88de22040e48866804f0e34013401d8dd61824503807306d219b419085e50caa1ad40e386b1064e239c37e85b10b4213ac0ae810504d603dc21a878900fa036c00e8efd0586184c38f83b70175007603e80c502b206ec00e85d3035e06dc0c9857108be041c0de895c832728d40c98bd6837b06ec2b8810714922d342a68093075906de51e8be9032721743c88192835f256c51c8be317ba2f342358725035d0566164846b02b225a44dd89bf137226d439481af8ae21d0a0acc46b037a174c4e189c1036e26da062c07d018a0b244d589b1135a26bc4d481bd06b9036e14180db0386013c1ce80b4818b06ec03e815906be03142e28a0e82b306ec03e835f018a0e740d78f9305f20562062c0c5175a25445d58ba5175e2cc454987290aa609d2062c54d018a25545d88bbb174e2ccc54c872504eb0e140818462818b1ca40628945129e24c423083850136254c0dd85710206227a062c275061e005c533846d01890d7e4938a2b1446289c5168a2506bb11b40dbc571036d0b0e1cd835d12722b8c56d8adf15b2154c161435d86ba0dd4235872506be1d0c4528871043a2bd42b88aea86bb24f449d835d12810e6e4f489e7124627ac4f689f10ae2117c0de810686eb2bcc57c8aef16021534161c57105850b2648e89111232245c1ae891e84d71bac304826b08221b52135c15d0dd619b45038321038e1ac42d083910c721c7a0aec6eb0da2219c503860900e609ac1db853d02b909ae21a8a0700e60da405d41c78dd619b430486a5085a10c40e285310e22219a0dbc4ed020f1c942a5810682ef0a14328415d857e21e2083c7fb1e721b82082c39b004d04062ab857d038903de15f8a0680e7))) (q (q (ReplayFast.packedGroup 6 0x126c4b08f4710610fbe0fe86bf07f61e5219dc4230872072c5cb827e82e707fc01540a7814e0e1400d817306320cea1d7c4b7093609c219dcd610682170470c417380360c6470e81ff07f230c4255886102e50c6629b84970936126425b827f039610e4211880c8393002c18c40a7867607241c281db0f6607fc05387fc83930ebc1c283ef0b8207221f7c3af00360e1461888090b820fbc3e383411c510fbe6188809003a126c7ab43af86760e1461884870956202400d8f57093612841d7801d07de38940ff865a87df205445643af9c0a21fc717433b870a0eba12dc01d1c51071609787768383011446e4131899604c43bb401b97f2006a0c9cd051a12281467e41159a3a358c214833a814f096c1bb401b8326029c00d81150cea14c4289804708461c44228804f0b8607fc0e281c1008634e47538ea507fe34ec24d826d06cf007469b41c58cea144c023842308a2013c2e18cd51a0a0d9c681829b1d4a21c468341c1884604e40ed80030f7e20240f58245016211ec1e581c509960fcc1fa83d8822b064c2e185c7070a07fc0ed87bf03da0e44268857d1ab9006e0c985c3014e079c09c801b009e011c22887110cea108c2898531022a071420183f3038212dc21b801d0f26010c72b8d3a867734746b283671ac507260ff834103b634e40e48c2a80370e140c985c70b86029c09c833b03fe13446ae8d690286006c6b380150b8e079c6ae8d691a860b5455a8593000e162409682a307de047c07a837308d5096e1c281db000625243d9880905460744112825b0dd6130a268c1ff0682076c7158e03076b1efc5ce43858086011468e433b818600fc1d74319856e0afc39088c515060cec18c8852859b030c67f429b894219920c9c19317f21d04166862283270e140c98bf9009e0a6a1c2c0a703260ed47078457070a19921dacbf903260a6e70785c1059a0ed414d8dfc898f1e2c24543118962126c2a2850b0cc900f6188803c83272fe40c982cd808634ca0c9c0a70326013c00182cd069a2a1c24d82f888ef16843bb43b98bbe17f21daca9b075f07fc1c8c1db12921efc1da43858936128417cc01d1c210b3632b8e0c8537076c3df81ff173a384a0c9c3411abd04de0a18d7a81b704dc31f40a7814e036c2e182cd0326170c2e38e7105f2386409c829b018619d42988451084607fc70e8d351a020d9c70b842d0dc20f2c097883b07fe132c08f8e1b059e1cfa0c9c5c303260b3602782cc8327170c2e38e7103260be602382cd9c320a6e1a08d60832737fc70c83411ac2030c33a85310e2211440f38139053610b437083cb099604bc1f9811f023a14141ca801d05f20b341de878c822b1144200847b07e6075c33380b1022a069c0c9803c86cf08a432185df0ba10d0602288a285371adc70e88811a01099602287f881b7382c053c0a701b6099440683f11ea909960dc81cf8b863d5426a84cf098a1b820d6c53706ae0d3c18186d30b420a6a09ec537027a108460683f1089a0ee209ec4c50e9d036e29b87e101b501f603e843681b7215409e8f551d3213f470780db0a6e20342758639039d036e162813d1c1e17047aa8e9909fa04e40f3853701b6139c24d834b000a0e142c48e131c2207fc3e98cfe81b7167c2d1858508a61c5421b86d70d9e180406d863e827b079c30985cd0c2614dc09c82c51eaa0d2c74c84d10d221364263826504be06b436b86cf17a60d9c1a08001027a0edc3708239101a11cc306429b8e3e0ecc1c88694814f14dc24c849709fa029c2e385c307e2133c20c82c90dc212bc2c3423d855607b2053c537092e12bc05385370932125c27e849b096e0e9416281e71c1e357c70885c11c2623642cd8d7b19fe00145a3858908ee13aa053c3af014d04f611e813c814f079c29b83a504ca0b14309825f0932125c27e85cd09a21a5c348829d06c21b3c075866b00020a6c37082e1101a11c423a80a703e2005c67f43af8a6e079c3098499092e13f41d785c71cba0fc426788b108320b2419a86e1095e0a6a473c2d506f1239664b83d291c7177c56944d59d323d5429b8edb099e1352470c1fd11bb0aac614413d8e8227cc584813d14b5157e4948e0a89ab1c6c2af86d509aa1b3a46cc2d90cb1234e0ff83fd05be31440ec48d18b8636ca467cd9f0b8e3682460c8c11b52172c6dd48cd8b9236da248c6eb003a124473548cb9d262bfa464c5131cb922de45b8380918317142e18da68f8b1f1435f46af89760ce2190c6af16ae0c8414e48bf89721e4a260c2a9060d07ce0f9895887ef0fdc26048bb87f61d423bcc2cf0ef122de24d8ecc8d8f3a4c58f86c681970a8c06545af8936128400e8db489ff001c1e88b1b0b1213fc2d74589850e0f4458d8589007522ae20587b503fa1dfc43c48a98db2233a453c4b71635229616c8b50913f07fc5a846ef8dde0712440c1fd05aa2d4243cc1fd16a11de6151877890e3126c00e486f824a2a0a159cf01056521ae20583d3189e1ed4422849b0e9a074a42ec4b912c11cd67ac8b6c862f0b543f181db05461efc39a81e2850f1da45768287062e086a066ccb9019a2df2429c12d05fd2146214818c909f0fec0a0483383da3144343483187f60f6a0a7c14f12960b7a417cb7d17ce074a013c20f167a009c0fc481d8f8a25823fdc2cf11891fe61558e868fdb04ec5588cce873f) (ReplayFast.packedGroup 6 0x1e6034807903921e2444a853d00a210e421182f7050b1c0427541c980f2006c0348daf033314dc24c83af092d01e603480790a7a1e2444a82f71ac2382c69a85c31c3201044514079803601a403c40db9eaa203426484d30dc101e66d68daf0a6e3972034c0690eaa036c6ce80691d7a036c034807903920664142843907be012c54688210ede0f941b5880b1cda0f646d88ce50bde1342142c48303ce1a94025841d084214c41a2866509360f7c5468821025e1dbc27d87b305461ff20cccbed087206620e4c04b09aa2a3467241998b5e10320b8c8d11b5901e603c8dad0b8635346d9824b151a33944718db080f336b46a685c30b5e36cc546824b0fda3392034c06900f205a644a842314ca1e22034c06902d201e40b7c2a50f1105a603480db155601e46a88d2b0d2201040ed87bf0cae3d4a03cc0db1b3a01a603c8789112a10e43ff806900f2013c061889508461e2422884490a7a33fc0b78169000e15dc2b280ef01c210dc2cc801d096e395c708416f91061de479a41699af60ab46fe407981b601e469340ed8f6a1dc203cc0ed00d2036c0b4804f0186120c0f386a519ca0fec0fe876f1df21ecc401828500f236c20b4c0ed00d2036c02780c309aa3392076c0db1b5a01a433a8513008e108c22880ed03fe07443d98e9b091a12dc1f983f5060103b603480470846114406d822903fe013c14d86650186126c0768f7d07fe19ec40180571eed03b6676801d19d101f60ff839f18a20e02034c0ed112a108c3c4843900a201f40348701067503b606d8d2700fb01f444a84230f1210e4028806901da0104380811581863372076c43907f23ae2050c05101d901f603480db1a9a0104001880900f21f2c6d840798b5e3d5a034c0a1022a01e40cc807d112a1e2423780510a7a11340b48565086e05c46a180691a4101f66a2807d1a45045603c80a1112a1e2423780510a7a0454226816902e2159421b816f1a6201a46ae416f9e6a0cfc4e2816e80d3225421180510082105400181cb0eca0d3424d8069003a02e40c9c0c31a0d04566af8d3300fb010444a84230f1211bc028853d0006072c1a6849b00fa05a42b282f9086d01f6237859f0b4201f470840a181b636b469380db0b86353402088a31b6501e605080db00f201446a68dad1a4e1ccc2e187bf1b6628142e38db680f3028403c8895084614f43c480c30392170c08a8d1d1a72335412581fd032e236c2ef82a91a6e34ec2e3858a822b170c44a84230f120a340f3819319ba07f408a837b0782171c1f882a306ee12c424f86708327170c020873309561efc3ac85c7154a064a0e4cd5f1a6633fc020867a80f3036c06180788143072406d80a100a200146a68dad1a4e36ac67285c303fa02e46d982b71852092c3df88db0ebe0a8c437801e8143036c03c8789087203b467e8dfd1aba34c40fe80b90b86010419880a081db03b400340799a9a36b46938ce50b8601040fe80b91b6630a403c824b0f7e36c405088070b5e29720e4c0db01860144002848303ce36b46d585c3025a171c15b81c9150636d415184a1070e36c42be867d0832113422281310dde0b2233ec051000a1f3c2948531112e04c425a457d884607fc3a941598082000a06dc15909063af406d415982b2006c2be45898cca0fec33e457d890616220acc48301b6056400d8dcf003615f40218d2a8afb011c211801b0cf633ba0acc88b01b7036c0ac801b0afa3542300ce8b0e71056630080db80361a4406d801b1aa22a340ac81c081b7006c06d8690812f081404b46919426373a339c043008a346206dc0db003619ca32bc003150e0d3424d865700161a4400e8d53003233d2348cd55003233da339cd511b9e34ac1bc82d50c73171c6ec40db8036036c6e6461d86d6110674d8ec1097211022c3c3fb0edd036e31c8587003604e433983df11aa10240f381f1009e33bc1fc82050ede1efc42f8ccf16921a6412282cf0c820a841b0861d1baa115c06d81be8c3b0fe43bd861d1ba62b9436683028ce718e400d85899a56010c2c446398b0e013c00d86391bba011c2118bc5001e030c6968cf1008619ea31cc5870036374400d804f1b9e114433a829b1bae199424d82bf0e421b2c33945878036354431c85870afb006c022804b0afa2a346774639803635442c380450036076c3df8dcf0b862a346ea801919dd188e2e08dd88b0f161c300c01b070a162669586f5010e0fe4404842907b6374c24d801d0cf1161e00d85871b9d09de25082768b0f170c00d8dcd070a16246a884871cda076c43e8587059e0a7415186791baa375c1ed85910381162646282cf1aa2161e1328dd48afb0fec0638e8b1d7113ae0618d0080372fe400d44e79df2200a090c187024105162ef8d38814f10e4757405585aa1f8a00dc0a700aa006c027834b1a69006e02a84e7014e013c00d8d31028a34840618cd503fa0fec3b78ef90f660dac4018b1107b60f6465c849b0bde0d9e1b38d3a89cf0154053801b009e135419dc0c319a90156053801b00aa222c19d44d187f62c443b787b28677010c02784d11a0214dc77b814d8676108202ac0a70036222c02780431862076c3d9834d09a207fc68381d100aa021c112814c89ab07f41fd876f0f661efc41944d189561d640fe83fb02322a8c063423b887a08ea261c7690185100e7aa8e99096e)) (q (ReplayFast.packedGroup 6 0x10469340c58b8e02ee05d80c482e7072c09ec0411a5d031629b8f55039e0fc420c40bb8a6e05cc2e18091027a00147aa8e990176031433581e3111207920efc32f08890646020857282a7101c048c0911aa20de404881530322210c2e18d650bc622ac6a68cdd151a06ce1c285728323024434a8d6a82a70244081c5cb1aad024617f863910860bfc1ef869107be0de42e181b305fe054c0ef810300d219dc0c881e704961bfc6b784d71cba147408e825f000e0954536841709022cfc1f9809108fe251a081c0690cee064434885e30205077e17f815300d2376a0d9c1ab03be212429c8e5d0365040e16c81e704961bfc74386c50f7612dc7678499092a144c3648329053e03ac12f8999020629b20a9c37905fe172c0a98dcb0b86371c44788070682366c29c8c9106b6125a1a0c2ff06f2054c2e58dcb0b861b3c6e342659b72099471642ff85fe100442185c30b8e38ac1a08db688030bfc2e583598b8e37da17fc3790d2a172c17f88430d2a172c37785b906f206ac2e181ff0bee178c6c084d71cba147475b811d092a001c16782550936105c1ac848107e6100468246ef8b8627e46ba84d71cba1254421849b0a3a313c00383f5082e0fca2dcc5c31c5a37e442183411b71064650e81910e310bfe07f867705fe170c4fc840b0b7e368c29c8c91092e108c24d818c85ff16e4151829d053e0e2c17f83bd10860d1a34bc513005d1a561bc81539eaa0fc44068153039d11163c38e7a86f3170c1bc84451ab91476002851c8aa3092c2f18196888b0de4701844506f2210c002834b1c12178c270c40b0b7e36aa1bcc37909c2359228ec51d074913861bc8445000a138442183a51b02147629684d70ddd13861bc84450a3a00142708089108636ca28ec3790a3a171c34a451d86f20f7c28e86d31086230228ec445000a0de4270c34b1c590de61bc8d5106f21114270851d000a171c34b85511a8d1a5e00282d50d2e178c43c8843074a144c017832f0016336a34bc005069635242a8c4d710861d1c1d2451d8a3a171c2e58d588a3b147400285cb10860e943c68d4a8a3b00141a585cb1ab513861bc8445000a0d2c27082d30aa221e455a44e186f2111428e82d709c2178c436832f0b96210c6a544e1800a0d2c6b54379888a0de434b80050696171c1ef84e11bd2178c205884304c6233a270c00506960b542708dda8d2f1a5c2e385cb1b911a5e34b80050b96210c1d2878d1b351a5e002834b0d2d0de6222878b00d20de4125877b1b0e135c72e88430e8f14b4377c77909290de63c5844500d20b4c1bc81e70b8e1bbc3a98d3f0a7200243a3478b888a172c2e38df70f16001442183a50a2600bc1978da28f1b144c197802e8f1700141a585c710861d4a3bcc0e90eed1a966d187551a5d11163528e030d4a35743528dcd0d4a172c2228e090ef2092c3bdc5e303fe065a3bcce090d9e3d4c6d2476585aa1382369c045065e1b4a352c5cb088a1a946b28e2d1be63d4c6d98045065e103c3ed8e7b1db10226022832f01111bee2f1879118211a962e584450df635ac2f18f530b8e355c6a686a51ad11bee37d85cb088a3d4c2e387539b7238cc6fc874f85aa09923a3ce331bf2342c16a81fd16a20de41e483031a7d1d0e29c87e08e7f178c44e471f8bc62d2a37dc5e30df51c5616c84e08df731e42b946ef85a61382369c78717111b3e2f184cf8b7e102a222c5371d323d5476d84cf018a00042228419095e073a366c32910d906d625781b48d4b0cbc74046978b96372a34ac5cb1bf5058e0f1816303c90dee1bd8d808cfb01fc1ed417983c605e40f2436d85b21fe2173c9d906d50b7616e82e70a0a070c1b688388cf7231415f89d28cb3081c1ff886a8caf0b5c32c453585ae216216dc2d7134e0b6a06ec04101b904c62d0813087d309ec1f4444b8646112a15ec8b905791416780853486fb14141be45ef839a01a22d7c2d70d7509ae25b826a85f31e9c17c43bf9a6e2354681428591a60a1425b8807077d15f62e18d8089a3126c26845679df212aa2b2c0c319f903be79380ef0aed14ee00e8a85093601921e0cec1100e0f044b040c58d9e031436a43b583b60ed228ec5c71ad11346681801d1a0d127e708801d1c1909d656a827488df1d1c5cd42f985f2386203ec2851d8201f2224c3fb000616b440483c1896e0efe3f88830875f12fc28e407d80fa2e6456041538fc231fc39082bf02a50e1e0ff82ab85562e6a1bdca051b090dde10d87f4867f0efc4008a828677170c70143018b8235a217cc5c11c390ade2e08d08854b1b442ac86fa85373b64709428583fe1ecc3df87a8835b2a947af8f7c80d306b4162801b80d206b400d8aab06950726169865880d306b40cc801b1b9e06b429b801b00d2126476d8d510ace12dc46c8dd8835b006c0348dd081bb02e41fe8205014b0294243407983fa275a00dc07900361e24228853d112a0bdc0348e0b084610e40278284803701e4162801b00d236ba03cc07910aa03720b9c04b0b86171c09e81ac81bb01a400d80791b5e225421187890872228406e8beb1c15037670b81e70b8638643a180dc80f301a403c81c90f12225429e80a105ee35846ff8d351afa0b4c0b941c9803601a40e48daf1a4e353402083188393006c0348daf0a6e05c46d68d4d0496126426284cf07e2203440286e10a75) (ReplayFast.packedGroup 6 0x144c2e28d810e1a0fec6824081815e13fc17882e3033a144c0268bc502ae0ca40b3817d01c2070c2cc8253096e0f0c24684390101055e1678157097238aa06fc04d04fe029c2e28e0f083e108c6c084bb0bcd02be2bf81a2814f172402680c3014e02bc0c382ef04d6037a177c613145e35ec1f38e13097a0b5c4a140df81be178c6c383a71c65037e210843901be0bba057c04d01861d5405380af04d7144c13583e71d2612342ce80df88660d0a057c04d015e1554606825701bd16766bd86611c250d0e25c8d8484d7184c2f18a2f1a162ab46c340a7833a184c0268755018609fc27d85130a56172413585e3079228bc1be8e330b62029c200426b809a030c13f8513033a1d5427d8bc509fe0b3c178859d0686059c070826b0b3116760ce804d02fa1b340b3458381ee373a2bbc5c501ed159e72f885c84db0ee41368d35040e235468045519c421784716451f83ee18340d780ac8517178c6dc417f809e108420e85570a7e160c27d40df815a05fc06f8b3503f102d627d853e815f013c05a80af0516106a27dc04f0b4611545de4191832234aa200c401078513961fd876f111d1296280866c88f7128442844178dea15721d3c55d0f0a12921c6c2d70f450d6e02084168643011413e40f781ee375208bc8c518fe045c1d340f781ee0c841628f550696354425b803f04f90c86256835b01ee12b4190436587f61112190c04f088a0fec0618cee857b12fc2d7427f9e4e067428f857706ca0d0c1c58b1684eb125c7bd849884930fec3b94161825a136426b87c90a5a05820d0c2eb0ada210c0d5811b01d63a64175856d05420d8415882bd068d03be29c80ef092d03de6ea8dd101ee0a341ef81a10b9209520d0cdd9097209245468d2b0226367402183ec81ef09246e68a8d1a5609d46ce804304fe376407b84ad00d2068213fca8d1a56010c25c800b178a354413ec43d04fd09d608982499baa37441248d6f19de0fec32688110f821e04104849b0dbe375c2de84bb04ea373415f88c5059e043c09284fb1a56010c6ce80a10ce2376c34683211bb109d636f8dd70412126c13e83fb0c9a397c0a1805b1b3a10e413a427d895a177c00e8dd284eb1e24256830a849333bc1fd8dd104ea367421b8d5104923af4695424999de0fec02182491b8208142b342498b5a12e4124427599de11ec6e08069095a1f140288439087a3544793819d0786169413e825d071a09d223dccef07f611ec35f880b1cbe39b418584ad0fee0f6223dc439087a35441e185a504a6139406f847b021114d63c488950a4f10e4211870089ff06745b78ad689cb003c793439388f60e4c2d244d789b2126221fc2eb1189105e05c8cc109550de6027850b08410c8625c843e85fb10f45d94255882e09546e280691bca178c34842559b82105c6e684ff04aa0bf46e883f90b82376425c88ad153e204424d87c1118a0afc16788d685fb13fc12a8dd10cf20fe454f84b90c45095617e85c104a90bf60348ddb0a3a210c6ce83f905fa135c1bc42fd87f2375c6ec869d011e35bc28b832109ca002c5e28a8d0ce60bf2272c1f108121394677451d8bc2374a27fcdc100d212b2272c20515c112b66ed85e31ba9105e20b84ad15a1135e02584e5086a1d6c254872c84ab12bc33d8255074d12b620b84ad0b8218b46ec44c5801613fa219c36b1d3612ec219805a895b374423fc3f9088b08b425b8495093619f221bc43d008a1ce220bcdd51b9e0d6c02787d888032ee42d243f18e462d2217fc04305fd0f2e102855086fb013c28586e108390de6695804305f90d6e6a8843d03610d0621e824b0ed50bfe10283fd18623ae41f188610c3e1a6217ec4870b5a39b4407421d89363a620caccd50eaa339205ec20707fe25647be80230bb602f40ca821c84cb1d5469a425f85aa00aa0c2c0fb030a03d20a9c4bd0a6900ae0158b750fc503f616788a68123128473740858fbe29e2023c0850122135c24a8451008e097c1be83f281cf067402680e68123097c0428ebd009e1144048859d01fa011c0a9843684bf222c04242159286103a0a9c47b1086199a07ec5ab010a3af429384ad168e0f2c2ad800501f905462e589f881230214027809082071b945a44091810a11444328090818b00345e24091883a19d45f6842d0a5a12041e584c51415022610a8648810b054c042808904be35342e180851aca02146ae80850112135c7aa809100220e146b585e3065e21b41f382cf0f2e3adc0c388c902a102262e38089010a210c6a64089810a02246ae40bb808615ca044c0850b863594042808901760cbc2f180c51a8e3a046a040c5865e04e438f86fb1ab102ee04280bb1ad5022604281e7020502162e380850b960224062826504be36ac12f85c31b4636e46db87651b65097e29c8e5c810b171c062825f008a170c70480851c05097e02280c50b86097c71580851c65097e12f80910022031402285cb0b860bf422285c31be637e434b8e5c85fb04e4197845f1bf2239c716425f818a04e41a485c30b96022417e8d7904be35d46c28d811b0e0b54125832f163909964218d6c8113171c42182651b6e03142e582651c0e01142e181db0f7e37dc04488771c9909962e180c50b96210c1328da31b721c546d942658b96210c06285c3008a076c3df82651bd60cc4585426585ae1b4c1328df8839f)))) (q (q (q (ReplayFast.packedGroup 6 0x33e291852d0a2e0df203fc02f00fe381402385c5009e0e94291852d06fa129c24a84c90306033c703418381be380a067cdfd0c5e35e203fc02f00fe38bc2e2804f008e0e94291852d06fa129c24a84b7019e04ce71980e18bc638aa067c22d1c2501fe2e2807f019e034671885e31c51033e027804706d638442c3819280ff17140278047074a144c291852d06fa16c42538495096e23cc16184c90db219c4151807f145e02bc056c5e3015a3602057cd87015b0fe438e407f87760b6c7678d87075a360202bc5c500ad017e02f802f058a01fc700802f0b8a01fc03083bb1d9e38247038e030db60eb4289804f074901fe2e2802f008e160c2e2806100fe171403088430ec609ba03fc2a908161ed40ea822910863af469386e31a7d017e02f802f008e38442e2802f058a0184711804f06d6201c75e80c31a762104683405f80be06e4017405f8b8a015c0178061009e0e94291805f0936129c28586370839017e02f849480c30f242a8405f894a1be202bc02f008e160a01ec07f1ef900be2e585c5007a00bc02b805f04da386c2e48e1d1c1602bc02784eb07f2161c103885f16f9017e2e2803d1c2e02bc70581331c3100f62e2805700be02b4017803d04da38442e48e13009e030c67f84a10b3500f602b805f015a00bc70785c91c2638342a088630f56177c0278737007a35ec33085131de2108421184550bf21b64164403d9e0224ac2b68335054600f41eb8cfe80bf171402b85c9015a00bc02f826d00c238bc0678d850976013c18940cf8b923c04495856d066a0a8c01e8d090153081c0c14061805e015c02f826d015a018402784410b92013c05487b3110a033c068825305ba0a84158870681a30a8c0e981fb009e028425c85c91e0207e440c82cf05ba0a6406886851196204417181f30c421a22067c4b90142013c780850504a6206414181af0c1a02ae21185e681530dac21988070f8e360a030c02f00ae017c03080ac807b0bac2e4857b089e070c0fc831f1052047c0d480a900790186027827f009e15b4151892b057a07541298707044a20a478d80ab0d96108202fc0570b9202b4017805f1c56389432180cf1c5e018440387c6819f1724050804f1e020acc129843f079a36141f48819097603440d78d09040e2bd202fc0a100be020406782ef008603842ef8ebd1a71038671180e1077d0bbe02781a2819f028402f80810972013c78082b304a60bbc40c80d1019e0c1c02184411a72018469b4307860e177c0db8d02860f06dc68242ef809e09fc15e405f8972013c05085c91e0210cc1b583d31d823a6c3d582e30566141416e82a306c2074c0fd81f9091a144c77884210f36017a171c253057a20644b080d119c50af62b685eb0fd509fe22087b284db172424841f39c562174682405780ae37fc02b8e0b178a171402b80af009e00bc0f9800b04d6386c68085870f6611b2135c01d096212cc1be81f78a620de20f9c04f178a3af40058e171a021bb4076c0ed12b104ce1fc826c80af00bc2e480571bfa2f14099800b1c0e33f425c884f04e221c47024133978a1714027870b1d7a002c09940578b9202b45e2804f005e015c0f985e51c26002c67f820707fe03347088311093d07ce5e285c51c1a1a2c2fe8a0080af17240568bc5005e07cc00785e5009e002c0fb858700ae1ecc69e846d027e126c1b341f79a1212e41fc813f090a134202bc3fb02fa161c3d98959040e015c3b841f3978a003c5e285c5009e002c09981f3028b051469b41f384d6340c1fd817d1c4a081c25c81f703e509ae2ef842904521c1468241338616397c0998d0310ba38920fbc55d00af015c3b080228347000c2ae417f897221ca0bec3fb0c02031a099c605084610a420e813319a902ee68185df1a0902066d985df1b6101362e48e12805f00bc0268ebd02ae36bc05d8d34805f172c0268bc5001e002c2e280810b9205f40fb851b02fe28bc7098e0f005e19a419487211c2105fe0d185e302fe2b2c71541f78b9236b46db8db319ca041c2f1881c82fb17245e2800b001e36e470a8d3f1c66342c02184b9036d02065e285c50016003c027804d0b9202040be81f7145e178c71584171a7107de28d81a30e4a384c0178e0e8347160405d8d3c82fb05f40cec28b1b6505f66d68db719ca041c40e40819b7202045178d3f082e38ca040cdb9017634fa03acefd00e101362e58081009a055c03a8e0a82af17144fb40758666172415c8d7d1a0222ec70e404d815a020419985c9009a030c2e28075145e35ec1b588071d36384c25e848d0a26107c211814f9efa33fa03ac5c5009a030c19985c900ea055c25d84330626178c6828e29029e08220abcd811b0a178c3164075809a030c19985c902ae1c8446281f700ea10e46c384bb1a1619fc0a7c49b029d055e7198d0b109e38c2070c3fd040e1cd2056c5c50b0502062e580811bfe02042e280ad1c3e172470c8e0b1c3a0af46be40ad8102171405789f7009a030c3aa819d04fe13ec29585c909fe0b3c17181f7015a0f0c2858475082204bc632851f0b3212dc76b842f0cda0c2c72f83e70fb60c1c56e87f312c21f9a057c0f71bbd02062e5804d0186172404085c51c0637f405780df8bc63822057c30b1cbe33f442e8e068103013406185c90101029e07b8de081031d5405385c51c1e171406f80a70102) (ReplayFast.packedGroup 6 0x16c0f980411c560b6c18f83fb06261d420f9c4bb00061e4c40a812b1b66044c0f9412b8a3638b202dc4bb087a09f401f804500b612ec07f8ead0a26107c211870102260c7a02dc43d0516016a054c5c9011a090c0548d6909720cfc6a182eb125615b415182df19ba04ac061433f87f21fa401f85bc8153023405080a91c5636cc18ec4b9008a0fb2054c0a101520bf66db827787f210da054c4b9006209f40a58513008a02a41818db08487172417685cb1c26090c2e5808d05fa09dc21f8d7a84ef090c2e5808d05fa02346bd82eb053a0a8c51782771c210bf618e833f17f20bf219fce2b066b1cfc719431d8b96383c25e8a2f1c2a1cac35d87fb1c21090e046831d01420cd40228242866b172c6d64243811a3c0405085cb1af60bac2b683610546090c67f844f0c7a1faa18ec0a1063a2fe4054431d863a172c709431d881e3a4c18e8ba1093615cc2e5868b093d0c7e6828d0b0d5e338a18cc77d05790c1e6c385e11afd0bf60208d3c85df38942ef8e2a85db172c6af42dd899e36b2085c809102a042a13fceaf1bb108764568dd083df14746ed40e1884620aa046c0e1011a15da0d9c4bb0e05065635886808283012c1ce841f0842114c1a2408d832a35742e485c50282065404680e1108635342b583e703de35946b58d69065e0e0c5cf889882831714046857501c20654046814107f2087462741418a6e09cc1818d4d070a0c62046c08d022617140ca808d02822a342b581b31a9905fe3e0832902fd05060ca80e105ba35840a0801d0936172409f8d6882830fe46b3814104fd0b760ca808d151a09cc6b185fd1a3906562e2808d11860654070800310120fe440785ac832b023446180e105ba000c40a81951c310b76001881509d10b6e5468d38858701146d54195915a0652139c2731ac90ace1c28d4c820f1adc70c40a9870a073a046c0a9011a3572076c6351bfd023607080a9020e02340ac8cfc811b171404680a9020e33f407083fb0b9203b421183d91006397c14182c281db01441ef841d083e14cc22d84730c1a0894076415982b2219205bce090bc23802046c0a901c2171467e870b011902a605b82b3016e041c07080a919ba35ac02884e4815302dc054810701c2337416d82b704e502de05b8843020d0ade29e87890b8a17242c54265808209f20cac5c91c5502de16e810701c2171405b8265032a38641768d00832b010405b8139032a17241b58ec1060e0bf40f942658ae602de02882ef008209940208313016e0ada0dbce330bc2389205bc6130b820104028831f016e38cc2f08207036e38941128bed086a183421c86411e3d02de028855d0ec2081c1fe81b70046089405b839a863f34fc69e85e107fa11042ae84b916da1ecc42f876105be202c1538e6d01790ade68582b719aa178425c84431a050c4e03085c906222fb418184390a263abc09943119a7e178c69c4307850638aa177c0030ee102362b9836b1d821d7c04642ed86d60b8e7608282811b081c1fe8023011a0f9216ec0e102d2041a16dc78908721f120dbc5cf12b2081c1fe808d104d02a60838843015105662938c90815303840ac8d6119ba02a46b3415981c2041c02882db0eaa056405481b71a6902a615480a885b70384083875500a2341c69d804102f905666808cd502b20d32161ce3b10ba39020dccaa50be62562083c1071b56041c0dc8d5c856313cc5be42538e9632e20dcc107008a33f407081b90b8a380a0dcc43d0d4506de1fe8252820f041c6a6810701c20ac40db8cdd037235ac1fd84450bc60ace2e28d64836f041c0708d6119ba17246b484b9058606da158c0e1020e0ac41ef8cdd1ace0aa41598d6b065e1e74161cbf907090ace159838504850ace29b804b069e303421085c50a8d0ac66b08cdd1ace213c13fc5c91ad1041e13f810701c2171467283fb1b6610f414186fd0e72397c6d881cf06160c0c29b828a84ff0384083827f008a112213fc263102a13a4457410784fe038467283fb119a0f7c08385ad17f2073a13fc0e104fe0ac41fd84370b8a3862158c263102a172414185c503e50a0e21e86be84ff34040708263102a17244568d0884df0adc682426d9a9e010c68f40e18b96357c5fc85cb1a660104070825b8b8a28bc2b941938082064a02cc3ff0ebe201c01180591ef9094e10382138082084a114c20707fe0dac20583d3100e1ed44228652842702e405240e181c23d92108c4bd0cad0386070803283ab010469a41d38082206a070c5cb01c22fe469941af8eaa36b2070c5cb1abe0104070819319fd06a63ac8aa481c30384705805300163d4c6d681431af606a470885c90b8a383c1dc8e0d093e1bac258881f042608443588f1b06d219ba0d4c12d0016014c32a82a9067e1fd40fd81d30b261ecc1678e9b185e2c6a0c9c69f1549038629280470b92357c709834b1d323d5429b8575093612a425784b71b5a384432b8d7b09a60bb42e2871b01b6166c23884750ed233fa057c5c900ad02b60238dce80bf126c12d405780be00bc162805680ff27746c04057805e015c2e28183009e011c1b58dfd0b0e159202bc02f00fe015c0c988430b8a011c0568e3301c20aa420587df0e8a36da056c2a9015e06a43ed83e7015a28ba0d4c2a916421d146b640af855206a40578a2e8353102c3ef8b211b0d064e017804f074a)) (q (ReplayFast.packedGroup 6 0x61c092849b0a260ca407c86d50eba0dca0bfc1a70235055600981e5046a1f447c0812d049a03d407d8a83033e0bcc2b08155096905760f3812102fe065435a809f02b9065613382cb0dd6007433784b113fa0c920aec0130616102c1e988f71cbe396c42687df1cda211c56081b107f215c40ca82a302ba080c1008205032e387470d82d50d3a152c32f829105d2175a0cbc4b70972394c6c284691a1105761fc8b9d0bba176c70e8e2f09e20a542508b7b07aa0d4c0ae419583c607ec5ce8e1d0f8e38ba0bfc121002605fc15182cb0582102c1e988f70fbe211c0ca81fb03c209344a687130da21b641168205096e065c6be8d0105e62c6a0cbce5316f60b3c6c18b1b1a0d0656185884d0cee2d440cb85c1059e06c41fc822d0bb612dc30f883f163638a470c8d0509420b9a0bfc01303c607ec33b88f716a2065c2e0822e8243004c0908f4504ce0b2c140817f04e61a3c2e083c5032909ce0bf812104e60b7a0cac141047e0ef40ca42df80260b7a139c26703f63d1411282cb1c1a0c2c1dd884d10ae09cc2e0873684e717ec2ec86d9116905fe009812105960d1413381fb04e605fc0838e1d1c2e2e743df8807078a1f2c0a08d3482ff0fe40bf82ef1c4a0f140a08bc5067109ce2e08bc504e60bf4040804507f2098c21b82af10c21ba4710434584ce07ec165801316a20dac47b82cf05aa0d142e08d8507f208b450a84b7163634221a2c19716a208be167830b109a0dac0d883f9045a28542ed84b70c3e20fc58d8d048243004c11783451c26382c70885b7178a33fc5468120868b08bc00983451c3a385c70d83f903be34045e28a8d1ac211e469a4345802605fc7178e2507f212845e282ff067335a423c8d3c866b382c1568d7a845f2a5c11783350b821a3a090ce111abe38340908d32866b1704117830b06d6396c18f8e0f1abe00645468cfe863f34cc3998d5e854b073c0ed422f8026170417e833500960c7c1398081008a05f41a281fb03c607847b482a3058208bc38982a5129a1f5c72f8338868b0d140f587bf1d820ce62748338868b092c19cca8d1a090c7e2e083350026102c3ef831f0616396c1b5804b0b82161c5468cdd1852341219ac321020e09cc0a280810dea205440484e90f8e38a2190c1cf0ae50c7e0fd81e303c20a8c160822f0e260c7a152c2a50dad0c7e4a68b588633357c7098d3306270b54020802a861b00ac69a42ff80962a342c48d0885fb14f444a80510f12303422d858d0b3e3222175c4a10b65021616a8f811c2202145068887049a27fc25b84bd1af62c6c1ca87c885bf24bc70941f78b4207da16ec1fb05b709040f041f5896e07d215ecd4d19ba359417f8d1c85670d0406e8d3884db342406e8d3c83a7074c136428b9d6a30a213fc27f018500ee01d828707a109fe14384c4848b091440b427d9a72092c68e42759af6384470585191c25096667e8e0307963572121ce331c1220dc685421d8f7e1f7452041cf839e0aca0f9c5b10725073e02281ce83d3096401940af815e00ca02bc057006500a60e68028805f00bc019403b800a00ea0c8c30d0e4d052e37a810a80cb011c146825480b7354402d806917f201946e785c3095a0642032c0651ba200cc6e08069029505fe16a887f115a1f5c412881102fe39ea0a5c3df00ca00cc0a5825503d207cc1818bed0a2610e413f41f3959a37640018815043907a60f78dd90c3a01440f94121894218ea04ec4b7059e121c3ab84150eda02e40fa83e1004600840f48125024202720fac2cf0082121c3ab80b906b622440f4818714fe007a0f9c5071d01077e1fe881280cb011c6e7803300ca01a46e041a189521e7a032c0650297170407b406580ca3762046c86514d63242032c06500b637340468ddb025701140ef408d90863672032c28d0066011c12a405b80663702026c263021500ce2e2802901ee00ca014c5c900b6210c2e2808d005201940268d4305d60a841b0856b1dc20c62032c08d00b600a402681ab0a6e04ac6a1404d8b8a00a4032805b009a15ac2b982b306ca2a3466e4065805203fc02d80470a6e3d542158419096e108c2f38d5e809b011c6af40298b8a016c421808d00b606ac032814b096e00a46c0804d00b6052c25b8495093610f4206414b811a016c0268065029606846c0414b833207d44058ec10f56052c17587290579052e4478d8680cb172402d884300ca013417e8e2a80cb013402d8065108612fc0a583391b66068e2df810a829712fc6dc83211c5901362e2804c825707cc24b4123808e35ea026c08d00b6052c091805b008e0132091c12300b6011c517867701fe04ac29c8051092e10ac24d86370835048e046805b024606ac0d180471d3235ec0f9c2eb06b9068e2e4806581fe011c29b834b1d323d5413a803f093601942c2414b808e06846bd412b808e28bc16e41158e761dc202dc5c500b6358408a805b011a04ac70c843d13ee06c2095c0a11b5e09dc70c411580b602a62e58e0a80b71714054824300b617242b58d6b1ad20c2c2c084b91cbe35344b080510229016e2e480a9048602340a5805b025638ac6d98051034601045fc8d38825716fc022812b105a22fc2458d9709420bac4628e4a8297090c05481f30082052c25c8bf91a79052e21e814b06723ab47138a371a7d07ce12180a904fa12e419a405b81fe) (ReplayFast.packedGroup 6 0x37fc04e806f0026382c5e2806f1ac201b47a28267059607ec0388d7d07f203e417c406d80de358400c801301ba1b9c03680111afa34d40ea802b85a600aa06ec06f151a0dac3998d34813b01bc6ff806f0026340409d806f1c160044037801303aa34d41fd87330b5a1efc3ee8a41005602746be4073867637f2037c07304ce07ec1658f450032004c0d880dd016e060c11b85c30b8234c46fe8e0700de33f4038833f1af101be42e83fb10161d5c5e2806e81bb0b2c7a2801900260ab406e8bc500e2361c18385e3046e360407a85c1062e361206ec26703f600640098bc501c22fe406e40e18ad633742e185c11abe35a41fd870e81bb004c13381fb00320374544831703b61efc614829b0b82171c51740dd94fa03e4137826d0b820aca038c0c300a201c2036c01100d9020e25a879e80e7006400980731c1203b4702808310463a4c73683e70306170c3e38dfc8107093c07d4073802201ca03bcd0b0bc2340a039c07700e60ab400c801301060374036c013178a030c096811d05b6014477e856300da1da42bc847d0b8610145a285f480e7039403940dd9b0e04442f1857d066901ce156801900262f1406e8a89081e12ac24387db1d26216c72d8e6d01c2128444d8cb907ba122c2a7846509de15a42a180730cee39ec361824281c303442e18e1081bb043c69d8d0701ba359a041c15d00c217842e18e23021e383203bc2ad0032004c0f3836b100e057c0cb84a10cd2061428982a300ee078c0f2828101062f1408e81550e66350a041c08301c20f7203bc01300320dac0cb815f07ce3a4c250824f1ea601da0d8ca890ae5069e1f588090872148400141979a7e1ccc5e28d6a830b0f9c1b587db10b60a540af83510cd1057e69d8733178a359a0aece3109422f1469f8d6b0c76389a0aac8f71a41051e00982c70466079200cc0190a6e21547aa8407096e15d41628013028e011c6fe8dad1abe050426b81c91af5051e0cc801882830c646fe4137895e1ee203ac04700ea154a024c08f1c3900662038049003237fa024c407009101de6d88db508f6349a024c0490032004c0f380771c02171c0ca8e0701da03ec0098bc50272004c6ae82c302be35e42dd8cfd00220b6c19d81fb038101de009807701f73d4c6d5407782720cec5e285df09c23572024c407152e012400c81e71aba37f400883f91a62010403b8267032a07ec2e080f91c0501de1298e0480932a5c00c80131aba38046fe83f90476380c2e08e07097229cc1d58e051a620b2c1e28140803300440098bc50032358400c80490026387416a81d5061901567a98dae8093171c03b401980ee170c00c8013055a2f1407d804902420152024c3570b4214f402441219a8601146b640fb8b860ab40098bc501ea01562e3805481eb280c6a1405583b61efc1bd8d428033004c003804b00ee00640098f530b862f142e38d3d1a7234743a78d26803301dc0098f530b862f14003803f0032171c098808505460b2c02a8d691b6e38ac717873303821284129887d0b21006600985c3178a171c0098007007e076c3df801900aa2dd45ce40199a1235a400c8e2a810b04b4009807101f603d42b08f3a8107112c110407780ee382c0f381210106065403b80131c2638442db808519fd020e03b81210026079c70580831e8a099c16586eb078a08c411a866f0d4e197419287130da20c241c7822307a204dc6d6408380ee0cd403b8e0b1c2212840098bc50b82357c0088e0f04960c7c3f687bf19fe0b740f54077824201dc041411d9f0204b408e408383ce065400980831c3a386c1fc8147017e07ec5ce8c5716f9051e70e82d51a6a2f147a98d6103a600aa08ec01303ca1f4407a80fb046a09345418561096a13f40cf811c8107079c0ca801307f2020c151814702aa1c743608e2e82ab36141758d82828f004c0a38237141a0b5471784a105fd051e009814703f608140aa8bc505b633741898d0882ab34f41758d3a828f004c1fc870f052638bc1678a73096e2c6c1368bc51ad1020e1fc81e30fa207ec3878e2f09421f1c1f5880908722f146188789039d01de090801303ce01dc7a2826705961bac00e8237046a07ec337849b09621974192871310ce1b44289832906120cf41c783d1010636bc69a8d7d00862fd2041c48b11f620b469086f51ad901de090807705460b0404183f902aa35f416981471ca634d43eb87dd1cbe1a4c1f287d51b5d0556009815503f608140f08d01049a2bb440f82f30a1905562e08e1901f204ee5e28d608107020c15681119b06043e1fc84a10f8e043c1f540838582004c04181fb017e078412682f30b82044471484a1040a09c44538d04822307ec00983f9040a2f1400982db1a0e337425082e481070a8c14982cf0b82020c71484a107f22a7c25b8b1b1a0a04ec314810f901210e42908c3081071704009810f1d7a2fb404188bd0605043e5e283f901f2359c2508a73096e0fac58d84390f120af207cc28b09d101de090801303c607ec03b83f90b82386407c82d303da2fd43df803f0edd03e63e88d350026078c0fd8d7d02aa2f1468086331ac101de009812103c607ec3e8815d01f201dc6c183f90b8212841f58d810f8e185c459880281f3004c0f181e702aa058c10f8323030a133408f407785a607b43df87bd0f063a6c3ed84bb0222043c03b848d052e))) (q (q (ReplayFast.packedGroup 6 0x2fc4218075818601d4026803501d613d424a40bf81a2172c5178183041e00340f182a30b9227dc7a98bc5094215ac05f807f127e050c2478dbe832b342467f8d07075234020bfc00d041e21ea0a6c21f05e20932069c20d049a27ea05fcb3d0462083c05f800d1f022234107800d05b604b4178817e810f0f1c0134037806e33e402485c31bda222c6ab8087084632440d18da2810f2a342e18ded1116355c09e80868107120c024403799f237cc2ef8df113f200dc6f780470aea14dc6f68da3060634bc02180d30106355a069cdef008e37b429b80d28107099425b8f54806f37cc2ef8df113f2120c0058bc51aae04c40418ded01862a3c01b8d750b7e20b45d083588263126c2508085803a37d2041c00b178a355c21e84830bbe37c42478d75151a3d4c0968da30b7e311441684b708ee020a01bca8d0016030c089812d0262171c04188231cda0f6c1fa84db09862bb401b803b080e071c0ca87310109020e096800b0912122c25b85130f921ddc2c7859f10ce020a069c04f029a3bc2024c5c10342012406986130abe0fe40ff8e1d03821ff423187ac838307fc15181c10f7e0f3c5ce82cf053a37fa0e0c3f90391034e0d080191ba2012606981a1003217046ec81c1034201241fc81a7093607243d9885f03690726305876e8383034c2e188de81a7068402485c30b82184c0e081c9036207fc0698dfd05aa186c5ce83b5113e0a9c3df87b7007e17843af88070f56211405e82cc81a71fec0d88631146617842f781ff09c61ebc0f682a306aa1efc3db8749053e0a743af88070f562114235838b017a1bcc1a38cff00a22a1c24d8671064e034a0e4c0191b9d07060d080190092170c2e284b907f222b454f880b1022126c3d588450fb61f040da81c105462ddc12a41c1803219c434d8683059e0b5414e8dcc836b1ff40ff874c836300646e785ef1c29069e0d383da8343170c2e28ded036206842e28a8f0b8237dc25c88ad10223a4c537848c834306c42e085c51bee12e418e8d57037e013c289848d018620942b38cf8809301240d081b18b8a37ba0d0c049034217146fa85c10b8a0ea46fb41a18b8a01242e18dec82cb170c52c40498092386c02485c302ca38420c5c4bd0e12229436e882d0d7a12320b2c0190b8617042e281651bae0fe400c85ef03fe393c38787a70972390c6cc8a4311a60b3c2628d1682cb00641fc8e2f0c9e17840b281ff1bad0596456880b108a39b43d584b907f2006438781d904aa0b3c3fe81d107b2176c15182250846190414e860d1c7901262e080490942062c0ff816507f20e0439a839f05460aa4167829d1c0d05960ff85c30b82384c25080190b8617042e28165019a0fd413a827f19fd062e25080190b86170402d818b1bc6059454e8bc4831700642e083f9150229ca024c0190b8617042e28717034207c420480491bce33cc0ef8254809307fc0248e1d07f21a7457086ab0d5a062c280831b023d068670e801900162f1402d81ff07f20ebc4178b7d05460aa442f88611d821d2456083cf096e0b3c58d829d1af1065e6f781859b46050c6ba4179883e192c20e416b8bda107a088c4a10221058e0b18d4b008234920b1c0430c8905860fe83fb1df1057e1fc81ff0ffa17743f783da82bb07fc3bf889e82ab1e84628823c81f70cbc07d41419a66010c6d6413b800620243e641379a1238944208d3c826b198c150411d80860aba088c56f031a15cc289832a81fb063428a856e816b03840df80d90c8e155c44980b48113070c126808881f7146c36340f9833a010c18840ed9a7e01046b540e59a7e010c6dc40e188ae03640df81f3080102c62e1845103ae02c41cc85a681bb1b5c1ba816a81ab00141a5408f88a20152038c20500b101b6289860280ab014420e842d0801006620380188057011c6fe4019802200ac02a80471bfa0064445806c803300ac037832100aa01c400c81830b8203546bc8e05011e381a06ac01900da060c2e083f900260b6c0fd80d51c0a2df470340d590be21847608749158203f40f6404d826a16a40d0402b80da2a3402a8047009a004c5e28d5f1a66010406a802b1af50356009806d00aa2f140238f5302c20502026c01101aa004c5e280550026210c02682a5043901366a1804d1ad90356009806d00aa2f1407f80c305b63d4c01f81fb02c20154038801901c2037406a40e1876a35a206ec055008e027c241801304be32bc7178db707f216fc15787390b5a202422e842708760fda04ec539037d01b654b806c80e33d143f0813700e208d47484097813a0372036c1e700aa06d403680191c1233f46ae8e0504b20ffc10280110b8234c470382b1012d03767a287e1026e0dbc0088e9080db079c02a81b500de011c00c806d1b5a1c946af8e1119fe011413183ff040a16ec3d28861074101b600c81e700aa06d406e806d19ba15ac6b385b7060101b600c805500de079c0da80dd01c20044022801903ce004c03681630baa12ac15187dd0eb20a5422f80970b6903866728db5033a16dc2e08db681bb01bc2b9803f01ba01141248cdc81bb00fc1248ce481ab349c69f812b1a79027600987e101aa04da038c013059605e409b406f80263d4a036c0130582112c0f140499c16386c0248d7c80ab101c0378dff002601b45e2801900de170c4fb8d610816098c02a406d80de) (ReplayFast.packedGroup 6 0x14c4294802506fa16c463280b1009200bc013801504ba102409780171be63704013861917fd00961a58035001e00bc0b18024809b035c01c402580b6089401381db0f662562007c03900de003c02880250a7a2284026823901e60cdc0b6404d801e009c00a8025112a01ec037803500fa01440268225027209e452586a50372355a012c07d004e081c0078225004e01f40e887b3004a170c040805100d6161c6af406b801e0894013807d03a21ecc01285c300a201bc026806b0b0e37b2035c755004a003c112807d004e07443d68e5b0f661d9c3ac8e5f0b8601e4211806b07de34ca03cc02519220122012c08100fa009c037804d001e08942b589f916221eb472f87591cb600941f78a2e804b009c037804d13f201f40fe800f044a2c443d6875900f20b3c01c8025024a047c2658100804b009c1ff8024810301f4037804d001e089401c808713f201e4167861515ae02042818101145d0206013807d001e089458887ad1cbe01e41678245167501e603c802680fb01bc026805b010e018425640318062178c0534061806a2c1c030404d80fa00bc0868056801f01bc04a800f095a016c07b816e801f01bc01c800f006a15d444a88a1005e37bc211809302620132007c06f0102028c04a80910072009c00a8a2f1ea6003c1888193011e15aa048c02700a20a341ef80af012627e40fe80910b0e0fec4fb87b30f7e217c387806516221a1c0f681eb093a09a416881910bb90256043806f00b6171405285c30c26028c02880390bca025421184350112009c6af81ad1a650256043806f00b6171401380a50b86014420e8439015602540c9819b1a65025601385c3010e01bc02d85c5014a014420e84390156028c04a40ab8be2357a052c5c31bda355c0288039004e05f42a6813c812700d40304091804e011c0ac8a2e810301bc0408091095a060c03e89f9108627dc01381fd00720ffc04980d1057e0a7416783f1106a040a04ac0390bca009c1a080888127009c1ff80cd094204cc0658e688123210c02440878072009c00a809b01c1020601a8575014200bc6f5407d866600ca03bc20b177d01d611181c305e2067c08d81670026038c0f2406782fa009a032c589004d018601385351bd9013658381731aad00e601c80610d1e172c0308039009a00d443a8df080c300e4026803502c9013603085c30fc900e6013804d0072019400c81ef002a07c410283fd07be1024033807d02b202dc1a48acf0ec6196c03a803f090d01d601382050bd20454147810280cf012403040659bf217846f8404d8332009c1fe804d005e14d4032801100ce171404080430289019e01380150b5a000c25c88090b9204da032c5c5020d01360cc80351be2177c0248df280770fec37b80a501260f8a01bc4bf012900c607b8de4804f009c0188035803201a2018c03b004e00c42e08047003212b451783f9006a03440e487b310be12bc0da4035808e28bc00c84ad00fa060c1d182a9116e01fa018c03b008e009c0f385cd0076011c0138019006a07bc01b81b707f207fc3d3830700ee023403e8030806b184c01d804700ce009c00c85e5009a33bc01a8cfe809b00ec03380270032019402680870bca011c0488d7b108601d2048c613006b022401f803481130fe40ff87710ede1ed43a4885f0ffa074463181ed107a176c182822b06aa09a41bf84610375021e023805b1b9e37646b780d9097e02aa026c613008e00645468087009a016c69580d901de0fe4211811d1b3901360898031808e184c0188086806b30c40854031951a011c00c81e7001604b45e2804d006a00c422582cf06ee047c1e883b709a62f3a043c1b11c2601cc0058bc51ea6357c095817080cb00ec032802680eb184c709817103fe0aac0a080450136357a032c01903ce019400580071086002c5e281ab008e00fc03a808700fa0e1c7094087808e01f46bd4075808e00640f385530f920f44297821b051209ec1438ebb030218fa01dc03b009227da01dc027003200ec677888b00b500ee013801903ce012422c807501a2043c51785c7026607fc066851907ea01fc26d803b018501d6061803f009e012c2b583110e66000c3d9885f101201d40af8a2e80eb171c09981ff11460ed41c88e02806f28cc0d8403183fe138c354839e804f00dc0188027007317140304027806e171401b8075006600c405d800d000e00cc013804b03d200cc107800d0b923dbc59e8261047e07e41db82db05f5009e107800d007217245108f01056a04d40f18299004d01d60188037009e171406180ba806300dc018802f00660b1401b80310066171402780c308b100c601b85c5080e004401b803108b2172403a85cb056e007424d8087009e15140fb89250a6e342467f813f1a01021e0448d151a1e021c09f8d108113337467f827719c901d601b8407006217240088075008e210c66a8cff02963392043c04719ae343c0a58cea80eb00dc2e581948063083c133820f001a2cf411881e3054617247b785cb002202fc03a81131f02022404380eb029a0e5c36b851301220fe45e2803081d7044c15185c903f2041412b86d70482144c04883f9006102467098e110122382a018c0eb00621c743868dfe806300c40de83a91b2100c66a180311af903ae70e870d1b0901d62e5857500e902fe107800d03c6172459e85cb0022)) (q (ReplayFast.packedGroup 6 0x355c22b81bf10ca144c00f8dee8047005401c8bed086a0c0c21c8c910a263ccc6f74021802a00e40218149013634ba00fc0150002009c6ba8aad1bd9005e09e8d2f1aae010c0308da2802b008400f8015002e17bc0138023145e357c06c84230b82384c16c81028047008400f8027002e07f42f780230ad61cf41804023809e0084013801703fa17bc2c387b30f7e1a1c0f682a3059e0b4c011829d0305008e00b8015009e027c01c85e50c260222010c015013e007c00b85ef000200e42f2807f1af6350c309804f0111007e00a8001003e35ec04f8bf9004e000400b83fb189607f469080b90b2a0d7c011837f048e1d643ab87ad1006202c588868710620f6435f8961044e0c142768549084a10ec315401f97f20084024808b002a009c00f81cf00820564699401f803e009c00b81fd17ea00c40aa80728063009c00b81fd0075008600f8027002a005c0fe85ef145e0fec5fc8311017201041af8bf50b7a0cc41428e18803f009c00a801703fa17bc3098c29145e0b8c3df4015804e005c2f78039002a170c00f856b0042178c470803f008a03b4026817b086a3d3a010c0170bde170c000807f008e27dc01381fd003e15ac716818b1db1007e2e180470072009c00a804f1882171c228804d00da061c013801703fa17bc000807f13ee11bc0994017803201a400b85c30959005e013801900b601a401880d90846005c00f82d30205007e00c81e704a9005e00c80011add003e75e80328003005c027803f000200e42f28027001e170c2b584ab03b6000c3ac884d0f66202400f803300b627e447080650f420d5405e401f8002003c2e1801902a1003e00f85c5000228bc01383fb0002005c0258311009e15ac007819d014600fc07f8021086e328a00fc07b00d6005c027805b004e07f400b804f009600fc07f80a3095604643d0823d0eb2396c1aa830503d60dfc134801f07f6031c01d802300c6347200fcd5f1a66323c05c82130762007c3c7812680f70064035c017009e012c01f80ff014637b46398d2f1aae008601380b907f612ac00180c704261ce43ac8809084a109c21d802107b613dc1878774802f005c03d80d900d63acc02d406b802e01ec06c8027002a1074223841f0002003c03e816b0ab63d3c0e785c50b86144c21c806b03fa019c7058d5f1a6608f40fa8792808b36e40228d6a80fb01ec00b872d01b21074229800f0992071203dc027002e000401c8015085a10d403d81bf00fa02d203dc039086a108c00781cf000620247be8026802f00040078027002e15ac0ce80450006202403d84231ef901ee01c800100f628bc023800f009a107c0b58559010205dc30740818c1200e203dc3df004e000400b800f0b0e1efc03d841d083e05e421c84730afe16ac314853f09363b340408033095a27e40fe84d503da060c16a8132810300e404b80c880f7009c2c387bf07f6000400b842307b2200c75987591cbe15ac0138033095a0fbc4fc4017800200e40138017008e28bc03d8423085a1c0421c842100fb145c240407b8002009c00b8047145e107420f81090872120431484c90fe101e675980ae802f00040078039004e005403c8423086201ec4fc8019095a07f403e8a2f0cea005c29f407d804e0fec27383d880f73acc01740798002003c01c841f021205ac2ac860f02ee1822032c02700322c442564017889a1ae2000c0010b8a005a02fc0d303c1005e0008017090600bc7598483000201f402f4017801e00e400b80651b5e14dc17b80da80cb00e400b843500ca104c1a58d350086000420985cb004b0094013406d809e2ef2032c0010072005c2e5843501b6108c0138d350086005409d40178002005c01c806501b62fb420e8419005e34d4002804f0a623bcc0f085c90c1a183c0fd820b0b961bc432881c30b620bc426f811f024a358401f802701721a7c00f40658002005c01c806501aa00bc30680c1177d01960328bc5006501960f0860d04162f1a000c017006a00e4000803f00ca10e42098a851bea01b46f780471d32126c03c406d804e12842dd4065806a000401f80170072036c6f7803500ca37d425084c700da072a032c53b0071000601a8039069637bc000841d0842108c28986651d4e126c0424001806a0d2c6f78039087200043758df500ca1144250807880cb00d401c80010dd637d40078da3069637bc0a4800306990006032800f006a00046d1834b1bde005c01c8bf91a5e010c03d844d0b8e0b2420886f5150a0d346fa407b804e05f46f640658696003c0324001802e012401c853701b6126424b82f708a6111c00082f50c2101e601386291bd9005e03c80171d32126c03d4079802e013c007802700f2171402f807d1b5e35841ff8437015101f602785c9007e009c03e8d6907fe02046b383a905d9020601c85cb003a357c24d81a680fb009c2558e5f0506009c2438e6d007217941ff85bb1972126c2e5849e80bf00fc01c80271c320ffc03d825300bd01ee3e1802680f300d46f78027006a005c01f8039026216ea00bc225006a00e4013834b002e08c40178dc11bde04c454387b512b1005e5fc801680d7009c6d18ded029205f200bceb3002d019601a80391bde37ac6d18131150e019433282631bda11446ab402582fa382a00bc23906c60dc41de83b3044a00d401c8027002a0d2c01782190daa) (q (ReplayFast.packedGroup 6 0x3c023802700d2018443487491c2a1cdc6af80431bda00645228c288087011c6af800f1c1a172470986ff04a2019c04c81da805300a46ab402b885201ca007c0170056010c14e82a3001e006402380771b9d010e0078019008e373c1678092801f00ac20380ab001e02ac42180470282021c12d40318282000a015c047002e010c01580191bd900ae00b80430056011c6f680311b9d011603587db001a011c16a8e7b00c6023c3928e11011233fa018c00d008e07fc01882a30552384425780971d9a19c467f884b042d010e0578017008e37f40378dad00c2098c0248017010e011c00680ef0e4a013c067841f084210c428584c90926142408f82cf00c900ce00684d901ce3b32003c033000d0036001803f051a01e4006808305a601140468095008e00d40214095808e02540318e10812b011c02587430281023600c80ac808b020c040808d01060034050803f006a025407280c30089025601a809511aa028a04ac019012a376a051c03505a6018c0228e311a16174c5544045808a028c67240a18106003416980190126016a04ac019008a3672041c017015501463aa8da30292000a021c28d01061d54392400d801a338c0288123012a010c6ba40958032016c025803f0145010e028828d015e00440214051809e048c00680a319c500360238d7b001a35bc025808d024235b446a8174801b011c6bd800d000e2a340288d21029635b2044c0c3095e1f840ad85fe80ef07fc018400180c21ed4000405597da015203ac02f1bd901161978082806332ec018404381ea000a016c0a91bea000c00a826b02c500766d180431a5d00560228b07002a00b4050804507be00746f54045805a05a401a8dec805b15d43c48895085a00bc2e5802d00261cbc5e28223094616342e2845a805b08c403b401d803a171c00e85cb0226170c02380510a7a19d40228df51d66009c030805b0f6a0aa401686a0808b1e2429e858a803b37b405080af008a004c19e808903ca172429e801d1786171407880dc803b011419e801d00261cbc1db83b30b921ab40f28b3d08120144251807502da06941e680e301e214442874089808a14f419e86d50c0e225200ec72f008a007437582cb096219bc36887130d61006e54780888013002400d8df6801300246f780270baa3b046ab885d009e02260618cf880130024043c003007e0d2a00dc0610012006c6f786f510aa34ba00dc01b067e35d200dc4dd015237d2004cdf9003637dc00480271aea3a6c26e80b31bea276c6f7401b9bf202246f780871aea12fc00d408787be045c0438df480130b8403080270dea3a6c69781b31bde025467c88d50292012c6e08ee51dba051c1c58008810f37b40138ec107520fe46f78087025202540fd8d750aa633e2042cdef1bea128404240ab808e37b2000c00102b902a60008110814f000407d40a5800203f201ec0010079028e0008248813f0004114409b80020b9a04bc0010cb1025600083648127000444f409180022142047c00110f102260008580810f000418a408580020632041c00118210206000838880ff00042e8407d800219a203dc0010bf901ce000860480db00042cb406b80020f9a034c0010775019e000862480cb0004436406380021302030c0010815002600482bb03b9017e0218002809b00040c7404b80022272024c5cb1abe000c000803f0fb10116009872f049a017a01dc0010d6500e6000830a806700fc001403180020f4a016ce9b100e1284196402780020daa012c0010fb1008e0e780028043101c019401f8002239200dc0010459005e000847e802b006400d40038ae600060018083000617142e180151bda000c2e280151bde009c20180030b8a0054013801f002e00042248dee802f000c2e285c30041000600080270006171400f83fb0b79000600185c50001000e0128015004e000c4fc802f0066120c023804f145e05f45fc802280070094001802f058a00ca001c015002e028401380031bde011c162885502c611246f64003802a00940138003007e013c02584ab00b6355c0d48d2e8007005400b80a11b4600040138015007204c41048a870cca37b40018451029100962038016800300540008d748047007c012884302ad005e00b85cb0046005c01880af1d66172401f804f005a00046af8d7b1bfa36b4709818905ae085410884b71eaa382a016c03b007e172400085c5005a16b42de8342805b013c01f8001095616b472f84b71eaa38646b08d7d005a3872018c01700461714018403b87f6009a018c0af002200940008a2f033a01fc0c184ab1e0a019c027856b071a172409940258b8a03e2011c017004600fc03c4023802e008c01280310b8a28ba012c051004e05f401c85750b92225421182b700a200bc022803b004901160008467039500ee001840f03960d3424d8e470026054a011c051002e000401c80230aea225415b84230b9200c46c48e351c6e13e471c4023804e037c0be8072804300546f64017802e005401c8021008e170c6f789f9004601440018131150d008e00a8021008e37bc00081851bd5008600a8ded0042008c018c05100cd008e00a8da2804300546f58139000600540008185021637ba00bc03f002a000401c801f1bd6005c45084351dee065a00bc01f002a005a00fc01513f2170c0008d751bda00846d18023027a) (ReplayFast.packedGroup 5 0x1c0018013001633bc02d80050002009c00b85870019000600080031ba2004c0034003800200540e6802f00122fe4008800319aa33740208080800700040088003001a07340178009001e2fe41fd804d010200e425d816101e900460278011000700040e6802f0012170c00a8bf90006022c025806100821d2466a827d0f31000e00081cd005e0024007801517f2009c00b8cdd1a3a01c4001401780d63a4c00b83f5118e00ea00bc45107e612dc57b8674802b230c025400f80022fe40078d6103aa012a007c04f001e171c008c0250019003e00081cd005e00240078e1d05b200446b0804f011e13aa008c0011c3a003c0e6802f00122fe40ea836d006e157a007c001039a2fe469a802f001201843da81ff03a2003c006807300ba30c2007c001039a00bc00485ef17f234d403d8e171afa00446b0804f08a2030c02a800e802300045fc81d50005003e38886750c4e2bf429f4009800600240078029004e1d5415c8d2f19f2081c02c400f8eaa04f2004c0011bde00246f5800f1b46146c035807d014e37d2007c0111be237e409880a500590026007800d00122a3c012400f801e00446f88d2f18820142007c00f1bea00546fc801900d63a4c250809b049e006a007c015002237c439082bf118a0e2c0078113068e171c379846a802b00446f8801500a6005a00cc0011bdd00460088bf91a5d004602985e5000210a43d880850852007c04888a900d9003e04b8cf8801b000400680750022004c5e2800f00050046008813900610036006801d1abe006401385d5035d007675e800d003300646e78cff03fa009c00180591a6500364458d5f004e17540068002801f357c006c0411b5a1d546994001908600045fc80228003011c75e800d003200040078d2b0056373a007c00d001e3af40408027007e030c1e0801c801f011c75e8d3300f6000675e800f1a6e017c6d8809d000100360108ebd01560034010c5c5000100760078d030056335200bc01d000500360078df1005634ba000c00d002e011c6fe8033004237b400c800100b500860198017008e00340108dfc8067005c023800f1c1a00cc69988d519fe2d9c04f8dce8067005c023800f1c1a1cdc0298429006637b400c8dcf0e8207fc03f4033808e005c0078e0d0852383c0068dfd077200f46e7817f19fd003600b800f008e0a34021800d0b92015c0138b67100e38346998429018a053a006c017008e37b401a8043002e003400c828d008e384c0228dce801b0034146804709b23b34019872500ca0b3c08f80e91789010e00b8043001e011c7068e9910aa126c0488d328087005c0238e0f002e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32120 : (runProg 6 (evenMask 217) (s32120,get4 s32120 0) p32120).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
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
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1572 := (m.sepC 30 (by decide))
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
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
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
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4289 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4473 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4585 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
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
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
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
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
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
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6247 := (m.poolC false [10, 20] [63] 0 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 20] [63] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 20] [63] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6451 := (m.poolC false [20, 24] [63] 0 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6459 := (m.poolC false [20, 34] [63] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6473 := (m.poolC false [20, 53] [15] 0 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6479 := (m.poolC false [20, 54] [63] 0 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6487 := (m.poolC false [20, 58] [63] 0 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h34 h50 h51 h52 h57 h67 h73 h74 h85 h101 h115
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := posOk (f:=f) (i:=101) ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mpr h101)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u98 := (R u34 Z1712 34)
  have u37 := (R u101 Z1871 101)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u115 (R u113 Z2506 113) 115)
  have u117 := (R u115 (R u113 Z2511 113) 115)
  have u121 := (R u115 (R u113 Z2512 113) 115)
  have u97 := (R u115 (R u113 Z2513 113) 115)
  have u81 := (R u115 (R u113 Z2514 113) 115)
  have u116 := (R u52 Z2628 52)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s32120 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z3632,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u52 Z996 52),Z5110,(R u52 Z996 52),(R u52 Z996 52)⟩,⟨Z1851,Z5958,Z1851,Z1851⟩,⟨Z2774,(R (R Z7638 u21 21) u85 85),Z2774,Z2774⟩⟩,⟨⟨Z295,Z3854,Z295,Z295⟩,⟨(R u96 Z1238 96),Z5260,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2076 112),Z6444,(R u112 Z2076 112),(R u112 Z2076 112)⟩,(R (R Z3021 u51 51) u57 57)⟩,⟨⟨Z518,Z4585,Z518,Z518⟩,⟨Z1412,Z5413,Z1412,Z1412⟩,⟨(R u112 Z2274 112),(R (R Z6822 u21 21) u85 85),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3226⟩,⟨⟨(R u74 Z714 74),Z4929,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u32 Z1578 32),Z5713,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2430 112),(R (R Z7339 u21 21) u85 85),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3427⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3684,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨(R Z1040 u116 116),Z5148,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R (R u101 (R Z1923 u97 97) 101) u117 117),Z6040,(R (R u101 (R Z1923 u97 97) 101) u117 117),(R (R u101 (R Z1923 u97 97) 101) u117 117)⟩,⟨Z2801,(R (R Z7678 u21 21) u85 85),Z2801,Z2801⟩⟩,⟨⟨(R Z323 u3 3),Z3875,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R (R (R Z1306 u73 73) u81 81) u121 121),Z5292,(R (R (R Z1306 u73 73) u81 81) u121 121),(R (R (R Z1306 u73 73) u81 81) u121 121)⟩,⟨(R u34 Z2144 34),(R (R Z6478 u21 21) u85 85),(R u34 Z2144 34),(R u34 Z2144 34)⟩,(R u52 Z3067 52)⟩,⟨⟨(R Z563 u67 67),Z4751,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u96 Z1452 96),Z5529,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R Z2319 u37 37),(R (R Z6920 u21 21) u85 85),(R Z2319 u37 37),(R Z2319 u37 37)⟩,Z3264⟩,⟨⟨Z763,Z4999,Z763,Z763⟩,⟨(R u32 Z1628 32),Z5759,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2473 112),Z7409,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3455⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3758,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1146 u85 85),Z5183,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R Z1999 u37 37),Z6160,(R Z1999 u37 37),(R Z1999 u37 37)⟩,⟨Z2840,Z7728,Z2840,Z2840⟩⟩,⟨⟨Z365,Z4017,Z365,Z365⟩,⟨(R u74 Z1347 74),Z5339,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2212,Z6596,Z2212,Z2212⟩,Z3121⟩,⟨⟨Z628,Z4797,Z628,Z628⟩,⟨(R Z1513 u85 85),Z5566,(R Z1513 u85 85),(R Z1513 u85 85)⟩,⟨(R u48 Z2349 48),Z7055,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3324⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5043,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1650 96),Z5787,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u115 (R u113 Z2612 113) 115),(R (R Z7489 u21 21) u85 85),(R u115 (R u113 Z2612 113) 115),(R u115 (R u113 Z2612 113) 115)⟩,Z3506⟩⟩,⟨⟨⟨Z262,Z3800,Z262,Z262⟩,⟨(R Z1198 u85 85),Z5217,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u48 Z2038 48),Z6308,(R u48 Z2038 48),(R u48 Z2038 48)⟩,(R (R Z2970 u50 50) u57 57)⟩,⟨⟨(R u74 Z496 74),Z4289,(R u74 Z496 74),(R u74 Z496 74)⟩,⟨Z1390,Z5379,Z1390,Z1390⟩,⟨Z2237,Z6741,Z2237,Z2237⟩,Z3179⟩,⟨⟨Z659,Z4903,Z659,Z659⟩,⟨(R u96 Z1546 96),Z5660,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2387 112),(R (R Z7111 u21 21) u85 85),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3359⟩,⟨⟨(R (R Z932 u81 81) u114 114),Z5071,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨Z1770,Z5842,Z1770,Z1770⟩,⟨(R u49 Z2686 49),Z7535,(R u49 Z2686 49),(R u49 Z2686 49)⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3641,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1010,Z5132,Z1010,Z1010⟩,⟨(R (R Z1867 u98 98) u116 116),(R (R Z5981 u21 21) u85 85),(R (R Z1867 u98 98) u116 116),(R (R Z1867 u98 98) u116 116)⟩,⟨(R (R Z2781 u114 114) u117 117),(R (R Z7642 u21 21) u85 85),(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩⟩,⟨⟨Z299,Z3858,Z299,Z299⟩,⟨(R u96 Z1245 96),Z5264,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R Z6452 u21 21) u85 85),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,Z3031⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4681,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1420 32),Z5426,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u112 Z2281 112),(R (R Z6827 u21 21) u85 85),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3234⟩,⟨⟨Z735,Z4935,Z735,Z735⟩,⟨(R u32 Z1582 32),Z5728,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2434 112),Z7344,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3433⟩⟩,⟨⟨⟨Z180,Z3703,Z180,Z180⟩,⟨Z1114,Z5152,Z1114,Z1114⟩,⟨(R u34 Z1943 34),(R (R Z6056 u21 21) u85 85),(R u34 Z1943 34),(R u34 Z1943 34)⟩,⟨(R Z2810 u51 51),(R (R Z7682 u21 21) u85 85),(R Z2810 u51 51),(R Z2810 u51 51)⟩⟩,⟨⟨Z334,Z3879,Z334,Z334⟩,⟨Z1316,Z5303,Z1316,Z1316⟩,⟨(R u74 Z2166 74),(R (R Z6484 u21 21) u85 85),(R u74 Z2166 74),(R u74 Z2166 74)⟩,Z3094⟩,⟨⟨Z590,Z4763,Z590,Z590⟩,⟨Z1466,Z5539,Z1466,Z1466⟩,⟨(R u101 Z2329 101),Z6939,(R u101 Z2329 101),(R u101 Z2329 101)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z768,Z5013,Z768,Z768⟩,⟨(R u32 Z1633 32),Z5765,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2477 112),Z7419,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3762,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1158,Z5188,Z1158,Z1158⟩,⟨(R u101 Z2007 101),(R (R Z6246 u21 21) u85 85),(R u101 Z2007 101),(R u101 Z2007 101)⟩,⟨Z2870,Z7827,Z2870,Z2870⟩⟩,⟨⟨Z378,Z4109,Z378,Z378⟩,⟨(R u74 Z1352 74),Z5359,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨Z2219,Z6684,Z2219,Z2219⟩,(R Z3131 u57 57)⟩,⟨⟨Z638,Z4848,Z638,Z638⟩,⟨(R Z1517 u85 85),Z5576,(R Z1517 u85 85),(R Z1517 u85 85)⟩,⟨(R u48 Z2359 48),Z7067,(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3328⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5058,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u96 Z1654 96),Z5815,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u115 (R u113 Z2616 113) 115),Z7499,(R u115 (R u113 Z2616 113) 115),(R u115 (R u113 Z2616 113) 115)⟩,Z3531⟩⟩,⟨⟨⟨(R Z269 u2 2),Z3821,(R Z269 u2 2),(R Z269 u2 2)⟩,⟨(R u32 Z1203 32),Z5227,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u48 Z2045 48),(R (R Z6354 u21 21) u85 85),(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z2988⟩,⟨⟨(R u74 Z500 74),Z4405,(R u74 Z500 74),(R u74 Z500 74)⟩,⟨Z1398,Z5391,Z1398,Z1398⟩,⟨Z2241,Z6788,Z2241,Z2241⟩,Z3184⟩,⟨⟨(R Z666 u73 73),Z4914,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u96 Z1556 96),Z5671,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2402 48),(R (R Z7116 u21 21) u85 85),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3380⟩,⟨⟨Z941,Z5080,Z941,Z941⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5858,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨Z2737,Z7566,Z2737,Z2737⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3647,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1021,Z5140,Z1021,Z1021⟩,⟨(R u101 Z1899 101),Z6012,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R Z2786 u114 114),(R (R Z7657 u21 21) u85 85),(R Z2786 u114 114),(R Z2786 u114 114)⟩⟩,⟨⟨Z309,Z3863,Z309,Z309⟩,⟨(R Z1275 u9 9),Z5269,(R Z1275 u9 9),(R Z1275 u9 9)⟩,⟨(R (R Z2130 u97 97) u121 121),(R (R Z6460 u21 21) u85 85),(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,(R u115 Z3042 115)⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4733,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1431 32),Z5480,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2292,Z6865,Z2292,Z2292⟩,Z3249⟩,⟨⟨Z739,Z4942,Z739,Z739⟩,⟨(R u96 Z1602 96),Z5743,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2456 48),Z7379,(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3439⟩⟩,⟨⟨⟨Z186,Z3710,Z186,Z186⟩,⟨Z1134,Z5164,Z1134,Z1134⟩,⟨(R u101 Z1958 101),Z6112,(R u101 Z1958 101),(R u101 Z1958 101)⟩,⟨(R u115 Z2820 115),(R (R Z7686 u21 21) u85 85),(R u115 Z2820 115),(R u115 Z2820 115)⟩⟩,⟨⟨(R Z349 u67 67),Z3884,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u74 Z1336 74),Z5309,(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨(R u74 Z2178 74),(R (R Z6488 u21 21) u85 85),(R u74 Z2178 74),(R u74 Z2178 74)⟩,(R Z3103 u116 116)⟩,⟨⟨Z600,Z4774,Z600,Z600⟩,⟨(R Z1490 u21 21),Z5544,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u101 Z2335 101),(R (R Z6971 u21 21) u85 85),(R u101 Z2335 101),(R u101 Z2335 101)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z774,Z5019,Z774,Z774⟩,⟨(R u32 Z1642 32),Z5775,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2481 112),(R (R Z7429 u21 21) u85 85),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3493⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3767,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R Z1172 u21 21),Z5197,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨(R u101 Z2016 101),Z6268,(R u101 Z2016 101),(R u101 Z2016 101)⟩,(R Z2891 u116 116)⟩,⟨⟨Z385,Z4197,Z385,Z385⟩,⟨Z1371,Z5368,Z1371,Z1371⟩,⟨Z2227,Z6698,Z2227,Z2227⟩,(R (R Z3153 u117 117) u121 121)⟩,⟨⟨(R Z644 u9 9),Z4861,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u32 Z1522 32),Z5586,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2363 48),(R (R Z7083 u21 21) u85 85),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3337⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z5062,(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,⟨(R u96 Z1658 96),Z5825,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u52 Z2646 52),(R (R Z7505 u21 21) u85 85),(R u52 Z2646 52),(R u52 Z2646 52)⟩,Z3539⟩⟩,⟨⟨⟨Z281,Z3829,Z281,Z281⟩,⟨(R u32 Z1216 32),Z5242,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2061 112),(R (R Z6402 u21 21) u85 85),(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R (R Z2996 u114 114) u121 121)⟩,⟨⟨(R u74 Z504 74),Z4457,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1403,Z5397,Z1403,Z1403⟩,⟨(R u48 Z2248 48),Z6795,(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3193⟩,⟨⟨Z671,Z4919,Z671,Z671⟩,⟨(R u96 Z1560 96),Z5695,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2406 48),Z7311,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3393⟩,⟨⟨Z967,Z5086,Z967,Z967⟩,⟨(R u115 Z1808 115),Z5865,(R u115 Z1808 115),(R u115 Z1808 115)⟩,⟨Z2748,(R (R Z7573 u21 21) u85 85),Z2748,Z2748⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨Z159,Z3675,Z159,Z159⟩,⟨Z1036,Z5144,Z1036,Z1036⟩,⟨(R (R u101 (R Z1918 u97 97) 101) u117 117),Z6026,(R (R u101 (R Z1918 u97 97) 101) u117 117),(R (R u101 (R Z1918 u97 97) 101) u117 117)⟩,⟨Z2791,(R (R Z7669 u21 21) u85 85),Z2791,Z2791⟩⟩,⟨⟨Z316,Z3869,Z316,Z316⟩,⟨Z1281,Z5273,Z1281,Z1281⟩,⟨(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R Z6473 u21 21) u85 85),(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z2135 u73 73) u97 97) u121 121)⟩,(R Z3048 u121 121)⟩,⟨⟨Z557,Z4743,Z557,Z557⟩,⟨(R u96 Z1445 96),Z5505,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2311,Z6887,Z2311,Z2311⟩,Z3258⟩,⟨⟨Z748,Z4978,Z748,Z748⟩,⟨(R u96 Z1606 96),Z5747,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2462 48),Z7396,(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3447⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3724,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨(R Z1142 u85 85),Z5174,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1977,(R (R Z6122 u21 21) u85 85),Z1977,Z1977⟩,⟨(R u115 Z2830 115),Z7703,(R u115 Z2830 115),(R u115 Z2830 115)⟩⟩,⟨⟨Z354,Z3981,Z354,Z354⟩,⟨Z1340,Z5335,Z1340,Z1340⟩,⟨Z2203,Z6516,Z2203,Z2203⟩,Z3109⟩,⟨⟨Z618,Z4789,Z618,Z618⟩,⟨Z1504,Z5560,Z1504,Z1504⟩,⟨(R u101 Z2339 101),(R (R Z6978 u21 21) u85 85),(R u101 Z2339 101),(R u101 Z2339 101)⟩,Z3320⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5036,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1646 96),Z5780,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2485 112),(R (R Z7433 u21 21) u85 85),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3500⟩⟩,⟨⟨⟨Z251,Z3774,Z251,Z251⟩,⟨Z1193,Z5205,Z1193,Z1193⟩,⟨Z2021,Z6290,Z2021,Z2021⟩,Z2959⟩,⟨⟨Z401,Z4237,Z401,Z401⟩,⟨Z1380,Z5374,Z1380,Z1380⟩,⟨Z2231,Z6732,Z2231,Z2231⟩,Z3158⟩,⟨⟨Z652,Z4875,Z652,Z652⟩,⟨(R u32 Z1532 32),Z5649,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2377 112),Z7105,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3352⟩,⟨⟨Z923,Z5067,Z923,Z923⟩,⟨(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50),Z5834,(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50)⟩,⟨(R u52 (R (R Z2650 u50 50) u51 51) 52),(R (R Z7510 u21 21) u85 85),(R u52 (R (R Z2650 u50 50) u51 51) 52),(R u52 (R (R Z2650 u50 50) u51 51) 52)⟩,Z3557⟩⟩,⟨⟨⟨Z288,Z3842,Z288,Z288⟩,⟨(R u96 Z1229 96),Z5253,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2070 112),Z6416,(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3005⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z4509,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨Z1408,Z5406,Z1408,Z1408⟩,⟨(R u48 Z2260 48),(R (R Z6806 u21 21) u85 85),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3208⟩,⟨⟨(R Z697 u10 10),Z4924,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u32 Z1574 32),Z5706,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2410 48),(R (R Z7332 u21 21) u85 85),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3399⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z5100,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨(R u52 (R u34 Z1821 34) 52),Z5872,(R u52 (R u34 Z1821 34) 52),(R u52 (R u34 Z1821 34) 52)⟩,⟨(R Z2755 u50 50),(R (R Z7577 u21 21) u85 85),(R Z2755 u50 50),(R Z2755 u50 50)⟩,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33),Z3633,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33)⟩,⟨(R u52 Z998 52),Z5116,(R u52 Z998 52),(R u52 Z998 52)⟩,⟨Z1853,Z5966,Z1853,Z1853⟩,⟨Z2775,(R (R Z7639 u21 21) u85 85),Z2775,Z2775⟩⟩,⟨⟨Z296,Z3855,Z296,Z296⟩,⟨(R u96 Z1241 96),Z5261,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2083,(R (R Z6449 u21 21) u85 85),Z2083,Z2083⟩,(R (R Z3023 u51 51) u57 57)⟩,⟨⟨Z519,Z4633,Z519,Z519⟩,⟨Z1413,Z5414,Z1413,Z1413⟩,⟨(R u112 Z2275 112),(R (R Z6824 u21 21) u85 85),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3228⟩,⟨⟨(R u74 Z715 74),Z4930,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u32 Z1579 32),Z5714,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2431 112),(R (R Z7340 u21 21) u85 85),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3428⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3697,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R Z1041 u116 116),Z5149,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨Z1924,Z6044,Z1924,Z1924⟩,⟨Z2807,(R (R Z7679 u21 21) u85 85),Z2807,Z2807⟩⟩,⟨⟨(R Z325 u3 3),Z3876,(R Z325 u3 3),(R Z325 u3 3)⟩,⟨Z1307,Z5293,Z1307,Z1307⟩,⟨(R u34 Z2150 34),(R (R Z6479 u21 21) u85 85),(R u34 Z2150 34),(R u34 Z2150 34)⟩,Z3075⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z4752,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R u96 Z1456 96),Z5534,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u101 Z2326 101),Z6923,(R u101 Z2326 101),(R u101 Z2326 101)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z765,Z5000,Z765,Z765⟩,⟨(R u32 Z1629 32),Z5760,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2474 112),(R (R Z7411 u21 21) u85 85),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3456⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3759,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1147,Z5184,Z1147,Z1147⟩,⟨Z2002,Z6162,Z2002,Z2002⟩,⟨(R u52 Z2841 52),Z7731,(R u52 Z2841 52),(R u52 Z2841 52)⟩⟩,⟨⟨Z366,Z4033,Z366,Z366⟩,⟨Z1348,Z5352,Z1348,Z1348⟩,⟨Z2214,Z6640,Z2214,Z2214⟩,Z3125⟩,⟨⟨Z632,Z4812,Z632,Z632⟩,⟨(R Z1514 u85 85),Z5573,(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨(R u48 Z2350 48),(R (R Z7056 u21 21) u85 85),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3325⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5052,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1651 96),Z5788,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u115 (R u113 Z2613 113) 115),Z7490,(R u115 (R u113 Z2613 113) 115),(R u115 (R u113 Z2613 113) 115)⟩,Z3508⟩⟩,⟨⟨⟨Z263,Z3810,Z263,Z263⟩,⟨Z1199,Z5221,Z1199,Z1199⟩,⟨(R u48 Z2039 48),Z6336,(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R (R Z2971 u50 50) u57 57)⟩,⟨⟨(R u74 Z497 74),Z4301,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1394,Z5380,Z1394,Z1394⟩,⟨Z2238,(R (R Z6767 u21 21) u85 85),Z2238,Z2238⟩,Z3180⟩,⟨⟨Z660,Z4904,Z660,Z660⟩,⟨(R u96 Z1547 96),Z5666,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2388 112),(R (R Z7113 u21 21) u85 85),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3372⟩,⟨⟨(R (R Z933 u81 81) u114 114),Z5072,(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨(R (R Z1787 u3 3) u33 33),Z5848,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u49 Z2692 49),Z7537,(R u49 Z2692 49),(R u49 Z2692 49)⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3642,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1016,Z5133,Z1016,Z1016⟩,⟨(R (R Z1868 u98 98) u116 116),(R (R Z5982 u21 21) u85 85),(R (R Z1868 u98 98) u116 116),(R (R Z1868 u98 98) u116 116)⟩,⟨(R (R Z2782 u114 114) u117 117),(R (R Z7653 u21 21) u85 85),(R (R Z2782 u114 114) u117 117),(R (R Z2782 u114 114) u117 117)⟩⟩,⟨⟨Z300,Z3859,Z300,Z300⟩,⟨(R u96 Z1247 96),Z5265,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R Z6457 u21 21) u85 85),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,Z3032⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4709,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1425 32),Z5430,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 Z2285 112),(R (R Z6828 u21 21) u85 85),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3235⟩,⟨⟨Z736,Z4936,Z736,Z736⟩,⟨(R u96 Z1599 96),Z5731,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2435 112),Z7346,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3434⟩⟩,⟨⟨⟨Z181,Z3704,Z181,Z181⟩,⟨(R Z1119 u21 21),Z5153,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨(R Z1948 u37 37),Z6084,(R Z1948 u37 37),(R Z1948 u37 37)⟩,⟨(R Z2813 u51 51),(R (R Z7683 u21 21) u85 85),(R Z2813 u51 51),(R Z2813 u51 51)⟩⟩,⟨⟨Z346,Z3880,Z346,Z346⟩,⟨(R Z1331 u10 10),Z5304,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨Z2168,(R (R Z6485 u21 21) u85 85),Z2168,Z2168⟩,(R Z3099 u116 116)⟩,⟨⟨(R Z591 u10 10),Z4767,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨Z1476,Z5540,Z1476,Z1476⟩,⟨(R u101 Z2330 101),(R (R Z6947 u21 21) u85 85),(R u101 Z2330 101),(R u101 Z2330 101)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z771,Z5014,Z771,Z771⟩,⟨(R u32 Z1636 32),Z5768,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2478 112),(R (R Z7423 u21 21) u85 85),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3488⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z3763,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1167,Z5189,Z1167,Z1167⟩,⟨Z2010,(R (R Z6247 u21 21) u85 85),Z2010,Z2010⟩,⟨(R Z2887 u116 116),Z7849,(R Z2887 u116 116),(R Z2887 u116 116)⟩⟩,⟨⟨Z379,Z4117,Z379,Z379⟩,⟨(R u74 Z1353 74),Z5360,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2224,Z6686,Z2224,Z2224⟩,Z3141⟩,⟨⟨(R Z639 u9 9),Z4854,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R Z1518 u85 85),Z5581,(R Z1518 u85 85),(R Z1518 u85 85)⟩,⟨(R u48 Z2360 48),Z7069,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3331⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5059,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u96 Z1655 96),Z5816,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u115 (R u113 Z2617 113) 115),Z7500,(R u115 (R u113 Z2617 113) 115),(R u115 (R u113 Z2617 113) 115)⟩,Z3533⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3823,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨(R u32 Z1206 32),Z5230,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2048 48),(R (R Z6355 u21 21) u85 85),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z2991⟩,⟨⟨(R u74 Z501 74),Z4409,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1400,Z5393,Z1400,Z1400⟩,⟨Z2242,Z6789,Z2242,Z2242⟩,Z3189⟩,⟨⟨(R Z667 u73 73),Z4915,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u96 Z1557 96),Z5679,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2403 48),(R (R Z7117 u21 21) u85 85),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3384⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z5081,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨Z1796,Z5859,Z1796,Z1796⟩,⟨Z2742,(R (R Z7567 u21 21) u85 85),Z2742,Z2742⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3649,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1023,Z5141,Z1023,Z1023⟩,⟨(R u101 Z1901 101),Z6018,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2787,(R (R Z7658 u21 21) u85 85),Z2787,Z2787⟩⟩,⟨⟨Z310,Z3864,Z310,Z310⟩,⟨(R (R Z1278 u9 9) u57 57),Z5270,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨(R (R Z2131 u73 73) u97 97),(R (R Z6465 u21 21) u85 85),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,(R u115 Z3043 115)⟩,⟨⟨Z544,Z4734,Z544,Z544⟩,⟨(R u32 Z1432 32),Z5487,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2295,Z6866,Z2295,Z2295⟩,Z3250⟩,⟨⟨Z740,Z4946,Z740,Z740⟩,⟨(R u96 Z1603 96),Z5744,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2457 48),Z7381,(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3443⟩⟩,⟨⟨⟨Z187,Z3713,Z187,Z187⟩,⟨Z1138,Z5167,Z1138,Z1138⟩,⟨(R u101 Z1959 101),Z6114,(R u101 Z1959 101),(R u101 Z1959 101)⟩,⟨Z2821,(R (R Z7687 u21 21) u85 85),Z2821,Z2821⟩⟩,⟨⟨(R Z351 u67 67),Z3885,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨Z1337,Z5330,Z1337,Z1337⟩,⟨(R u74 Z2181 74),(R (R Z6489 u21 21) u85 85),(R u74 Z2181 74),(R u74 Z2181 74)⟩,(R Z3104 u116 116)⟩,⟨⟨(R u74 Z605 74),Z4775,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1498,Z5547,Z1498,Z1498⟩,⟨(R u101 Z2336 101),(R (R Z6973 u21 21) u85 85),(R u101 Z2336 101),(R u101 Z2336 101)⟩,Z3317⟩,⟨⟨Z775,Z5028,Z775,Z775⟩,⟨(R u96 Z1643 96),Z5776,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2482 112),(R (R Z7430 u21 21) u85 85),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3495⟩⟩,⟨⟨⟨Z247,Z3769,Z247,Z247⟩,⟨Z1180,Z5198,Z1180,Z1180⟩,⟨(R u101 Z2017 101),Z6274,(R u101 Z2017 101),(R u101 Z2017 101)⟩,(R Z2892 u116 116)⟩,⟨⟨Z391,Z4205,Z391,Z391⟩,⟨Z1374,Z5369,Z1374,Z1374⟩,⟨Z2228,Z6708,Z2228,Z2228⟩,(R Z3155 u117 117)⟩,⟨⟨Z646,Z4862,Z646,Z646⟩,⟨(R u32 Z1523 32),Z5597,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2364 48),Z7090,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3339⟩,⟨⟨(R (R Z907 u2 2) u50 50),Z5063,(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,⟨(R u34 Z1723 34),Z5827,(R u34 Z1723 34),(R u34 Z1723 34)⟩,⟨(R u52 Z2647 52),(R (R Z7507 u21 21) u85 85),(R u52 Z2647 52),(R u52 Z2647 52)⟩,Z3542⟩⟩,⟨⟨⟨Z283,Z3830,Z283,Z283⟩,⟨(R u32 Z1218 32),Z5247,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2064 112),(R (R Z6403 u21 21) u85 85),(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R (R Z2997 u114 114) u121 121)⟩,⟨⟨(R u74 Z505 74),Z4473,(R u74 Z505 74),(R u74 Z505 74)⟩,⟨Z1405,Z5401,Z1405,Z1405⟩,⟨(R u48 Z2249 48),Z6799,(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3202⟩,⟨⟨Z679,Z4921,Z679,Z679⟩,⟨(R u96 Z1561 96),Z5696,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2407 48),Z7313,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3394⟩,⟨⟨(R u115 Z969 115),Z5088,(R u115 Z969 115),(R u115 Z969 115)⟩,⟨(R (R Z1813 u67 67) u97 97),Z5869,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨Z2749,(R (R Z7574 u21 21) u85 85),Z2749,Z2749⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨Z160,Z3677,Z160,Z160⟩,⟨(R Z1037 u116 116),Z5145,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u101 (R Z1919 u97 97) 101),Z6030,(R u101 (R Z1919 u97 97) 101),(R u101 (R Z1919 u97 97) 101)⟩,⟨Z2795,(R (R Z7670 u21 21) u85 85),Z2795,Z2795⟩⟩,⟨⟨Z320,Z3870,Z320,Z320⟩,⟨(R (R Z1302 u81 81) u121 121),Z5274,(R (R Z1302 u81 81) u121 121),(R (R Z1302 u81 81) u121 121)⟩,⟨Z2136,(R (R Z6474 u21 21) u85 85),Z2136,Z2136⟩,Z3052⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z4744,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R u96 Z1446 96),Z5508,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2314,Z6888,Z2314,Z2314⟩,Z3260⟩,⟨⟨Z749,Z4992,Z749,Z749⟩,⟨(R u96 Z1607 96),Z5749,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2466 48),Z7398,(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3451⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3733,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R Z1143 u85 85),Z5178,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z1995,(R (R Z6124 u21 21) u85 85),Z1995,Z1995⟩,⟨(R u115 Z2831 115),Z7714,(R u115 Z2831 115),(R u115 Z2831 115)⟩⟩,⟨⟨Z357,Z3985,Z357,Z357⟩,⟨(R u74 Z1341 74),Z5336,(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨Z2204,Z6532,Z2204,Z2204⟩,Z3115⟩,⟨⟨Z621,Z4791,Z621,Z621⟩,⟨Z1505,Z5562,Z1505,Z1505⟩,⟨Z2340,(R (R Z6979 u21 21) u85 85),Z2340,Z2340⟩,Z3321⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5038,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1647 96),Z5784,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2487 112),Z7457,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3501⟩⟩,⟨⟨⟨Z256,Z3793,Z256,Z256⟩,⟨(R Z1195 u85 85),Z5208,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2028,(R (R Z6301 u21 21) u85 85),Z2028,Z2028⟩,Z2962⟩,⟨⟨Z403,Z4241,Z403,Z403⟩,⟨Z1381,Z5376,Z1381,Z1381⟩,⟨Z2233,Z6733,Z2233,Z2233⟩,Z3163⟩,⟨⟨Z653,Z4885,Z653,Z653⟩,⟨(R u32 Z1533 32),Z5657,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2378 112),Z7106,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3353⟩,⟨⟨Z926,Z5068,Z926,Z926⟩,⟨(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50),Z5837,(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50)⟩,⟨(R u52 (R (R Z2651 u50 50) u51 51) 52),(R (R Z7511 u21 21) u85 85),(R u52 (R (R Z2651 u50 50) u51 51) 52),(R u52 (R (R Z2651 u50 50) u51 51) 52)⟩,Z3559⟩⟩,⟨⟨⟨Z289,Z3847,Z289,Z289⟩,⟨(R u96 Z1232 96),Z5256,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2071 112),Z6424,(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3006⟩,⟨⟨(R u74 (R Z509 u73 73) 74),Z4557,(R u74 (R Z509 u73 73) 74),(R u74 (R Z509 u73 73) 74)⟩,⟨Z1409,Z5408,Z1409,Z1409⟩,⟨(R u48 Z2261 48),Z6811,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3210⟩,⟨⟨(R u74 Z702 74),Z4925,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u32 Z1575 32),Z5707,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2411 48),(R (R Z7334 u21 21) u85 85),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3422⟩,⟨⟨Z989,Z5101,Z989,Z989⟩,⟨(R u34 Z1822 34),Z5879,(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨(R Z2756 u50 50),Z7628,(R Z2756 u50 50),(R Z2756 u50 50)⟩,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3637,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u52 Z999 52),Z5122,(R u52 Z999 52),(R u52 Z999 52)⟩,⟨(R (R Z1865 u98 98) u116 116),Z5978,(R (R Z1865 u98 98) u116 116),(R (R Z1865 u98 98) u116 116)⟩,⟨Z2776,(R (R Z7640 u21 21) u85 85),Z2776,Z2776⟩⟩,⟨⟨Z297,Z3856,Z297,Z297⟩,⟨(R u96 Z1242 96),Z5262,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2084,(R (R Z6450 u21 21) u85 85),Z2084,Z2084⟩,(R (R Z3025 u51 51) u57 57)⟩,⟨⟨Z522,Z4645,Z522,Z522⟩,⟨(R u32 Z1414 32),Z5415,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u112 Z2279 112),(R (R Z6825 u21 21) u85 85),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3232⟩,⟨⟨Z721,Z4932,Z721,Z721⟩,⟨(R u32 Z1580 32),Z5720,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2432 112),(R (R Z7341 u21 21) u85 85),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3430⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3699,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨Z1095,Z5150,Z1095,Z1095⟩,⟨(R u34 Z1937 34),(R (R Z6053 u21 21) u85 85),(R u34 Z1937 34),(R u34 Z1937 34)⟩,⟨(R Z2808 u51 51),(R (R Z7680 u21 21) u85 85),(R Z2808 u51 51),(R Z2808 u51 51)⟩⟩,⟨⟨(R Z326 u3 3),Z3877,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨Z1309,Z5298,Z1309,Z1309⟩,⟨(R Z2159 u10 10),(R (R Z6480 u21 21) u85 85),(R Z2159 u10 10),(R Z2159 u10 10)⟩,Z3081⟩,⟨⟨Z565,Z4757,Z565,Z565⟩,⟨(R u96 Z1457 96),Z5537,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2327,Z6933,Z2327,Z2327⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z766,Z5001,Z766,Z766⟩,⟨(R u32 Z1631 32),Z5761,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u112 Z2475 112),Z7412,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3760,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z1148,Z5185,Z1148,Z1148⟩,⟨(R u101 Z2004 101),Z6244,(R u101 Z2004 101),(R u101 Z2004 101)⟩,⟨(R u52 Z2847 52),Z7779,(R u52 Z2847 52),(R u52 Z2847 52)⟩⟩,⟨⟨Z372,Z4037,Z372,Z372⟩,⟨(R u74 Z1349 74),Z5353,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨Z2217,Z6650,Z2217,Z2217⟩,(R Z3126 u57 57)⟩,⟨⟨Z633,Z4816,Z633,Z633⟩,⟨Z1515,Z5574,Z1515,Z1515⟩,⟨(R u48 Z2351 48),Z7059,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3326⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5053,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1652 96),Z5801,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u115 (R u113 Z2614 113) 115),Z7492,(R u115 (R u113 Z2614 113) 115),(R u115 (R u113 Z2614 113) 115)⟩,Z3510⟩⟩,⟨⟨⟨Z267,Z3813,Z267,Z267⟩,⟨(R Z1200 u85 85),Z5224,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u48 Z2041 48),Z6340,(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z2984⟩,⟨⟨(R u74 Z498 74),Z4381,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1396,Z5381,Z1396,Z1396⟩,⟨Z2239,(R (R Z6781 u21 21) u85 85),Z2239,Z2239⟩,Z3181⟩,⟨⟨Z664,Z4909,Z664,Z664⟩,⟨(R u96 Z1548 96),Z5668,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2389 112),(R (R Z7114 u21 21) u85 85),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3375⟩,⟨⟨(R (R Z934 u81 81) u114 114),Z5077,(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5849,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨Z2734,Z7538,Z2734,Z2734⟩,Z3569⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3644,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1017,Z5138,Z1017,Z1017⟩,⟨(R Z1869 u116 116),Z5994,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R (R Z2783 u114 114) u117 117),(R (R Z7655 u21 21) u85 85),(R (R Z2783 u114 114) u117 117),(R (R Z2783 u114 114) u117 117)⟩⟩,⟨⟨Z304,Z3860,Z304,Z304⟩,⟨Z1254,Z5266,Z1254,Z1254⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R Z6458 u21 21) u85 85),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,(R u115 Z3034 115)⟩,⟨⟨(R Z535 u9 9),Z4717,(R Z535 u9 9),(R Z535 u9 9)⟩,⟨(R u32 Z1426 32),Z5453,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2286 112),Z6849,(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3236⟩,⟨⟨Z737,Z4938,Z737,Z737⟩,⟨(R u96 Z1600 96),Z5733,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2436 112),Z7363,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3436⟩⟩,⟨⟨⟨Z183,Z3706,Z183,Z183⟩,⟨Z1121,Z5155,Z1121,Z1121⟩,⟨(R u101 Z1953 101),Z6090,(R u101 Z1953 101),(R u101 Z1953 101)⟩,⟨(R u115 Z2818 115),(R (R Z7684 u21 21) u85 85),(R u115 Z2818 115),(R u115 Z2818 115)⟩⟩,⟨⟨(R Z347 u67 67),Z3881,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R Z1333 u10 10),Z5305,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u74 Z2169 74),(R (R Z6486 u21 21) u85 85),(R u74 Z2169 74),(R u74 Z2169 74)⟩,(R Z3100 u116 116)⟩,⟨⟨(R u74 Z593 74),Z4769,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨Z1482,Z5541,Z1482,Z1482⟩,⟨(R u101 Z2332 101),Z6948,(R u101 Z2332 101),(R u101 Z2332 101)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z772,Z5015,Z772,Z772⟩,⟨(R u32 Z1638 32),Z5770,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2479 112),(R (R Z7425 u21 21) u85 85),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3764,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1168,Z5192,Z1168,Z1168⟩,⟨(R u101 Z2014 101),(R (R Z6248 u21 21) u85 85),(R u101 Z2014 101),(R u101 Z2014 101)⟩,⟨(R Z2888 u116 116),Z7851,(R Z2888 u116 116),(R Z2888 u116 116)⟩⟩,⟨⟨Z380,Z4121,Z380,Z380⟩,⟨Z1355,Z5362,Z1355,Z1355⟩,⟨Z2225,Z6692,Z2225,Z2225⟩,Z3147⟩,⟨⟨(R Z640 u9 9),Z4859,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u32 Z1520 32),Z5582,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2361 48),(R (R Z7070 u21 21) u85 85),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3333⟩,⟨⟨Z883,Z5060,Z883,Z883⟩,⟨(R u96 Z1656 96),Z5819,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R (R u115 Z2626 115) u116 116),(R (R Z7501 u21 21) u85 85),(R (R u115 Z2626 115) u116 116),(R (R u115 Z2626 115) u116 116)⟩,Z3534⟩⟩,⟨⟨⟨Z275,Z3825,Z275,Z275⟩,⟨(R u32 Z1209 32),Z5234,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2050 48),Z6384,(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R (R Z2993 u114 114) u121 121)⟩,⟨⟨(R u74 Z502 74),Z4417,(R u74 Z502 74),(R u74 Z502 74)⟩,⟨Z1401,Z5394,Z1401,Z1401⟩,⟨(R u48 Z2243 48),Z6790,(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3191⟩,⟨⟨(R Z669 u73 73),Z4916,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u96 Z1558 96),Z5681,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2404 48),(R (R Z7295 u21 21) u85 85),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3385⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z5082,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨(R u115 Z1797 115),Z5861,(R u115 Z1797 115),(R u115 Z1797 115)⟩,⟨Z2743,(R (R Z7569 u21 21) u85 85),Z2743,Z2743⟩,Z3594⟩⟩⟩,⟨⟨⟨⟨Z141,Z3651,Z141,Z141⟩,⟨Z1027,Z5142,Z1027,Z1027⟩,⟨(R u101 Z1906 101),Z6020,(R u101 Z1906 101),(R u101 Z1906 101)⟩,⟨Z2789,(R (R Z7659 u21 21) u85 85),Z2789,Z2789⟩⟩,⟨⟨Z314,Z3866,Z314,Z314⟩,⟨(R (R Z1279 u9 9) u57 57),Z5271,(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R Z6466 u21 21) u85 85),(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z2133 u73 73) u97 97) u121 121)⟩,Z3044⟩,⟨⟨Z545,Z4737,Z545,Z545⟩,⟨(R u96 Z1440 96),Z5488,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2302,Z6879,Z2302,Z2302⟩,Z3251⟩,⟨⟨Z741,Z4960,Z741,Z741⟩,⟨(R u96 Z1604 96),Z5745,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2458 48),Z7392,(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3445⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3716,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨Z1139,Z5168,Z1139,Z1139⟩,⟨(R u101 Z1960 101),Z6118,(R u101 Z1960 101),(R u101 Z1960 101)⟩,⟨Z2822,Z7698,Z2822,Z2822⟩⟩,⟨⟨(R Z352 u67 67),Z3886,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨Z1338,Z5332,Z1338,Z1338⟩,⟨(R Z2183 u98 98),(R (R Z6490 u21 21) u85 85),(R Z2183 u98 98),(R Z2183 u98 98)⟩,Z3105⟩,⟨⟨(R u74 Z606 74),Z4779,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨Z1499,Z5548,Z1499,Z1499⟩,⟨Z2337,(R (R Z6975 u21 21) u85 85),Z2337,Z2337⟩,Z3318⟩,⟨⟨Z777,Z5029,Z777,Z777⟩,⟨(R u96 Z1644 96),Z5777,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2483 112),(R (R Z7431 u21 21) u85 85),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3496⟩⟩,⟨⟨⟨Z249,Z3771,Z249,Z249⟩,⟨Z1181,Z5202,Z1181,Z1181⟩,⟨(R u101 Z2018 101),Z6278,(R u101 Z2018 101),(R u101 Z2018 101)⟩,Z2946⟩,⟨⟨Z392,Z4213,Z392,Z392⟩,⟨Z1375,Z5370,Z1375,Z1375⟩,⟨Z2229,(R (R Z6719 u21 21) u85 85),Z2229,Z2229⟩,(R (R Z3156 u117 117) u121 121)⟩,⟨⟨Z647,Z4864,Z647,Z647⟩,⟨(R u32 Z1530 32),Z5603,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2375 112),Z7092,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3341⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z5064,(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,⟨(R (R u34 (R Z1733 u33 33) 34) u50 50),Z5832,(R (R u34 (R Z1733 u33 33) 34) u50 50),(R (R u34 (R Z1733 u33 33) 34) u50 50)⟩,⟨(R u52 Z2648 52),(R (R Z7508 u21 21) u85 85),(R u52 Z2648 52),(R u52 Z2648 52)⟩,Z3553⟩⟩,⟨⟨⟨Z286,Z3831,Z286,Z286⟩,⟨(R u32 Z1219 32),Z5248,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2065 112),(R (R Z6404 u21 21) u85 85),(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R Z2998 u114 114)⟩,⟨⟨(R u74 (R Z506 u73 73) 74),Z4497,(R u74 (R Z506 u73 73) 74),(R u74 (R Z506 u73 73) 74)⟩,⟨Z1406,Z5404,Z1406,Z1406⟩,⟨(R u48 Z2254 48),Z6801,(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3206⟩,⟨⟨Z680,Z4922,Z680,Z680⟩,⟨Z1572,Z5702,Z1572,Z1572⟩,⟨(R u48 Z2408 48),(R (R Z7320 u21 21) u85 85),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3395⟩,⟨⟨(R u115 Z971 115),Z5091,(R u115 Z971 115),(R u115 Z971 115)⟩,⟨Z1818,Z5870,Z1818,Z1818⟩,⟨Z2750,(R (R Z7575 u21 21) u85 85),Z2750,Z2750⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨Z161,Z3679,Z161,Z161⟩,⟨(R Z1038 u116 116),Z5146,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R (R u101 (R Z1920 u97 97) 101) u117 117),Z6032,(R (R u101 (R Z1920 u97 97) 101) u117 117),(R (R u101 (R Z1920 u97 97) 101) u117 117)⟩,⟨Z2796,(R (R Z7671 u21 21) u85 85),Z2796,Z2796⟩⟩,⟨⟨(R Z321 u3 3),Z3873,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨(R (R (R Z1304 u73 73) u81 81) u121 121),Z5280,(R (R (R Z1304 u73 73) u81 81) u121 121),(R (R (R Z1304 u73 73) u81 81) u121 121)⟩,⟨(R u34 Z2138 34),(R (R Z6476 u21 21) u85 85),(R u34 Z2138 34),(R u34 Z2138 34)⟩,(R u52 Z3054 52)⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z4745,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R u96 Z1450 96),Z5521,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R Z2316 u37 37),(R (R Z6889 u21 21) u85 85),(R Z2316 u37 37),(R Z2316 u37 37)⟩,Z3261⟩,⟨⟨Z761,Z4994,Z761,Z761⟩,⟨(R u96 Z1608 96),Z5751,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2471 48),(R (R Z7399 u21 21) u85 85),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3452⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3739,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R Z1144 u85 85),Z5179,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z1996,Z6134,Z1996,Z1996⟩,⟨Z2833,Z7724,Z2833,Z2833⟩⟩,⟨⟨Z359,Z3993,Z359,Z359⟩,⟨Z1342,Z5337,Z1342,Z1342⟩,⟨Z2205,Z6574,Z2205,Z2205⟩,Z3119⟩,⟨⟨Z622,Z4793,Z622,Z622⟩,⟨Z1508,Z5563,Z1508,Z1508⟩,⟨(R u101 Z2341 101),(R (R Z6980 u21 21) u85 85),(R u101 Z2341 101),(R u101 Z2341 101)⟩,Z3322⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5039,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1648 96),Z5785,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u49 Z2501 49),Z7483,(R u49 Z2501 49),(R u49 Z2501 49)⟩,Z3503⟩⟩,⟨⟨⟨Z257,Z3794,Z257,Z257⟩,⟨(R Z1196 u85 85),Z5211,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u48 Z2032 48),(R (R Z6302 u21 21) u85 85),(R u48 Z2032 48),(R u48 Z2032 48)⟩,(R (R Z2967 u50 50) u57 57)⟩,⟨⟨Z404,Z4249,Z404,Z404⟩,⟨Z1388,Z5377,Z1388,Z1388⟩,⟨Z2235,(R (R Z6736 u21 21) u85 85),Z2235,Z2235⟩,Z3165⟩,⟨⟨Z654,Z4899,Z654,Z654⟩,⟨(R u32 Z1534 32),Z5658,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2385 112),(R (R Z7107 u21 21) u85 85),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3355⟩,⟨⟨(R Z930 u81 81),Z5069,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50),Z5839,(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50)⟩,⟨(R u52 (R (R Z2652 u50 50) u51 51) 52),Z7513,(R u52 (R (R Z2652 u50 50) u51 51) 52),(R u52 (R (R Z2652 u50 50) u51 51) 52)⟩,Z3560⟩⟩,⟨⟨⟨Z293,Z3848,Z293,Z293⟩,⟨(R u96 Z1235 96),Z5258,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2073 112),Z6432,(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3009⟩,⟨⟨(R u74 (R Z510 u73 73) 74),Z4573,(R u74 (R Z510 u73 73) 74),(R u74 (R Z510 u73 73) 74)⟩,⟨Z1410,Z5409,Z1410,Z1410⟩,⟨(R u112 Z2269 112),(R (R Z6818 u21 21) u85 85),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3211⟩,⟨⟨(R u74 Z703 74),Z4926,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u32 Z1576 32),Z5708,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2428 112),(R (R Z7336 u21 21) u85 85),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3424⟩,⟨⟨Z992,Z5104,Z992,Z992⟩,⟨(R u52 Z1828 52),Z5951,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R Z2757 u50 50),(R (R Z7634 u21 21) u85 85),(R Z2757 u50 50),(R Z2757 u50 50)⟩,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81) u97 97),Z3639,(R (R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81) u97 97)⟩,⟨(R u52 Z1005 52),Z5127,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R Z1866 u98 98),Z5980,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨Z2780,(R (R Z7641 u21 21) u85 85),Z2780,Z2780⟩⟩,⟨⟨Z298,Z3857,Z298,Z298⟩,⟨(R u96 Z1244 96),Z5263,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R (R Z2104 u33 33) u57 57),(R (R Z6451 u21 21) u85 85),(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,(R u115 Z3030 115)⟩,⟨⟨Z531,Z4649,Z531,Z531⟩,⟨(R u32 Z1419 32),Z5416,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2280 112),(R (R Z6826 u21 21) u85 85),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3233⟩,⟨⟨Z724,Z4934,Z724,Z724⟩,⟨(R u32 Z1581 32),Z5727,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2433 112),(R (R Z7342 u21 21) u85 85),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3432⟩⟩,⟨⟨⟨Z178,Z3701,Z178,Z178⟩,⟨Z1112,Z5151,Z1112,Z1112⟩,⟨(R u34 Z1942 34),(R (R Z6054 u21 21) u85 85),(R u34 Z1942 34),(R u34 Z1942 34)⟩,⟨(R Z2809 u51 51),(R (R Z7681 u21 21) u85 85),(R Z2809 u51 51),(R Z2809 u51 51)⟩⟩,⟨⟨Z328,Z3878,Z328,Z328⟩,⟨Z1312,Z5301,Z1312,Z1312⟩,⟨Z2165,(R (R Z6481 u21 21) u85 85),Z2165,Z2165⟩,Z3082⟩,⟨⟨(R Z588 u10 10),Z4758,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u96 Z1458 96),Z5538,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2328,(R (R Z6934 u21 21) u85 85),Z2328,Z2328⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z767,Z5007,Z767,Z767⟩,⟨(R u32 Z1632 32),Z5764,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2476 112),Z7414,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3761,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1154,Z5186,Z1154,Z1154⟩,⟨(R u101 Z2006 101),(R (R Z6245 u21 21) u85 85),(R u101 Z2006 101),(R u101 Z2006 101)⟩,⟨Z2864,Z7794,Z2864,Z2864⟩⟩,⟨⟨Z377,Z4081,Z377,Z377⟩,⟨(R u74 Z1350 74),Z5357,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2218,Z6680,Z2218,Z2218⟩,(R Z3130 u57 57)⟩,⟨⟨Z634,Z4825,Z634,Z634⟩,⟨(R Z1516 u85 85),Z5575,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u48 Z2352 48),Z7066,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3327⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5057,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u96 Z1653 96),Z5813,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u115 (R u113 Z2615 113) 115),Z7497,(R u115 (R u113 Z2615 113) 115),(R u115 (R u113 Z2615 113) 115)⟩,Z3528⟩⟩,⟨⟨⟨(R Z268 u2 2),Z3820,(R Z268 u2 2),(R Z268 u2 2)⟩,⟨Z1201,Z5225,Z1201,Z1201⟩,⟨(R u48 Z2044 48),(R (R Z6353 u21 21) u85 85),(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z2985⟩,⟨⟨(R u74 Z499 74),Z4389,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨Z1397,Z5389,Z1397,Z1397⟩,⟨Z2240,Z6784,Z2240,Z2240⟩,Z3182⟩,⟨⟨(R Z665 u73 73),Z4910,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u96 Z1549 96),Z5669,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2390 112),(R (R Z7115 u21 21) u85 85),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3378⟩,⟨⟨Z936,Z5078,Z936,Z936⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5857,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨Z2736,Z7550,Z2736,Z2736⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3645,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1018,Z5139,Z1018,Z1018⟩,⟨(R (R Z1870 u98 98) u116 116),Z5996,(R (R Z1870 u98 98) u116 116),(R (R Z1870 u98 98) u116 116)⟩,⟨(R (R Z2785 u114 114) u117 117),(R (R Z7656 u21 21) u85 85),(R (R Z2785 u114 114) u117 117),(R (R Z2785 u114 114) u117 117)⟩⟩,⟨⟨Z308,Z3861,Z308,Z308⟩,⟨Z1255,Z5267,Z1255,Z1255⟩,⟨Z2110,(R (R Z6459 u21 21) u85 85),Z2110,Z2110⟩,Z3035⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4725,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1430 32),Z5459,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2287 112),Z6852,(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3248⟩,⟨⟨Z738,Z4940,Z738,Z738⟩,⟨(R u96 Z1601 96),Z5738,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2437 112),Z7367,(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3437⟩⟩,⟨⟨⟨Z185,Z3707,Z185,Z185⟩,⟨Z1133,Z5160,Z1133,Z1133⟩,⟨(R u101 Z1954 101),Z6092,(R u101 Z1954 101),(R u101 Z1954 101)⟩,⟨(R u115 Z2819 115),(R (R Z7685 u21 21) u85 85),(R u115 Z2819 115),(R u115 Z2819 115)⟩⟩,⟨⟨(R Z348 u67 67),Z3882,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨Z1335,Z5306,Z1335,Z1335⟩,⟨(R u74 Z2172 74),(R (R Z6487 u21 21) u85 85),(R u74 Z2172 74),(R u74 Z2172 74)⟩,Z3101⟩,⟨⟨(R u74 Z595 74),Z4773,(R u74 Z595 74),(R u74 Z595 74)⟩,⟨Z1485,Z5543,Z1485,Z1485⟩,⟨Z2333,(R (R Z6959 u21 21) u85 85),Z2333,Z2333⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z773,Z5017,Z773,Z773⟩,⟨(R u32 Z1640 32),Z5772,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2480 112),(R (R Z7427 u21 21) u85 85),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3491⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z3765,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R Z1169 u21 21),Z5196,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u101 Z2015 101),Z6260,(R u101 Z2015 101),(R u101 Z2015 101)⟩,⟨Z2890,Z7852,Z2890,Z2890⟩⟩,⟨⟨Z382,Z4173,Z382,Z382⟩,⟨Z1360,Z5363,Z1360,Z1360⟩,⟨Z2226,Z6696,Z2226,Z2226⟩,(R (R Z3152 u117 117) u121 121)⟩,⟨⟨Z642,Z4860,Z642,Z642⟩,⟨(R u32 Z1521 32),Z5585,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2362 48),Z7075,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3335⟩,⟨⟨Z894,Z5061,Z894,Z894⟩,⟨(R u96 Z1657 96),Z5824,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u52 Z2645 52),(R (R Z7503 u21 21) u85 85),(R u52 Z2645 52),(R u52 Z2645 52)⟩,Z3536⟩⟩,⟨⟨⟨Z276,Z3827,Z276,Z276⟩,⟨(R u32 Z1215 32),Z5236,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2058 112),(R (R Z6401 u21 21) u85 85),(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R (R Z2994 u114 114) u121 121)⟩,⟨⟨(R u74 Z503 74),Z4445,(R u74 Z503 74),(R u74 Z503 74)⟩,⟨Z1402,Z5395,Z1402,Z1402⟩,⟨(R u48 Z2247 48),(R (R Z6794 u21 21) u85 85),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3192⟩,⟨⟨(R Z670 u73 73),Z4918,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u96 Z1559 96),Z5694,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2405 48),(R (R Z7308 u21 21) u85 85),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3392⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z5083,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨(R u115 Z1799 115),Z5862,(R u115 Z1799 115),(R u115 Z1799 115)⟩,⟨Z2744,(R (R Z7571 u21 21) u85 85),Z2744,Z2744⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨Z158,Z3672,Z158,Z158⟩,⟨Z1029,Z5143,Z1029,Z1029⟩,⟨(R u101 Z1912 101),Z6022,(R u101 Z1912 101),(R u101 Z1912 101)⟩,⟨Z2790,(R (R Z7668 u21 21) u85 85),Z2790,Z2790⟩⟩,⟨⟨Z315,Z3868,Z315,Z315⟩,⟨(R (R Z1280 u9 9) u57 57),Z5272,(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R Z6468 u21 21) u85 85),(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R (R Z2134 u73 73) u97 97) u121 121)⟩,(R u115 Z3045 115)⟩,⟨⟨Z548,Z4741,Z548,Z548⟩,⟨(R u96 Z1444 96),Z5502,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2305,Z6882,Z2305,Z2305⟩,Z3252⟩,⟨⟨Z746,Z4969,Z746,Z746⟩,⟨(R u96 Z1605 96),Z5746,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2461 48),Z7393,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3446⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3719,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨Z1140,Z5173,Z1140,Z1140⟩,⟨(R Z1976 u98 98),(R (R Z6121 u21 21) u85 85),(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨Z2823,Z7702,Z2823,Z2823⟩⟩,⟨⟨Z353,Z3973,Z353,Z353⟩,⟨(R u74 Z1339 74),Z5334,(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨Z2189,(R (R Z6492 u21 21) u85 85),Z2189,Z2189⟩,Z3108⟩,⟨⟨Z616,Z4785,Z616,Z616⟩,⟨Z1502,Z5550,Z1502,Z1502⟩,⟨(R u101 Z2338 101),(R (R Z6977 u21 21) u85 85),(R u101 Z2338 101),(R u101 Z2338 101)⟩,Z3319⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5032,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1645 96),Z5778,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2484 112),(R (R Z7432 u21 21) u85 85),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3498⟩⟩,⟨⟨⟨Z250,Z3773,Z250,Z250⟩,⟨Z1191,Z5203,Z1191,Z1191⟩,⟨(R u101 Z2019 101),Z6284,(R u101 Z2019 101),(R u101 Z2019 101)⟩,Z2958⟩,⟨⟨Z398,Z4221,Z398,Z398⟩,⟨Z1376,Z5372,Z1376,Z1376⟩,⟨Z2230,Z6727,Z2230,Z2230⟩,(R (R Z3157 u117 117) u121 121)⟩,⟨⟨Z648,Z4865,Z648,Z648⟩,⟨(R u32 Z1531 32),Z5624,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2376 112),(R (R Z7095 u21 21) u85 85),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3351⟩,⟨⟨Z920,Z5065,Z920,Z920⟩,⟨(R u34 (R (R Z1734 u2 2) u33 33) 34),Z5833,(R u34 (R (R Z1734 u2 2) u33 33) 34),(R u34 (R (R Z1734 u2 2) u33 33) 34)⟩,⟨(R u52 (R (R Z2649 u50 50) u51 51) 52),(R (R Z7509 u21 21) u85 85),(R u52 (R (R Z2649 u50 50) u51 51) 52),(R u52 (R (R Z2649 u50 50) u51 51) 52)⟩,Z3555⟩⟩,⟨⟨⟨Z287,Z3832,Z287,Z287⟩,⟨(R u32 Z1221 32),Z5250,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2067 112),Z6414,(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z2999⟩,⟨⟨(R u74 (R Z507 u73 73) 74),Z4501,(R u74 (R Z507 u73 73) 74),(R u74 (R Z507 u73 73) 74)⟩,⟨Z1407,Z5405,Z1407,Z1407⟩,⟨(R u48 Z2255 48),Z6803,(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3207⟩,⟨⟨(R Z694 u10 10),Z4923,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u32 Z1573 32),Z5704,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2409 48),Z7325,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3397⟩,⟨⟨(R u115 Z980 115),Z5097,(R u115 Z980 115),(R u115 Z980 115)⟩,⟨(R u34 Z1820 34),Z5871,(R u34 Z1820 34),(R u34 Z1820 34)⟩,⟨Z2754,(R (R Z7576 u21 21) u85 85),Z2754,Z2754⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3680,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨(R Z1039 u116 116),Z5147,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R (R u101 (R Z1922 u97 97) 101) u117 117),Z6038,(R (R u101 (R Z1922 u97 97) 101) u117 117),(R (R u101 (R Z1922 u97 97) 101) u117 117)⟩,⟨Z2797,(R (R Z7672 u21 21) u85 85),Z2797,Z2797⟩⟩,⟨⟨(R Z322 u3 3),Z3874,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨(R (R (R Z1305 u73 73) u81 81) u121 121),Z5284,(R (R (R Z1305 u73 73) u81 81) u121 121),(R (R (R Z1305 u73 73) u81 81) u121 121)⟩,⟨(R u34 Z2141 34),(R (R Z6477 u21 21) u85 85),(R u34 Z2141 34),(R u34 Z2141 34)⟩,(R u52 Z3060 52)⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z4749,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R u96 Z1451 96),Z5526,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R Z2317 u37 37),Z6894,(R Z2317 u37 37),(R Z2317 u37 37)⟩,Z3262⟩,⟨⟨Z762,Z4996,Z762,Z762⟩,⟨(R u32 Z1627 32),Z5756,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2472 112),Z7402,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3454⟩⟩,⟨⟨⟨Z194,Z3756,Z194,Z194⟩,⟨(R Z1145 u85 85),Z5181,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R Z1998 u37 37),Z6142,(R Z1998 u37 37),(R Z1998 u37 37)⟩,⟨(R Z2837 u117 117),Z7727,(R Z2837 u117 117),(R Z2837 u117 117)⟩⟩,⟨⟨Z360,Z4009,Z360,Z360⟩,⟨(R u74 Z1343 74),Z5338,(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨Z2209,Z6576,Z2209,Z2209⟩,Z3120⟩,⟨⟨Z627,Z4796,Z627,Z627⟩,⟨Z1511,Z5565,Z1511,Z1511⟩,⟨Z2344,(R (R Z6981 u21 21) u85 85),Z2344,Z2344⟩,Z3323⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5040,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1649 96),Z5786,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),Z7484,(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57)⟩,Z3505⟩⟩,⟨⟨⟨Z261,Z3799,Z261,Z261⟩,⟨(R Z1197 u85 85),Z5213,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u48 Z2035 48),(R (R Z6304 u21 21) u85 85),(R u48 Z2035 48),(R u48 Z2035 48)⟩,(R (R Z2968 u50 50) u57 57)⟩,⟨⟨Z405,Z4273,Z405,Z405⟩,⟨Z1389,Z5378,Z1389,Z1389⟩,⟨Z2236,Z6737,Z2236,Z2236⟩,Z3167⟩,⟨⟨Z658,Z4900,Z658,Z658⟩,⟨(R u32 Z1535 32),Z5659,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2386 112),(R (R Z7109 u21 21) u85 85),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3357⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5070,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨Z1765,Z5841,Z1765,Z1765⟩,⟨(R u49 Z2682 49),Z7532,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3561⟩⟩,⟨⟨⟨Z294,Z3852,Z294,Z294⟩,⟨(R u96 Z1236 96),Z5259,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2074 112),Z6436,(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3018⟩,⟨⟨Z512,Z4577,Z512,Z512⟩,⟨Z1411,Z5412,Z1411,Z1411⟩,⟨(R u112 Z2273 112),(R (R Z6820 u21 21) u85 85),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3222⟩,⟨⟨(R u74 Z704 74),Z4927,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u32 Z1577 32),Z5712,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2429 112),(R (R Z7338 u21 21) u85 85),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3425⟩,⟨⟨(R u52 Z993 52),Z5107,(R u52 Z993 52),(R u52 Z993 52)⟩,⟨(R u52 (R u34 Z1834 34) 52),Z5956,(R u52 (R u34 Z1834 34) 52),(R u52 (R u34 Z1834 34) 52)⟩,⟨(R Z2759 u50 50),(R (R Z7636 u21 21) u85 85),(R Z2759 u50 50),(R Z2759 u50 50)⟩,Z3620⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32120 ok32120)
