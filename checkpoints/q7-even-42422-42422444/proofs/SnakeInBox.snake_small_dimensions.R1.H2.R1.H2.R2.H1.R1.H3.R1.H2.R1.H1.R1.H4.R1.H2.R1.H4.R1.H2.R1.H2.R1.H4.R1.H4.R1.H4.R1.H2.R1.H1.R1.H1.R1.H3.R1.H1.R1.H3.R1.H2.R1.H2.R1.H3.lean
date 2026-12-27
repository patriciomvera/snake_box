import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s21476 : Store4 := (node (node (node (node (node (node (lf 122889) (lf 9371846805035894243374) (lf 122889) (lf 122889)) (node (lf 9298010295745849426076) (lf 141300800766020) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 17114587343) (lf 1044926379994693652) (lf 17114587343) (lf 17114587343)) (lf 3359063)) (node (node (lf 1269787) (lf 8855355999663247949896) (lf 1269787) (lf 1269787)) (node (lf 128107668906183) (lf 134148203315208) (lf 128107668906183) (lf 128107668906183)) (node (lf 69826438094895) (lf 1126030756914511894) (lf 69826438094895) (lf 69826438094895)) (lf 9372026932528314974224)) (node (node (lf 57728185999369) (lf 88520215609352) (lf 57728185999369) (lf 57728185999369)) (node (lf 14027432081) (lf 111055641018376) (lf 14027432081) (lf 14027432081)) (node (lf 567519531733008438) (lf 1098989367538040900) (lf 567519531733008438) (lf 567519531733008438)) (lf 9371927859933582409756)) (node (node (lf 65425170161715) (lf 141300800765974) (lf 65425170161715) (lf 65425170161715)) (node (lf 1794139) (lf 134148203773964) (lf 1794139) (lf 1794139)) (lf 115457138711704186097745982) (lf 9150422822457658785832))) (node (node (node (lf 42334217707533) (lf 8855274923874838855732) (lf 42334217707533) (lf 42334217707533)) (node (lf 12819226783) (lf 945864782056669254) (lf 12819226783) (lf 12819226783)) (node (lf 1777873) (lf 1126010965704917012) (lf 1777873) (lf 1777873)) (lf 3482023)) (node (node (lf 51129237069845) (lf 9372026963314640552008) (lf 51129237069845) (lf 51129237069845)) (node (lf 128657491869899) (lf 84664140333064) (lf 128657491869899) (lf 128657491869899)) (node (lf 1080995317913600174) (lf 9224443978236673507354) (lf 1080995317913600174) (lf 1080995317913600174)) (lf 6198817663272125448220)) (node (node (lf 499757) (lf 88520215609356) (lf 499757) (lf 499757)) (node (lf 133055538446547) (lf 1044950569250865160) (lf 133055538446547) (lf 133055538446547)) (node (lf 66528440393817) (lf 9003056051943247773766) (lf 66528440393817) (lf 66528440393817)) (lf 6862999530218191224862)) (node (node (lf 3825639449) (lf 141297579491354) (lf 3825639449) (lf 3825639449)) (node (lf 121510733439179) (lf 945833992576466958) (lf 121510733439179) (lf 121510733439179)) (lf 2105593) (lf 8855401018067335692328))) (node (node (node (lf 9346855575561) (lf 9298077847537477845046) (lf 9346855575561) (lf 9346855575561)) (node (lf 2105533) (lf 1157560357721391178) (lf 2105533) (lf 2105533)) (node (lf 62129453998121) (lf 1071947978161569814) (lf 62129453998121) (lf 62129453998121)) (lf 3539325)) (node (node (lf 86441664369572614550765582) (lf 9372062995410194464846) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1695823) (lf 111055640641544) (lf 1695823) (lf 1695823)) (node (lf 16846348531) (lf 8560235097389424853030) (lf 16846348531) (lf 16846348531)) (lf 6862945485923151052828)) (node (node (lf 1071961176731410598) (lf 725164211931660302) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 134155184308437) (lf 91262015406092) (lf 134155184308437) (lf 134155184308437)) (lf 69827377979451) (lf 8043618172535514284062)) (node (node (lf 4094124059) (lf 1157562553523453978) (lf 4094124059) (lf 4094124059)) (node (lf 8389369947) (lf 693632412504244238) (lf 8389369947) (lf 8389369947)) (lf 3490073) (lf 7896044227642150830124))) (node (node (node (lf 30238650343447) (lf 9298086856935755857978) (lf 30238650343447) (lf 30238650343447)) (node (lf 47284235075655) (lf 1157560360137310318) (lf 47284235075655) (lf 47284235075655)) (node (lf 16846282987) (lf 134148203773974) (lf 16846282987) (lf 16846282987)) (lf 6641539514444890226704)) (node (node (lf 1482921) (lf 9298276025712291807322) (lf 1482921) (lf 1482921)) (node (lf 8781650092566125297862) (lf 891803990382395400) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 139104664461525) (lf 945864778902454322) (lf 139104664461525) (lf 139104664461525)) (lf 7822257242551085383708)) (node (node (lf 16174686353) (lf 88521021014036) (lf 16174686353) (lf 16174686353)) (node (lf 1108007568621101254) (lf 137447140933644) (lf 1108007568621101254) (lf 1108007568621101254)) (lf 8389615677) (lf 9371927861033094037534)) (node (node (lf 1126004373065261210) (lf 4563812385) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 16980353181) (lf 9002956941965119864846) (lf 16980353181) (lf 16980353181)) (lf 3359031) (lf 9298140892434703007788)))) (node (node (node (node (lf 188431) (lf 9298086850338686091310) (lf 188431) (lf 188431)) (node (lf 8523341883) (lf 141302814277700) (lf 8523341883) (lf 8523341883)) (node (lf 778321) (lf 134148203626516) (lf 778321) (lf 778321)) (lf 3391835)) (node (node (lf 50031738740763) (lf 9150512912042392404040) (lf 50031738740763) (lf 50031738740763)) (node (lf 127557846040777) (lf 78066802081800) (lf 127557846040777) (lf 127557846040777)) (node (lf 69276682272814) (lf 9002758790178584969242) (lf 69276682272814) (lf 69276682272814)) (lf 7526974227183351070744)) (node (node (lf 12416524455) (lf 4563673096) (lf 12416524455) (lf 12416524455)) (node (lf 50033618231379) (lf 134148203773960) (lf 50033618231379) (lf 50033618231379)) (node (lf 140204444672215) (lf 1098993765584617540) (lf 140204444672215) (lf 140204444672215)) (lf 6862963501421172195358)) (node (node (lf 65425170161703) (lf 130852689133590) (lf 65425170161703) (lf 65425170161703)) (node (lf 52232909905995) (lf 945864778902454284) (lf 52232909905995) (lf 52232909905995)) (lf 140204578824415) (lf 7600959370658021179432))) (node (node (node (lf 1171471) (lf 9150503893848021368884) (lf 1171471) (lf 1171471)) (node (lf 516145) (lf 1157559257941311558) (lf 516145) (lf 516145)) (node (lf 1712289) (lf 909811792090447894) (lf 1712289) (lf 1712289)) (lf 3408249)) (node (node (lf 85837127663781805736280076) (lf 8855392030659290234956) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 42336231399437) (lf 108856348934152) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584211049) (lf 1044926379994791974) (lf 7584211049) (lf 7584211049)) (lf 6715326497336932417564)) (node (node (lf 3288719399) (lf 17247158284) (lf 3288719399) (lf 3288719399)) (node (lf 48933972369429) (lf 1071984262045827080) (lf 48933972369429) (lf 48933972369429)) (node (lf 66528306077785) (lf 9224471026222716846154) (lf 66528306077785) (lf 66528306077785)) (lf 8855247890182446678046)) (node (node (lf 8120639513) (lf 1157536165243994138) (lf 8120639513) (lf 8120639513)) (node (lf 138003676356819) (lf 693632409685639182) (lf 138003676356819) (lf 138003676356819)) (lf 3482023) (lf 9298140890235679752232))) (node (node (node (lf 82209907429036952849072136) (lf 8855419040162426601526) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1450145) (lf 1071972167417741345) (lf 1450145) (lf 1450145)) (node (lf 61579698176040) (lf 4563812374) (lf 61579698176040) (lf 61579698176040)) (lf 3441023)) (node (node (lf 1318945) (lf 9372026969911710318676) (lf 1318945) (lf 1318945)) (node (lf 61029271330891) (lf 134148203397128) (lf 61029271330891) (lf 61029271330891)) (node (lf 68727597867093) (lf 9003056034351061729318) (lf 68727597867093) (lf 68727597867093)) (lf 9297933718055750565916)) (node (node (lf 7583703087) (lf 141296774037518) (lf 7583703087) (lf 7583703087)) (node (lf 47834326425623) (lf 127550328307724) (lf 47834326425623) (lf 47834326425623)) (lf 69277487677498) (lf 9371783745845017919518)) (node (node (lf 8254906427) (lf 1157533967026012198) (lf 8254906427) (lf 8254906427)) (node (lf 6241820701) (lf 9076545759876487626766) (lf 6241820701) (lf 6241820701)) (lf 3440925) (lf 7527172396562072010796))) (node (node (node (lf 47832447049751) (lf 8855401027962940342330) (lf 47832447049751) (lf 47832447049751)) (node (lf 14362935495) (lf 1157562559563251828) (lf 14362935495) (lf 14362935495)) (node (lf 8389533773) (lf 945864778902454294) (lf 8389533773) (lf 8389533773)) (lf 8855148803294062952464)) (node (node (lf 15369412781) (lf 9372081028500401651824) (lf 15369412781) (lf 15369412781)) (node (lf 5436465225) (lf 1107976775717404680) (lf 5436465225) (lf 5436465225)) (node (lf 9298276040563618513076) (lf 945866977925742642) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 9150422815860589019164)) (node (node (lf 3892756531) (lf 111061479538708) (lf 3892756531) (lf 3892756531)) (node (lf 5973385289) (lf 91262820859916) (lf 5973385289) (lf 5973385289)) (lf 139105067245757) (lf 9298275992726942973982)) (node (node (lf 4094124077) (lf 141300532297778) (lf 4094124077) (lf 4094124077)) (node (lf 6376087583) (lf 91262015422484) (lf 6376087583) (lf 6376087583)) (lf 3408193) (lf 9372080991117006307372)))) (node (node (node (node (lf 581655) (lf 9150666020136072118318) (lf 581655) (lf 581655)) (node (lf 4228243487) (lf 141303753916484) (lf 4228243487) (lf 4228243487)) (node (lf 106390194915959185433296928) (lf 135247849619476) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3375457)) (node (node (lf 102265185861787) (lf 9298113886230101524552) (lf 102265185861787) (lf 102265185861787)) (node (lf 5235114059) (lf 891790796242665480) (lf 5235114059) (lf 5235114059)) (node (lf 140203907735727) (lf 1107970178647736346) (lf 140203907735727) (lf 140203907735727)) (lf 8855148807692109463576)) (node (node (lf 1044936280432255142) (lf 111061479538696) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 6040502355) (lf 945864778902454280) (lf 6040502355) (lf 6040502355)) (node (lf 135805995245751) (lf 1108016358136594500) (lf 135805995245751) (lf 135805995245751)) (lf 9371720695450234617886)) (node (node (lf 135802505322663) (lf 137449758998550) (lf 135802505322663) (lf 135802505322663)) (node (lf 67626072694859) (lf 1044950569250865164) (lf 67626072694859) (lf 67626072694859)) (lf 9445881518900173848766) (lf 9298059825442386935848))) (node (node (node (lf 113810124972175) (lf 8043618185729653817398) (lf 113810124972175) (lf 113810124972175)) (node (lf 1564861) (lf 1126008767151816774) (lf 1564861) (lf 1564861)) (node (lf 1990891) (lf 1107970178647539734) (lf 1990891) (lf 1990891)) (lf 3506553)) (node (node (lf 1302559) (lf 9150666036628746534988) (lf 1302559) (lf 1302559)) (node (lf 44535388872717) (lf 130849265844232) (lf 44535388872717) (lf 44535388872717)) (node (lf 111225898279995991730552880) (lf 945847186716393510) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 7600770212876601507868)) (node (node (lf 7449600047) (lf 141300800765964) (lf 7449600047) (lf 7449600047)) (node (lf 46734814781461) (lf 1126030756914511880) (lf 46734814781461) (lf 46734814781461)) (lf 136905775554793) (lf 8043600158137004769310)) (node (node (lf 12416639129) (lf 1157552657918656538) (lf 12416639129) (lf 12416639129)) (node (lf 138003407855771) (lf 891790796242731022) (lf 138003407855771) (lf 138003407855771)) (lf 3375377) (lf 9372062974519473537064))) (node (node (node (lf 114361021759633) (lf 9372080996614564446262) (lf 114361021759633) (lf 114361021759633)) (node (lf 46734412161093) (lf 1157560358258262098) (lf 46734412161093) (lf 46734412161093)) (node (lf 136905372803241) (lf 130849266090006) (lf 136905372803241) (lf 136905372803241)) (lf 5756068777307456864272)) (node (node (lf 270353) (lf 9371927891819419615318) (lf 270353) (lf 270353)) (node (lf 114912858300559) (lf 84666958954504) (lf 114912858300559) (lf 114912858300559)) (node (lf 68177774944340) (lf 9224480013630762303526) (lf 68177774944340) (lf 68177774944340)) (lf 6862999529118679597084)) (node (node (lf 7583703057) (lf 1157552657113350158) (lf 7583703057) (lf 7583703057)) (node (lf 119311441748167) (lf 91262015422476) (lf 119311441748167) (lf 119311441748167)) (lf 9372081034555501002938) (lf 8043708244528061857822)) (node (node (lf 67623924949019) (lf 1044926381672955942) (lf 67623924949019) (lf 67623924949019)) (node (lf 14832853197) (lf 891790796243107854) (lf 14832853197) (lf 14832853197)) (lf 3359007) (lf 9150503889449974857772))) (node (node (node (lf 31337759301653) (lf 9150566947541339553850) (lf 31337759301653) (lf 31337759301653)) (node (lf 40136939708425) (lf 1476493320) (lf 40136939708425) (lf 40136939708425)) (node (lf 8322416716) (lf 1126008766681628694) (lf 8322416716) (lf 8322416716)) (lf 6641602564839673528336)) (node (node (lf 3691372583) (lf 17247535137) (lf 3691372583) (lf 3691372583)) (node (lf 7583965261) (lf 111055640870920) (lf 7583965261) (lf 7583965261)) (node (lf 9298276040562678857908) (lf 1044943972181000260) (lf 9298276040562678857908) (lf 9298276040562678857908)) (lf 8043699236229295472668)) (node (node (lf 64325524299827) (lf 141303619682324) (lf 64325524299827) (lf 64325524299827)) (node (lf 5973286937) (lf 1044926379994693644) (lf 5973286937) (lf 5973286937)) (lf 2089087) (lf 8855220874082240544808)) (node (node (lf 8389107765) (lf 141302814277682) (lf 8389107765) (lf 8389107765)) (node (lf 6375989279) (lf 111055640641556) (lf 6375989279) (lf 6375989279)) (lf 3522881) (lf 9371765740242601426990)))) (node (node (node (node (lf 22541666230281) (lf 7527091336166825705524) (lf 22541666230281) (lf 22541666230281)) (node (lf 17114325179) (lf 141304022384708) (lf 17114325179) (lf 17114325179)) (node (lf 1826977) (lf 1071965570347876372) (lf 1826977) (lf 1826977)) (lf 3490145)) (node (node (lf 119859250970779) (lf 9298140907827865796680) (lf 119859250970779) (lf 119859250970779)) (node (lf 129206509478091) (lf 1098956382188716040) (lf 129206509478091) (lf 129206509478091)) (node (lf 131407411798191) (lf 1125984577425801242) (lf 131407411798191) (lf 131407411798191)) (lf 7527046284777389129752)) (node (node (lf 475180) (lf 141303619682312) (lf 475180) (lf 475180)) (node (lf 1089990970954121427) (lf 945866977925742600) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 1117028513516011702) (lf 7748542346939895201862) (lf 1117028513516011702) (lf 1117028513516011702)) (lf 8855220868584682405918)) (node (node (lf 135252279746726) (lf 141297579343898) (lf 135252279746726) (lf 135252279746726)) (node (lf 104576584825608357357961290) (lf 1099005860212703244) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 1056889) (lf 9298077839840896450600))) (node (node (node (lf 113261375783055) (lf 9150485880549023481910) (lf 113261375783055) (lf 113261375783055)) (node (lf 2105535) (lf 1044946175029739594) (lf 2105535) (lf 2105535)) (node (lf 2007269) (lf 891803990382395414) (lf 2007269) (lf 2007269)) (lf 3416479)) (node (node (lf 34636696870927) (lf 9372081008709192351820) (lf 34636696870927) (lf 34636696870927)) (node (lf 13960323274) (lf 91262015422472) (lf 13960323274) (lf 13960323274)) (node (lf 1153054011328954544) (lf 8781541983078813581350) (lf 1153054011328954544) (lf 1153054011328954544)) (lf 8855148809891132719132)) (node (node (lf 131403519221927) (lf 141303619682316) (lf 131403519221927) (lf 131403519221927)) (node (lf 102762974726248130400518164) (lf 78068681129996) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 9445854497302006923448) (lf 7527109338470707314718)) (node (node (lf 12416524441) (lf 1157559254988521498) (lf 12416524441) (lf 12416524441)) (node (lf 9224371956933029675162) (lf 1098956382188781582) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3522833) (lf 9297942734051098345516))) (node (node (node (lf 46732801187861) (lf 8855355991966666555450) (lf 46732801187861) (lf 46732801187861)) (node (lf 5637767237) (lf 1157560359734657128) (lf 5637767237) (lf 5637767237)) (node (lf 1117024664621449384) (lf 111055641018390) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 6346382602065745772560)) (node (node (lf 1319057) (lf 9298276023513268551766) (lf 1319057) (lf 1319057)) (node (lf 113813078204559) (lf 1044919782924828680) (lf 113813078204559) (lf 113813078204559)) (node (lf 139104933028069) (lf 127550328700978) (lf 139104933028069) (lf 139104933028069)) (lf 8043600157037493141532)) (node (node (lf 16174686383) (lf 1107974028549603342) (lf 16174686383) (lf 16174686383)) (node (lf 135804653068487) (lf 115454224023564) (lf 135804653068487) (lf 135804653068487)) (lf 2072701) (lf 8043744273325080887326)) (node (node (lf 138001528610971) (lf 1157559255793827878) (lf 138001528610971) (lf 138001528610971)) (node (lf 16980353237) (lf 1071934784022282254) (lf 16980353237) (lf 16980353237)) (lf 3506473) (lf 9371873825534146887724))) (node (node (node (lf 84628054252200188107194376) (lf 9298239979323086733370) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 57729259970569) (lf 108856348868616) (lf 57729259970569) (lf 57729259970569)) (node (lf 1957999) (lf 1126010965704917014) (lf 1957999) (lf 1957999)) (lf 8043555114444149587984)) (node (node (lf 12215189671) (lf 141304022384673) (lf 12215189671) (lf 12215189671)) (node (lf 14027448521) (lf 134148203626504) (lf 14027448521) (lf 14027448521)) (node (lf 66528440148023) (lf 1126008766681628740) (lf 66528440148023) (lf 66528440148023)) (lf 8855401011470265925660)) (node (node (lf 134153036562613) (lf 17247535126) (lf 134153036562613) (lf 134153036562613)) (node (lf 16711885015) (lf 108856349327372) (lf 16711885015) (lf 16711885015)) (lf 69826975227999) (lf 9150404808059149271080)) (node (node (lf 12685107357) (lf 141304022384690) (lf 12685107357) (lf 12685107357)) (node (lf 17114587355) (lf 137447140933652) (lf 17114587355) (lf 17114587355)) (lf 3490127) (lf 9371783754641110941742))))) (node (node (node (node (node (lf 188425) (lf 9298077843139431333934) (lf 188425) (lf 188425)) (node (lf 4228341815) (lf 115454224400417) (lf 4228341815) (lf 4228341815)) (node (lf 14966972575) (lf 4563812372) (lf 14966972575) (lf 14966972575)) (lf 3424599)) (node (node (lf 32437673631771) (lf 9150503904843137646664) (lf 32437673631771) (lf 32437673631771)) (node (lf 1044953874766045382) (lf 135247849160712) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 69276749652046) (lf 1126034055449444374) (lf 69276749652046) (lf 69276749652046)) (lf 5829873772398985314328)) (node (node (lf 89464347826477860678582280) (lf 10804707336) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 16174948553) (lf 115454224400392) (lf 16174948553) (lf 16174948553)) (node (lf 65978684325942) (lf 1107996566926999620) (lf 65978684325942) (lf 65978684325942)) (lf 9372026939125384740892)) (node (node (lf 30239992635415) (lf 141301337702422) (lf 30239992635415) (lf 30239992635415)) (node (lf 51133398278219) (lf 135247849619468) (lf 51133398278219) (lf 51133398278219)) (lf 115457138711701987074490430) (lf 9297996775047603634216))) (node (node (node (lf 42334217805837) (lf 9297996781644673400884) (lf 42334217805837) (lf 42334217805837)) (node (lf 17114325167) (lf 1157540566243360838) (lf 17114325167) (lf 17114325167)) (node (lf 2105561) (lf 747682203089190934) (lf 2105561) (lf 2105561)) (lf 3506545)) (node (node (lf 33537051025421) (lf 9298276015816687157320) (lf 33537051025421) (lf 33537051025421)) (node (lf 1679437) (lf 91262015406088) (lf 1679437) (lf 1679437)) (node (lf 1144046262788145326) (lf 9224480007033692536858) (lf 1144046262788145326) (lf 1144046262788145326)) (lf 6346391615862070296604)) (node (node (lf 368653) (lf 141296773742604) (lf 368653) (lf 368653)) (node (lf 1744981) (lf 1071972167417741320) (lf 1744981) (lf 1744981)) (node (lf 66528440393785) (lf 9224471024023693590598) (lf 66528440393785) (lf 66528440393785)) (lf 7600869293167915466782)) (node (node (lf 8120639541) (lf 891801247240732698) (lf 8120639541) (lf 8120639541)) (node (lf 138003542139091) (lf 1044913185855012878) (lf 138003542139091) (lf 138003542139091)) (lf 2105585) (lf 9150548923247225389096))) (node (node (node (lf 44533509398537) (lf 9371864823832450269238) (lf 44533509398537) (lf 44533509398537)) (node (lf 1515697) (lf 1126010968322555978) (lf 1515697) (lf 1515697)) (node (lf 66527500509225) (lf 1098969576328445974) (lf 66527500509225) (lf 66527500509225)) (lf 3359103)) (node (node (lf 105014032031887) (lf 9372081009808703979598) (lf 105014032031887) (lf 105014032031887)) (node (lf 61028331806795) (lf 115454224023560) (lf 61028331806795) (lf 61028331806795)) (node (lf 16577880275) (lf 8781596026274342125606) (lf 16577880275) (lf 16577880275)) (lf 8043537106642709839900)) (node (node (lf 1071961176731410574) (lf 1157509776159227918) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 1761367) (lf 108856348934156) (lf 1761367) (lf 1761367)) (lf 68727731871803) (lf 8855274911780210950174)) (node (node (lf 67624059232283) (lf 141298384650278) (lf 67624059232283) (lf 67624059232283)) (node (lf 6241869853) (lf 9076491716680959082510) (lf 6241869853) (lf 6241869853)) (lf 3522841) (lf 8043618180232095678508))) (node (node (node (lf 47830836387863) (lf 8043735281518988918842) (lf 47830836387863) (lf 47830836387863)) (node (lf 118211393167559) (lf 1126030759531855982) (lf 118211393167559) (lf 118211393167559)) (node (lf 16040943819) (lf 135247849619478) (lf 16040943819) (lf 16040943819)) (lf 6862900443329807499280)) (node (node (lf 15369412777) (lf 9372063002007264231514) (lf 15369412777) (lf 15369412777)) (node (lf 8191291231262545068174) (lf 909818389160312840) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 139104664461493) (lf 1044943972181000242) (lf 139104664461493) (lf 139104664461493)) (lf 7896044218846057807900)) (node (node (lf 32439284441139) (lf 10804936724) (lf 32439284441139) (lf 32439284441139)) (node (lf 5973401685) (lf 84665750994956) (lf 5973401685) (lf 5973401685)) (lf 8389566557) (lf 9150666011339979096094)) (node (node (lf 137451571470490) (lf 8657600562) (lf 137451571470490) (lf 137451571470490)) (node (lf 6376087639) (lf 8781695092272004923406) (lf 6376087639) (lf 6376087639)) (lf 3391803) (lf 9150666019036560490540)))) (node (node (node (node (lf 319503) (lf 9150548926545760272430) (lf 319503) (lf 319503)) (node (lf 4228309039) (lf 141303216980036) (lf 4228309039) (lf 4228309039)) (node (lf 761945) (lf 108856349327380) (lf 761945) (lf 761945)) (lf 3473755)) (node (node (lf 31887850700827) (lf 9371873840927309676616) (lf 31887850700827) (lf 31887850700827)) (node (lf 1663051) (lf 747675606019325960) (lf 1663051) (lf 1663051)) (node (lf 140203907735787) (lf 84666959151130) (lf 140203907735787) (lf 140203907735787)) (lf 8043483061248158040088)) (node (node (lf 15637749927) (lf 17247535112) (lf 15637749927) (lf 15637749927)) (node (lf 49483795300435) (lf 135247849619464) (lf 49483795300435) (lf 49483795300435)) (node (lf 140204444672183) (lf 1126015363751493700) (lf 140204444672183) (lf 140204444672183)) (lf 7527046288075924013086)) (node (node (lf 65424633159703) (lf 141303216979990) (lf 65424633159703) (lf 65424633159703)) (node (lf 52232909905947) (lf 1044943972181000204) (lf 52232909905947) (lf 52232909905947)) (lf 9445881521099734106334) (lf 7822320299542938452008))) (node (node (node (lf 25840603766799) (lf 8855364995867386429492) (lf 25840603766799) (lf 25840603766799)) (node (lf 1056831) (lf 1157560357452955718) (lf 1056831) (lf 1056831)) (node (lf 9445732885817342951584) (lf 1044919782924828694) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3424633)) (node (node (lf 85837127663781805736230924) (lf 9298113888429124780108) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 6241755211) (lf 111055640625160) (lf 6241755211) (lf 6241755211)) (node (lf 7584161873) (lf 1071947978161668134) (lf 7584161873) (lf 7584161873)) (lf 6862900449926877265948)) (node (node (lf 7449485359) (lf 88521021014028) (lf 7449485359) (lf 7449485359)) (node (lf 51132995625029) (lf 1108013059601661960) (lf 51132995625029) (lf 51132995625029)) (node (lf 113643749955258445950812216) (lf 8781695129655400267858) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 9150395795362336374814)) (node (node (lf 4427475312559356444696) (lf 1157540563290570778) (lf 4427475312559356444696) (lf 4427475312559356444696)) (node (lf 138003676356811) (lf 747675606019391502) (lf 138003676356811) (lf 138003676356811)) (lf 3514795) (lf 9371927866530652176424))) (node (node (node (lf 82209907429036952849055752) (lf 9150666024534118629430) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 2105521) (lf 1071972168693039186) (lf 2105521) (lf 2105521)) (node (lf 65977744687144) (lf 108856349179926) (lf 65977744687144) (lf 65977744687144)) (lf 3473791)) (node (node (lf 270367) (lf 9298276022413756923988) (lf 270367) (lf 270367)) (node (lf 61028197556239) (lf 135247849242632) (lf 61028197556239) (lf 61028197556239)) (node (lf 68727597867061) (lf 9224416963235979001894) (lf 68727597867061) (lf 68727597867061)) (lf 6715398554930970476572)) (node (node (lf 3288703017) (lf 1157533965415399438) (lf 3288703017) (lf 3288703017)) (node (lf 65426781003799) (lf 130849265844236) (lf 65426781003799) (lf 65426781003799)) (lf 140204713140459) (lf 8043681222930297585694)) (node (node (lf 67624193450011) (lf 1157536166049300518) (lf 67624193450011) (lf 67624193450011)) (node (lf 8389369933) (lf 9224119712466432475150) (lf 8389369933) (lf 8389369933)) (lf 3473693) (lf 7896107278036934131756))) (node (node (node (lf 5838921751) (lf 9298122885732774887482) (lf 5838921751) (lf 5838921751)) (node (lf 14362984647) (lf 1126035157578367094) (lf 14362984647) (lf 14362984647)) (node (lf 8389533741) (lf 1044943972181000214) (lf 8389533741) (lf 8389533741)) (lf 9150296708473952649232)) (node (node (lf 125356406571176) (lf 88520216551438) (lf 125356406571176) (lf 125356406571176)) (node (lf 7583965263) (lf 1125991174495322120) (lf 7583965263) (lf 7583965263)) (node (lf 9298276040563618382004) (lf 1098993765584617522) (lf 9298276040563618382004) (lf 9298276040563618382004)) (lf 9297996768450533867548)) (node (node (lf 1482805) (lf 141300800765972) (lf 1482805) (lf 1482805)) (node (lf 8120901717) (lf 91264028819468) (lf 8120901717) (lf 8120901717)) (lf 1153060609606975676) (lf 9372080983420424912926)) (node (node (lf 4094124061) (lf 141300800766002) (lf 4094124061) (lf 4094124061)) (node (lf 8523604055) (lf 3355623444) (lf 8523604055) (lf 8523604055)) (lf 3440961) (lf 7896026214343152943150)))) (node (node (node (node (lf 581671) (lf 9298239972726016966702) (lf 581671) (lf 581671)) (node (lf 8523341871) (lf 137447141310497) (lf 8523341871) (lf 8523341871)) (node (lf 1827037) (lf 137447141310484) (lf 1827037) (lf 1827037)) (lf 3408225)) (node (node (lf 119857371906203) (lf 8855401035659521736776) (lf 119857371906203) (lf 119857371906203)) (node (lf 6040420427) (lf 909805195020582920) (lf 6040420427) (lf 6040420427)) (node (lf 132507191861423) (lf 1125984577425653786) (lf 132507191861423) (lf 132507191861423)) (lf 9150296712871999160344)) (node (node (lf 3959808045) (lf 141300800765960) (lf 3959808045) (lf 3959808045)) (node (lf 120410953392339) (lf 1098987168514752520) (lf 120410953392339) (lf 120410953392339)) (node (lf 140204310192311) (lf 1126030756914511940) (lf 140204310192311) (lf 140204310192311)) (lf 6641611579735509680158)) (node (node (lf 104465954168998) (lf 141304022384662) (lf 104465954168998) (lf 104465954168998)) (node (lf 50033349713947) (lf 1071972167417741324) (lf 50033349713947) (lf 50033349713947)) (lf 2105473) (lf 9371846801737359360040))) (node (node (node (lf 113811198828687) (lf 9297996782744185028662) (lf 113811198828687) (lf 113811198828687)) (node (lf 1564857) (lf 1157562556476244038) (lf 1564857) (lf 1564857)) (node (lf 16242262244) (lf 1125984577425457174) (lf 16242262244) (lf 16242262244)) (lf 3539321)) (node (node (lf 17044242358287) (lf 9298239989218691383372) (lf 17044242358287) (lf 17044242358287)) (node (lf 5167947789) (lf 135247849226248) (lf 5167947789) (lf 5167947789)) (node (lf 1153054011731804336) (lf 1044926379994939430) (lf 1153054011731804336) (lf 1153054011731804336)) (lf 7822131141761518780444)) (node (node (lf 7449468943) (lf 115459526115340) (lf 7449468943) (lf 7449468943)) (node (lf 64327135158293) (lf 1108019656671526920) (lf 64327135158293) (lf 64327135158293)) (lf 136905775554777) (lf 8855256897381701435422)) (node (node (lf 16711622839) (lf 1071945232335880218) (lf 16711622839) (lf 16711622839)) (node (lf 138003407790235) (lf 909805195020648462) (lf 138003407790235) (lf 138003407790235)) (lf 3440913) (lf 7527055302971760164908))) (node (node (node (lf 29139004497941) (lf 8043681238323460374586) (lf 29139004497941) (lf 29139004497941)) (node (lf 46184589230149) (lf 1157562557281550418) (lf 46184589230149) (lf 46184589230149)) (node (lf 132506789159081) (lf 135247849472022) (lf 132506789159081) (lf 132506789159081)) (lf 6346364587667236257808)) (node (node (lf 1319071) (lf 9150666042126304673878) (lf 1319071) (lf 1319071)) (node (lf 114912858267791) (lf 891797393312530440) (lf 114912858267791) (lf 114912858267791)) (node (lf 65978550091828) (lf 108856349327410) (lf 65978550091828) (lf 65978550091828)) (lf 8043591149838238384156)) (node (node (lf 11879702701) (lf 1157555955648282638) (lf 11879702701) (lf 11879702701)) (node (lf 135804250415303) (lf 4563582988) (lf 135804250415303) (lf 135804250415303)) (lf 9372081034554964132026) (lf 9150512888952648220702)) (node (node (lf 8254873627) (lf 1157552658723962918) (lf 8254873627) (lf 8254873627)) (node (lf 16980353243) (lf 909805195021025294) (lf 16980353243) (lf 16980353243)) (lf 3490079) (lf 9298077842039919706156))) (node (node (node (lf 31337759285257) (lf 9298140900131284402234) (lf 31337759285257) (lf 31337759285257)) (node (lf 57729259986953) (lf 91262015340552) (lf 57729259986953) (lf 57729259986953)) (node (lf 8322416684) (lf 1044946171204288534) (lf 8322416684) (lf 8322416684)) (lf 6862963493724590800912)) (node (node (lf 29689901285415) (lf 141300800765985) (lf 29689901285415) (lf 29689901285415)) (node (lf 5436416017) (lf 115454224252936) (lf 5436416017) (lf 5436416017)) (node (lf 2023543) (lf 1071965570347876420) (lf 2023543) (lf 2023543)) (lf 8043708243428550230044)) (node (node (lf 64324987412501) (lf 141297579147286) (lf 64324987412501) (lf 64324987412501)) (node (lf 8120901657) (lf 4563812364) (lf 8120901657) (lf 8120901657)) (lf 69827243729007) (lf 9150368779262130241576)) (node (node (lf 4094009373) (lf 141303216980018) (lf 4094009373) (lf 4094009373)) (node (lf 8523603999) (lf 115454224023572) (lf 8523603999) (lf 8523603999)) (lf 3547567) (lf 8043618181331607306286)))) (node (node (node (node (lf 40133852274697) (lf 8855256909476329340980) (lf 40133852274697) (lf 40133852274697)) (node (lf 12819292335) (lf 1157536168196784198) (lf 12819292335) (lf 12819292335)) (node (lf 1810641) (lf 1098987168514752532) (lf 1810641) (lf 1810641)) (lf 3514795)) (node (node (lf 1286173) (lf 9371927884122838220872) (lf 1286173) (lf 1286173)) (node (lf 119860593524939) (lf 1107963581577674760) (lf 119860593524939) (lf 119860593524939)) (node (lf 140203773255855) (lf 8560181047596826542106) (lf 140203773255855) (lf 140203773255855)) (lf 8043618169236979400728)) (node (node (lf 475182) (lf 141303753916424) (lf 475182) (lf 475182)) (node (lf 119861130461395) (lf 1098989367538040840) (lf 119861130461395) (lf 119861130461395)) (node (lf 1144050661371592886) (lf 8560235114981610897478) (lf 1144050661371592886) (lf 1144050661371592886)) (lf 9150368773764572102686)) (node (node (lf 135252682399910) (lf 84666959011866) (lf 135252682399910) (lf 135252682399910)) (node (lf 104576584825608357357961242) (lf 1108016358136594444) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 1056881) (lf 8855364989270316662824))) (node (node (node (lf 927837191354318991) (lf 7822338321638029361206) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 1548473) (lf 1157552661139882058) (lf 1548473) (lf 1548473)) (node (lf 1908841) (lf 909818389160312854) (lf 1908841) (lf 1908841)) (lf 3441021)) (node (node (lf 52228882915343) (lf 9150666037728258162766) (lf 52228882915343) (lf 52228882915343)) (node (lf 120960239378634) (lf 3355623432) (lf 120960239378634) (lf 120960239378634)) (node (lf 16577896691) (lf 9224263840848648126502) (lf 16577896691) (lf 16577896691)) (lf 9150296715071022415900)) (node (node (lf 105015105872015) (lf 141303753916428) (lf 105015105872015) (lf 105015105872015)) (node (lf 134705007206611) (lf 78069889089548) (lf 134705007206611) (lf 134705007206611)) (lf 9445854496202495295672) (lf 7600896314765679738910)) (node (node (lf 16711622825) (lf 1107974029354909722) (lf 16711622825) (lf 16711622825)) (node (lf 9224371956933029609626) (lf 1107963581577740302) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3408153) (lf 9371729710346070769708))) (node (node (node (lf 46181367611413) (lf 9150503897146556252218) (lf 46181367611413) (lf 46181367611413)) (node (lf 1630279) (lf 1126027460996972648) (lf 1630279) (lf 1630279)) (node (lf 1080992018976014504) (lf 115454224400406) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 6862891436130552741904)) (node (node (lf 12148121769) (lf 9150666044325327929434) (lf 12148121769) (lf 12148121769)) (node (lf 131405532717199) (lf 1107970178647539720) (lf 131405532717199) (lf 131405532717199)) (node (lf 139104933028053) (lf 130849266237490) (lf 139104933028053) (lf 139104933028053)) (lf 7379535384781250838556)) (node (node (lf 16174686381) (lf 1157560353694859278) (lf 16174686381) (lf 16174686381)) (node (lf 9076798002144061571270) (lf 130849265860620) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 8389615733) (lf 8855419026968287068190)) (node (node (lf 104466222637210) (lf 1157560355305472038) (lf 104466222637210) (lf 104466222637210)) (node (lf 14832803997) (lf 1098956382189158414) (lf 14832803997) (lf 14832803997)) (lf 3359023) (lf 8855401020266358947884))) (node (node (node (lf 118759605141657) (lf 9372026955618059157562) (lf 118759605141657) (lf 118759605141657)) (node (lf 57730333745161) (lf 111055640559624) (lf 57730333745161) (lf 57730333745161)) (node (lf 69826572574799) (lf 1044950569250865174) (lf 69826572574799) (lf 69826572574799)) (lf 9297933711458680799248)) (node (node (lf 12215238823) (lf 137449759055994) (lf 12215238823) (lf 12215238823)) (node (lf 16174948559) (lf 135247849472008) (lf 16174948559) (lf 16174948559)) (node (lf 69826975031351) (lf 945866977925742660) (lf 69826975031351) (lf 69826975031351)) (lf 8855419025868775440412)) (node (node (lf 1499191) (lf 108862456250390) (lf 1499191) (lf 1499191)) (node (lf 14564384921) (lf 115454224400396) (lf 14564384921) (lf 14564384921)) (lf 69826975227967) (lf 7379535391378320605224)) (node (node (lf 16980091067) (lf 108856349327393) (lf 16980091067) (lf 16980091067)) (node (lf 14967038159) (lf 747682203089190932) (lf 14967038159) (lf 14967038159)) (lf 3539279) (lf 7600959373956556062766))))) (node (node (node (node (node (lf 319497) (lf 8855364992568851546158) (lf 319497) (lf 319497)) (node (lf 4228341807) (lf 115457378631748) (lf 4228341807) (lf 4228341807)) (node (lf 17114587295) (lf 108856349179924) (lf 17114587295) (lf 17114587295)) (lf 3539287)) (node (node (lf 50029859676187) (lf 9298077857433082495048) (lf 50029859676187) (lf 50029859676187)) (node (lf 118761216090310) (lf 137447140851720) (lf 118761216090310) (lf 118761216090310)) (node (lf 69276749652014) (lf 1126035154961088534) (lf 69276749652014) (lf 69276749652014)) (lf 6346382606463792283672)) (node (node (lf 10920940896786848227336) (lf 88521021014024) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 14027399313) (lf 127550328700936) (lf 14027399313) (lf 14027399313)) (node (lf 69277219209270) (lf 1044950569250865220) (lf 69277219209270) (lf 69277219209270)) (lf 6862945487022662680606)) (node (node (lf 65424633258023) (lf 127554154201110) (lf 65424633258023) (lf 65424633258023)) (node (lf 51133398278171) (lf 137447141310476) (lf 51133398278171) (lf 51133398278171)) (lf 140204578889967) (lf 9371783751342576058408))) (node (node (node (lf 41784394776589) (lf 7527172400960118521908) (lf 41784394776589) (lf 41784394776589)) (node (lf 17114325151) (lf 1157552660871446598) (lf 17114325151) (lf 17114325151)) (node (lf 1777825) (lf 84665750994966) (lf 1777825) (lf 1777825)) (lf 3539313)) (node (node (lf 51129237069837) (lf 9372062992111659581512) (lf 51129237069837) (lf 51129237069837)) (node (lf 5436448843) (lf 3355607048) (lf 5436448843) (lf 5436448843)) (node (lf 1144045712696787118) (lf 91264028917798) (lf 1144045712696787118) (lf 1144045712696787118)) (lf 6420178592157042720796)) (node (node (lf 12617908397) (lf 17247141900) (lf 12617908397) (lf 12617908397)) (node (lf 48933972369477) (lf 1108000964973576200) (lf 48933972369477) (lf 48933972369477)) (node (lf 66528440295513) (lf 9002956974950468698186) (lf 66528440295513) (lf 66528440295513)) (lf 7822230222052832739358)) (node (node (lf 3825541145) (lf 1157533966220705818) (lf 3825541145) (lf 3825541145)) (node (lf 121510733439131) (lf 1071934784021889038) (lf 121510733439131) (lf 121510733439131)) (lf 3416479) (lf 8855419032465845207080))) (node (node (node (lf 82209907356971112272592904) (lf 9150512902146787754038) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 1515681) (lf 1157562556744679498) (lf 1515681) (lf 1515681)) (node (lf 65978214719560) (lf 1107976775717404694) (lf 65978214719560) (lf 65978214719560)) (lf 3383707)) (node (node (lf 999903581619609754) (lf 9150666041026793046100) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 61028197556295) (lf 127550328324104) (lf 61028197556295) (lf 61028197556295)) (node (lf 16846315731) (lf 9002956955159259398182) (lf 16846315731) (lf 16846315731)) (lf 6862963500321660567580)) (node (node (lf 3288719405) (lf 1157516373229092878) (lf 3288719405) (lf 3288719405)) (node (lf 65426915254355) (lf 111055640625164) (lf 65426915254355) (lf 65426915254355)) (lf 69827243499579) (lf 9150422816960100646942)) (node (node (lf 4228341811) (lf 91264028819489) (lf 4228341811) (lf 4228341811)) (node (lf 6241820749) (lf 9224065669270903930894) (lf 6241820749) (lf 6241820749)) (lf 3375389) (lf 8855274919476792344620))) (node (node (node (lf 47832447000599) (lf 8855392020763685584954) (lf 47832447000599) (lf 47832447000599)) (node (lf 117661570236615) (lf 1157562559160598638) (lf 117661570236615) (lf 117661570236615)) (node (lf 16846250187) (lf 137447141310486) (lf 16846250187) (lf 16846250187)) (lf 7526983229984559317008)) (node (node (lf 1876137) (lf 9298276037806919712880) (lf 1876137) (lf 1876137)) (node (lf 8781650092566125297806) (lf 945847186716147720) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 139104664330421) (lf 1098987168514752562) (lf 139104664330421) (lf 139104664330421)) (lf 8043618171436002656284)) (node (node (lf 3624304691) (lf 17247535124) (lf 3624304691) (lf 3624304691)) (node (lf 5973401673) (lf 84666958954508) (lf 5973401673) (lf 5973401673)) (lf 8389566525) (lf 9298239963929923944478)) (node (node (lf 137451705688218) (lf 17247535154) (lf 137451705688218) (lf 137451705688218)) (node (lf 6376087631) (lf 9003056021156922195982) (lf 6376087631) (lf 6376087631)) (lf 3506491) (lf 9372026947921477763116)))) (node (node (node (node (lf 581647) (lf 9371909855430677545006) (lf 581647) (lf 581647)) (node (lf 4228309023) (lf 134148203773985) (lf 4228309023) (lf 4228309023)) (node (lf 1056857) (lf 111055641018388) (lf 1056857) (lf 1056857)) (lf 3490139)) (node (node (lf 49481915809819) (lf 8855392028460266979400) (lf 49481915809819) (lf 49481915809819)) (node (lf 50033081294923) (lf 78068681129992) (lf 50033081294923) (lf 50033081294923)) (node (lf 132507192090799) (lf 945840589646479386) (lf 132507192090799) (lf 132507192090799)) (lf 6862900447727854010392)) (node (node (lf 128104984289447) (lf 108862456250376) (lf 128104984289447) (lf 128104984289447)) (node (lf 5772050515) (lf 137447141310472) (lf 5772050515) (lf 5772050515)) (node (lf 136905775308983) (lf 1071984262045827140) (lf 136905775308983) (lf 136905775308983)) (lf 8043555122140730982430)) (node (node (lf 93696104730989123407855638) (lf 134151224066070) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 52232909840411) (lf 1126008766681628684) (lf 52232909840411) (lf 52232909840411)) (lf 9445881521099733975230) (lf 7896107275837910876200))) (node (node (node (lf 43432789811215) (lf 8855419039062914973748) (lf 43432789811215) (lf 43432789811215)) (node (lf 466993) (lf 1126008766681628705) (lf 466993) (lf 466993)) (node (lf 1925349) (lf 1071941381091704854) (lf 1925349) (lf 1925349)) (lf 3449251)) (node (node (lf 990895282853224602) (lf 8855401037858544992332) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 5167996941) (lf 115454224007176) (lf 5167996941) (lf 5167996941)) (node (lf 7584161841) (lf 1098969576328544294) (lf 7584161841) (lf 7584161841)) (lf 7379409283991684235292)) (node (node (lf 3154436111) (lf 10805084172) (lf 3154436111) (lf 3154436111)) (node (lf 64327672045651) (lf 1099009158747635720) (lf 64327672045651) (lf 64327672045651)) (node (lf 113643749955258445145505848) (lf 9224480053213180903534) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 9297969747952281223198)) (node (node (lf 12416639157) (lf 1044919782924886042) (lf 12416639157) (lf 12416639157)) (node (lf 138003407855819) (lf 78068681195534) (lf 138003407855819) (lf 138003407855819)) (lf 3547567) (lf 9298239969427482083368))) (node (node (node (lf 936845490254913678) (lf 9372026953419035902006) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 2105505) (lf 1157555960211685458) (lf 2105505) (lf 2105505)) (node (lf 136904835899593) (lf 111055640870934) (lf 136904835899593) (lf 136904835899593)) (lf 3506559)) (node (node (lf 270365) (lf 8855419057754612645974) (lf 270365) (lf 270365)) (node (lf 100949364644900102929432590) (lf 137447140933640) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 66528305913909) (lf 9003083055948826001446) (lf 66528305913909) (lf 66528305913909)) (lf 6862972507520915324956)) (node (node (lf 3288702993) (lf 945844441963970574) (lf 3288702993) (lf 3288702993)) (node (lf 65426780905495) (lf 134148203380748) (lf 65426780905495) (lf 65426780905495)) (lf 9372081034555501134042) (lf 8043699237328807100446)) (node (node (lf 3959840795) (lf 1157540564095877158) (lf 3959840795) (lf 3959840795)) (node (lf 8389369885) (lf 78069889384462) (lf 8389369885) (lf 8389369885)) (lf 3490077) (lf 7600977387255553949740))) (node (node (node (lf 387339256781275159) (lf 9371909862027747311674) (lf 387339256781275159) (lf 387339256781275159)) (node (lf 1646665) (lf 1157562559697469558) (lf 1646665) (lf 1646665)) (node (lf 7583932461) (lf 1071965570347876374) (lf 7583932461) (lf 7583932461)) (lf 9297870661063897497616)) (node (node (lf 1368103) (lf 10805583892) (lf 1368103) (lf 1368103)) (node (lf 5436465169) (lf 4563812360) (lf 5436465169) (lf 5436465169)) (node (lf 9150688575524852891828) (lf 909835981346619460) (lf 9150688575524852891828) (lf 9150688575524852891828)) (lf 9371783744745506291740)) (node (node (lf 31339638579221) (lf 141301337702420) (lf 31339638579221) (lf 31339638579221)) (node (lf 5973385241) (lf 891803990382395404) (lf 5973385241) (lf 5973385241)) (lf 1153060609606779068) (lf 7527046293573482151976)) (node (node (lf 8389107771) (lf 141301337702450) (lf 8389107771) (lf 8389107771)) (node (lf 6376054815) (lf 4563582996) (lf 6376054815) (lf 6376054815)) (lf 3473729) (lf 9150404811357684154414)))) (node (node (node (node (lf 1677860873) (lf 9372026949020989390894) (lf 1677860873) (lf 1677860873)) (node (lf 8523341855) (lf 137449758998596) (lf 8523341855) (lf 8523341855)) (node (lf 1827025) (lf 909835981346619412) (lf 1827025) (lf 1827025)) (lf 3440993)) (node (node (lf 981886983952629915) (lf 9150548940839411433544) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 6040436811) (lf 945833992576417800) (lf 6040436811) (lf 6040436811)) (node (lf 140203773485263) (lf 891797393312874522) (lf 140203773485263) (lf 140203773485263)) (lf 9297870665461944008728)) (node (node (lf 3892690988) (lf 141302814277640) (lf 3892690988) (lf 3892690988)) (node (lf 133605361361107) (lf 1107994367903711240) (lf 133605361361107) (lf 133605361361107)) (node (lf 1144050661371822294) (lf 1126034055449444420) (lf 1144050661371822294) (lf 1144050661371822294)) (lf 6862972508620426952734)) (node (node (lf 1107989974287311014) (lf 747686059164614682) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 67626072694811) (lf 1098993765584617484) (lf 67626072694811) (lf 67626072694811)) (lf 1056895) (lf 8855355982071061905448))) (node (node (node (lf 95668115996815) (lf 9371783759039157452854) (lf 95668115996815) (lf 95668115996815)) (node (lf 1564849) (lf 945866983227408458) (lf 1564849) (lf 1564849)) (node (lf 16443580645) (lf 91262820859926) (lf 16443580645) (lf 16443580645)) (lf 3375485)) (node (node (lf 34636696870935) (lf 9372026965513663807564) (lf 34636696870935) (lf 34636696870935)) (node (lf 120960239378634) (lf 137447140917256) (lf 120960239378634) (lf 120960239378634)) (node (lf 1153054011731607728) (lf 1071947978161815590) (lf 1153054011731607728) (lf 1153054011731607728)) (lf 7895918118056491204636)) (node (node (lf 91277957943850287122137102) (lf 141301337702412) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 64327135043605) (lf 1126034055449444360) (lf 64327135043605) (lf 64327135043605)) (lf 9445854497302812360920) (lf 9297978755151535980574)) (node (node (lf 12416622761) (lf 1157555956453589018) (lf 12416622761) (lf 12416622761)) (node (lf 9224371956933029675210) (lf 945833992576483342) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3457297) (lf 7600842279266732589100))) (node (node (node (lf 46731190542357) (lf 8855337977568157040698) (lf 46731190542357) (lf 46731190542357)) (node (lf 5100863557) (lf 1157555961688080488) (lf 5100863557) (lf 5100863557)) (node (lf 136904835670185) (lf 137447141163030) (lf 136904835670185) (lf 136904835670185)) (lf 7526956208386795044880)) (node (node (lf 1319069) (lf 9298239994716249522262) (lf 1319069) (lf 1319069)) (node (lf 122609439695047) (lf 909811792090447880) (lf 122609439695047) (lf 122609439695047)) (node (lf 139104664576213) (lf 111055641018418) (lf 139104664576213) (lf 139104664576213)) (lf 6863008536317934354460)) (node (node (lf 11879702697) (lf 1098966829294845966) (lf 11879702697) (lf 11879702697)) (node (lf 122609976631495) (lf 108856348950540) (lf 122609976631495) (lf 122609976631495)) (lf 9298289549712696230074) (lf 9298086841542593069086)) (node (node (lf 94905178124558541550665754) (lf 1071947978161569825) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14832853149) (lf 945833992576860174) (lf 14832853149) (lf 14832853149)) (lf 3424553) (lf 9371864818334892130348))) (node (node (node (lf 84628054252200188107210772) (lf 9371927876426256826426) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 44535120437257) (lf 3355541512) (lf 44535120437257) (lf 44535120437257)) (node (lf 7516815404) (lf 1071967769371164694) (lf 7516815404) (lf 7516815404)) (lf 7527046280379342618640)) (node (node (lf 100617059377319) (lf 141303216980001) (lf 100617059377319) (lf 100617059377319)) (node (lf 7583965201) (lf 127550328553480) (lf 7583965201) (lf 7583965201)) (node (lf 69827109511255) (lf 1098987168514752580) (lf 69827109511255) (lf 69827109511255)) (lf 8043735265026314502172)) (node (node (lf 11363716799950966136852) (lf 141298384551958) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 14564384981) (lf 115454224252940) (lf 14564384981) (lf 14564384981)) (lf 69827243663455) (lf 7379517376979811090472)) (node (node (lf 8389107757) (lf 141303619682354) (lf 8389107757) (lf 8389107757)) (node (lf 14967070935) (lf 127550328324116) (lf 14967070935) (lf 14967070935)) (lf 3457353) (lf 8855274920576303972398)))) (node (node (node (node (lf 24740957921293) (lf 9297978767246163886132) (lf 24740957921293) (lf 24740957921293)) (node (lf 12819292319) (lf 945864778902454305) (lf 12819292319) (lf 12819292319)) (node (lf 2105565) (lf 1126008766681628692) (lf 2105565) (lf 2105565)) (lf 3539297)) (node (node (lf 15944730714125) (lf 9150666034429723279432) (lf 15944730714125) (lf 15944730714125)) (node (lf 128656686547147) (lf 1125977980355592200) (lf 128656686547147) (lf 128656686547147)) (node (lf 1144046262788374734) (lf 9224317877447106904090) (lf 1144046262788374734) (lf 1144046262788374734)) (lf 8855355973274968883224)) (node (node (lf 1417261) (lf 137449758998536) (lf 1417261) (lf 1417261)) (node (lf 133055269994707) (lf 1107996566926999560) (lf 133055269994707) (lf 133055269994707)) (node (lf 2039929) (lf 8781596043866528170054) (lf 2039929) (lf 2039929)) (lf 9297942726354516951070)) (node (node (lf 3825655833) (lf 88521021358106) (lf 3825655833) (lf 3825655833)) (node (lf 104576584825608357357895706) (lf 78066802130958) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 2105599) (lf 9150512894450206359592))) (node (node (node (lf 113261375897743) (lf 7896125297933001785398) (lf 113261375897743) (lf 113261375897743)) (node (lf 1548465) (lf 1157555959674814538) (lf 1548465) (lf 1548465)) (node (lf 66528037642313) (lf 945847186716147734) (lf 66528037642313) (lf 66528037642313)) (lf 3473789)) (node (node (lf 52231030431771) (lf 9298239990318203011150) (lf 52231030431771) (lf 52231030431771)) (node (lf 14765629642) (lf 4563582984) (lf 14765629642) (lf 14765629642)) (node (lf 16846332147) (lf 8560199068592405823526) (lf 16846332147) (lf 16846332147)) (lf 9297870667660967264284)) (node (node (lf 131403384938639) (lf 88520215674894) (lf 131403384938639) (lf 131403384938639)) (node (lf 1098999269854716114) (lf 891790796242665484) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 2056315) (lf 7822257243650597011486)) (node (node (lf 1531963) (lf 1157560354500165658) (lf 1531963) (lf 1531963)) (node (lf 6241869909) (lf 6125012664882062114830) (lf 6241869909) (lf 6241869909)) (lf 3424537) (lf 7527091331768779194412))) (node (node (node (lf 46182978256917) (lf 9298077849736501100602) (lf 46182978256917) (lf 46182978256917)) (node (lf 47834058006599) (lf 1157562558757945448) (lf 47834058006599) (lf 47834058006599)) (node (lf 1117020815994978472) (lf 127550328700950) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 8043483056850111528976)) (node (node (lf 1417385) (lf 9298239996915272777818) (lf 1417385) (lf 1417385)) (node (lf 122609439662223) (lf 91262820859912) (lf 122609439662223) (lf 122609439662223)) (node (lf 139104933028021) (lf 134148203774002) (lf 139104933028021) (lf 139104933028021)) (lf 7527109337371195686940)) (node (node (lf 11879653521) (lf 1125988427059118094) (lf 11879653521) (lf 11879653521)) (node (lf 999917878962176198) (lf 134148203397132) (lf 999917878962176198) (lf 999917878962176198)) (lf 68727732084797) (lf 9150566932148176764958)) (node (node (lf 137451705696443) (lf 1125991177113255974) (lf 137451705696443) (lf 137451705696443)) (node (lf 16980353229) (lf 9002902898769591320590) (lf 16980353229) (lf 16980353229)) (lf 3440943) (lf 9150548925446248644652))) (node (node (node (lf 118759605141657) (lf 9298276008120105762874) (lf 118759605141657) (lf 118759605141657)) (node (lf 99135164195684672269221896) (lf 115454223941640) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 69826572574767) (lf 1071984262045827094) (lf 69826572574767) (lf 69826572574767)) (lf 8043618164838932889616)) (node (node (lf 1384489) (lf 10804625416) (lf 1384489) (lf 1384489)) (node (lf 14027448465) (lf 137447141163016) (lf 14027448465) (lf 14027448465)) (node (lf 69277286588502) (lf 1044946171204288580) (lf 69277286588502) (lf 69277286588502)) (lf 9150566931048665137180)) (node (node (lf 65424767508531) (lf 141300532297750) (lf 65424767508531) (lf 65424767508531)) (node (lf 14564368585) (lf 127550328700940) (lf 14564368585) (lf 14564368585)) (lf 115457138711704186634747966) (lf 8043618178033072422952)) (node (node (lf 16980091061) (lf 108860308766788) (lf 16980091061) (lf 16980091061)) (node (lf 17114587351) (lf 891797393312530452) (lf 17114587351) (lf 17114587351)) (lf 3391829) (lf 8855337970971087274030))))) (node (node (node (node (node (lf 581641) (lf 9150512897748741242926) (lf 581641) (lf 581641)) (node (lf 4228341791) (lf 141301337702468) (lf 4228341791) (lf 4228341791)) (node (lf 778329) (lf 115454224252948) (lf 778329) (lf 778329)) (lf 3359067)) (node (node (lf 50031738724379) (lf 8855365006862502707272) (lf 50031738724379) (lf 50031738724379)) (node (lf 1044953874766045382) (lf 78066667864072) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 61580100878382) (lf 7305658335394219212826) (lf 61580100878382) (lf 61580100878382)) (lf 6862891440528599253016)) (node (node (lf 11879653543) (lf 10804936712) (lf 11879653543) (lf 11879653543)) (node (lf 1728595) (lf 130849266237448) (lf 1728595) (lf 1728595)) (node (lf 136905775538391) (lf 1071972167417741380) (lf 136905775538391) (lf 136905775538391)) (lf 8043537107742221467678)) (node (node (lf 65424633258007) (lf 141302814277654) (lf 65424633258007) (lf 65424633258007)) (node (lf 67626206978075) (lf 909835981346619404) (lf 67626206978075) (lf 67626206978075)) (lf 140204578889951) (lf 7527172394363048755240))) (node (node (node (lf 41784394874893) (lf 7822338320538517733428) (lf 41784394874893) (lf 41784394874893)) (node (lf 516153) (lf 1157555959406379078) (lf 516153) (lf 516153)) (node (lf 2105553) (lf 84666958954518) (lf 2105553) (lf 2105553)) (lf 3375481)) (node (node (lf 85837127663781805736280084) (lf 8855365009061525962828) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 5167996997) (lf 4563566600) (lf 5167996997) (lf 5167996997)) (node (lf 1974385) (lf 891803990382493734) (lf 1974385) (lf 1974385)) (lf 6641539521041959993372)) (node (node (lf 1433647) (lf 10804707340) (lf 1433647) (lf 1433647)) (node (lf 64327403610195) (lf 1126015363751493640) (lf 64327403610195) (lf 64327403610195)) (node (lf 66528440295481) (lf 9076870052035007725642) (lf 66528440295481) (lf 66528440295481)) (lf 8043591150937750011934)) (node (node (lf 8120639529) (lf 909815645750247450) (lf 8120639529) (lf 8120639529)) (node (lf 122610245066955) (lf 1098956382188765198) (lf 122610245066955) (lf 122610245066955)) (lf 3449251) (lf 9150566937645734903848))) (node (node (node (lf 82209907429036952849072140) (lf 8855401025763917086774) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 2105529) (lf 1157552661676752978) (lf 2105529) (lf 2105529)) (node (lf 65978214719528) (lf 1125991174495322134) (lf 65978214719528) (lf 65978214719528)) (lf 3408255)) (node (node (lf 999903581619609742) (lf 9298239993616737894484) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 43435743043599) (lf 130849265860616) (lf 43435743043599) (lf 43435743043599)) (node (lf 2007157) (lf 8781695105466144456742) (lf 2007157) (lf 2007157)) (lf 8043555121041219354652)) (node (node (lf 3288719377) (lf 88520215904270) (lf 3288719377) (lf 3288719377)) (node (lf 65426781003847) (lf 115454224007180) (lf 65426781003847) (lf 65426781003847)) (lf 68177976049722) (lf 9297996769550045495326)) (node (node (lf 4228341787) (lf 141298384797734) (lf 4228341787) (lf 4228341787)) (node (lf 8389369941) (lf 747675606824828942) (lf 8389369941) (lf 8389369941)) (lf 3391773) (lf 9297996777246626889772))) (node (node (node (lf 5838725143) (lf 8043744288718243676218) (lf 5838725143) (lf 5838725143)) (node (lf 13826064583) (lf 1157560360539963508) (lf 13826064583) (lf 13826064583)) (node (lf 137454927306954) (lf 909835981346619414) (lf 137454927306954) (lf 137454927306954)) (lf 8043492064049366286352)) (node (node (lf 1482925) (lf 9372063014101892137072) (lf 1482925) (lf 1482925)) (node (lf 8781650092566125265038) (lf 1098969576328445960) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 9298276040563618513108) (lf 1126008766681628722) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 8855274910680699322396)) (node (node (lf 3892740147) (lf 108856349040660) (lf 3892740147) (lf 3892740147)) (node (lf 5973401625) (lf 1125984577425457164) (lf 5973401625) (lf 5973401625)) (lf 114852675792889672658288700) (lf 9372026940224896368670)) (node (node (lf 4094124085) (lf 108862456250418) (lf 4094124085) (lf 4094124085)) (node (lf 8523604059) (lf 9076870019049658892302) (lf 8523604059) (lf 8523604059)) (lf 3375425) (lf 9298276000423524368428)))) (node (node (node (node (lf 319511) (lf 8855419035764380090414) (lf 319511) (lf 319511)) (node (lf 8523341879) (lf 141303619682372) (lf 8523341879) (lf 8523341879)) (node (lf 729121) (lf 130849266237460) (lf 729121) (lf 729121)) (lf 3539291)) (node (node (lf 120409073885339) (lf 9150539933640156676168) (lf 120409073885339) (lf 120409073885339)) (node (lf 49483258363979) (lf 78069889089544) (lf 49483258363979) (lf 49483258363979)) (node (lf 140203907735759) (lf 1044919782925025306) (lf 140203907735759) (lf 140203907735759)) (lf 8043492068447412797464)) (node (node (lf 128105521160359) (lf 141300532297736) (lf 128105521160359) (lf 128105521160359)) (node (lf 6040485971) (lf 909835981346619400) (lf 6040485971) (lf 6040485971)) (node (lf 140204310421719) (lf 1126027458379579460) (lf 140204310421719) (lf 140204310421719)) (lf 9297933719155262193694)) (node (node (lf 135802102669479) (lf 141303753916438) (lf 135802102669479) (lf 135802102669479)) (node (lf 67626341195803) (lf 945866977925742604) (lf 67626341195803) (lf 67626341195803)) (lf 9445881521099197104318) (lf 8043681228427855724584))) (node (node (node (lf 43433863553039) (lf 9372026952319524274228) (lf 43433863553039) (lf 43433863553039)) (node (lf 96718788214909369626001440) (lf 1126008769299300422) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1990885) (lf 1098962979258581014) (lf 1990885) (lf 1990885)) (lf 3473785)) (node (node (lf 120958896832669) (lf 8855419052257054507084) (lf 120958896832669) (lf 120958896832669)) (node (lf 5436448837) (lf 127550328307720) (lf 5436448837) (lf 5436448837)) (node (lf 7583965233) (lf 891803990382641190) (lf 7583965233) (lf 7583965233)) (lf 7526983236581629083676)) (node (node (lf 7449468967) (lf 17247535116) (lf 7449468967) (lf 7449468967)) (node (lf 64327135158341) (lf 1108016358136594440) (lf 64327135158341) (lf 64327135158341)) (lf 113643749955257345633878072) (lf 6863008537417445982238)) (node (node (lf 12416639145) (lf 1044923634571608090) (lf 12416639145) (lf 12416639145)) (node (lf 120410684874907) (lf 78069889155086) (lf 120410684874907) (lf 120410684874907)) (lf 3383707) (lf 9372026945722454507560))) (node (node (node (lf 936845490254913678) (lf 9298276005921082507318) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 9445588753034933305504) (lf 1157559258746617938) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 136905372803273) (lf 115454224252950) (lf 136905372803273) (lf 136905372803273)) (lf 3539327)) (node (node (lf 270361) (lf 9298140915524447191126) (lf 270361) (lf 270361)) (node (lf 114912858300615) (lf 747682203089190920) (lf 114912858300615) (lf 114912858300615)) (node (lf 68727329169461) (lf 9224471006431507546150) (lf 68727329169461) (lf 68727329169461)) (lf 8043564128240474112028)) (node (node (lf 3288670225) (lf 1157540562485264398) (lf 3288670225) (lf 3288670225)) (node (lf 103367511432038939215151126) (lf 84664140349452) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 9372081034555501134010) (lf 8855355976573503766558)) (node (node (lf 8254873651) (lf 1044926379994693665) (lf 8254873651) (lf 8254873651)) (node (lf 14832853205) (lf 1107963581577969678) (lf 14832853205) (lf 14832853205)) (lf 3522845) (lf 8855355984270085161004))) (node (node (node (lf 13745439023113) (lf 8855419042361449857082) (lf 13745439023113) (lf 13745439023113)) (node (lf 57729259987013) (lf 1342275592) (lf 57729259987013) (lf 57729259987013)) (node (lf 8389238829) (lf 1098987168514752534) (lf 8389238829) (lf 8389238829)) (lf 9371657637358869921808)) (node (node (lf 30239724216359) (lf 88521021857818) (lf 30239724216359) (lf 30239724216359)) (node (lf 5436448841) (lf 108856349179912) (lf 5436448841) (lf 5436448841)) (node (lf 9298262528114529304756) (lf 945864778902454340) (lf 9298262528114529304756) (lf 9298262528114529304756)) (lf 8043681221830785957916)) (node (node (lf 64325255864371) (lf 130852689133588) (lf 64325255864371) (lf 64325255864371)) (node (lf 8120901705) (lf 945847186716147724) (lf 8120901705) (lf 8120901705)) (lf 1153060609204125884) (lf 7379481348182792060968)) (node (node (lf 4094074909) (lf 127550328553505) (lf 4094074909) (lf 4094074909)) (node (lf 8523604047) (lf 108856348950548) (lf 8523604047) (lf 8523604047)) (lf 3506497) (lf 9297978763947629002798)))) (node (node (node (node (lf 4899151881) (lf 9372062977818008420398) (lf 4899151881) (lf 4899151881)) (node (lf 12819325087) (lf 137447611514948) (lf 12819325087) (lf 12819325087)) (node (lf 2105567) (lf 945864778902454292) (lf 2105567) (lf 2105567)) (lf 3473761)) (node (node (lf 119859250954395) (lf 8855419050058031251528) (lf 119859250954395) (lf 119859250954395)) (node (lf 120410416455883) (lf 1044913185854963720) (lf 120410416455883) (lf 120410416455883)) (node (lf 140203773485231) (lf 1044919782925172762) (lf 140203773485231) (lf 140203773485231)) (lf 6862963498122637312024)) (node (node (lf 376876) (lf 141303216979976) (lf 376876) (lf 376876)) (node (lf 133605361377491) (lf 1126008766681628680) (lf 133605361377491) (lf 133605361377491)) (node (lf 1144050661371822262) (lf 1126035154961088580) (lf 1144050661371822262) (lf 1144050661371822262)) (lf 8043564129339985739806)) (node (node (lf 135252682408119) (lf 88521021210650) (lf 135252682408119) (lf 135252682408119)) (node (lf 67626072629275) (lf 1071984262045827084) (lf 67626072629275) (lf 67626072629275)) (lf 1056893) (lf 9150503887250951602216))) (node (node (node (lf 113260302041231) (lf 8855337975369133785142) (lf 113260302041231) (lf 113260302041231)) (node (lf 1564833) (lf 1157540566511796298) (lf 1564833) (lf 1564833)) (node (lf 1908965) (lf 91264028819478) (lf 1908965) (lf 1908965)) (lf 3391869)) (node (node (lf 52228882915351) (lf 9298276018015710412876) (lf 52228882915351) (lf 52228882915351)) (node (lf 120960239378634) (lf 84664140349448) (lf 120960239378634) (lf 120960239378634)) (node (lf 9445818464106941382832) (lf 7748524314949199642662) (lf 9445818464106941382832) (lf 9445818464106941382832)) (lf 8043492070646436053020)) (node (node (lf 97318524477583) (lf 141303216979980) (lf 97318524477583) (lf 97318524477583)) (node (lf 102762974726248130400632852) (lf 78066667864076) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 9445854497302812229816) (lf 7379535385880762466334)) (node (node (lf 16711622837) (lf 1098966830100152346) (lf 16711622837) (lf 16711622837)) (node (lf 8191345281055680184474) (lf 1044913185855029262) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3490065) (lf 8855220876281263800364))) (node (node (node (lf 46732801155093) (lf 8043699252721969889338) (lf 46732801155093) (lf 46732801155093)) (node (lf 5637734469) (lf 1157559260223012968) (lf 5637734469) (lf 5637734469)) (node (lf 1117024664621449416) (lf 108856349327382) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 5829873768000938803216)) (node (node (lf 1319065) (lf 9372026971011221946454) (lf 1319065) (lf 1319065)) (node (lf 131405532717255) (lf 945840589646282760) (lf 131405532717255) (lf 131405532717255)) (node (lf 139104664576181) (lf 115454224400434) (lf 139104664576181) (lf 139104664576181)) (lf 7527091322972686172188)) (node (node (lf 11879702673) (lf 1157559254183215118) (lf 11879702673) (lf 11879702673)) (node (lf 135804116164807) (lf 111055640641548) (lf 135804116164807) (lf 135804116164807)) (lf 9372076526007534436538) (lf 8043735266125826129950)) (node (node (lf 138001394393243) (lf 1157555957258895398) (lf 138001394393243) (lf 138001394393243)) (node (lf 14832804045) (lf 1044913185855406094) (lf 14832804045) (lf 14832804045)) (lf 3457321) (lf 8855364991469339918380))) (node (node (node (lf 84628054252200188107210760) (lf 9150666026733141884986) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 48933166948361) (lf 4563501064) (lf 48933166948361) (lf 48933166948361)) (node (lf 8322121772) (lf 1098989367538040854) (lf 8322121772) (lf 8322121772)) (lf 7822194185559232315408)) (node (node (lf 11678318759) (lf 141303619682337) (lf 11678318759) (lf 11678318759)) (node (lf 14027448525) (lf 130849266089992) (lf 14027448525) (lf 14027448525)) (node (lf 69827109511223) (lf 1107994367903711300) (lf 69827109511223) (lf 69827109511223)) (lf 8043744272225569259548)) (node (node (lf 16443220149) (lf 17247387670) (lf 16443220149) (lf 16443220149)) (node (lf 14564384969) (lf 137447141163020) (lf 14564384969) (lf 14564384969)) (lf 69827243663423) (lf 8855256902879259574312)) (node (node (lf 8389107741) (lf 141303753916466) (lf 8389107741) (lf 8389107741)) (node (lf 14967070927) (lf 134148203397140) (lf 14967070927) (lf 14967070927)) (lf 3359055) (lf 9297996778346138517550)))) (node (node (node (node (lf 42333143965709) (lf 8043618184630142189620) (lf 42333143965709) (lf 42333143965709)) (node (lf 17114325175) (lf 945864784204152902) (lf 17114325175) (lf 17114325175)) (node (lf 1810593) (lf 1044946171204288532) (lf 1810593) (lf 1810593)) (lf 3457393)) (node (node (lf 33537051025429) (lf 9298239987019668127816) (lf 33537051025429) (lf 33537051025429)) (node (lf 128657491853515) (lf 1476558856) (lf 128657491853515) (lf 128657491853515)) (node (lf 1144046262788374702) (lf 9076870025646728658970) (lf 1144046262788374702) (lf 1144046262788374702)) (lf 9372026936926361485336)) (node (node (lf 401453) (lf 141304022384648) (lf 401453) (lf 401453)) (node (lf 133055538430163) (lf 1126010965704917000) (lf 133055538430163) (lf 133055538430163)) (node (lf 66528440393833) (lf 9002956972751445442630) (lf 66528440393833) (lf 66528440393833)) (lf 9371729702649489375262)) (node (node (lf 8120639543) (lf 84671052939290) (lf 8120639543) (lf 8120639543)) (node (lf 104576584816600607743361050) (lf 909805195020632078) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 2105597) (lf 9298113868637915480104))) (node (node (node (lf 1187857) (lf 8855355989767643299894) (lf 1187857) (lf 1187857)) (node (lf 1548449) (lf 1157559258209747018) (lf 1548449) (lf 1548449)) (node (lf 66528037642281) (lf 1044926379994693654) (lf 66528037642281) (lf 66528037642281)) (lf 3506557)) (node (node (lf 86441664369572614550798350) (lf 9372026966613175435342) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 14765654221) (lf 108856348950536) (lf 14765654221) (lf 14765654221)) (node (lf 16443662547) (lf 9224281855247157641254) (lf 16443662547) (lf 16443662547)) (lf 9371657643955939688476)) (node (node (lf 855780697969049742) (lf 141296773808142) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 120960776315090) (lf 945833992576417804) (lf 120960776315090) (lf 120960776315090)) (lf 69827377979483) (lf 7896044219945569435678)) (node (node (lf 4094124083) (lf 1125988427864424474) (lf 4094124083) (lf 4094124083)) (node (lf 6241869901) (lf 693632411296284686) (lf 6241869901) (lf 6241869901)) (lf 3473689) (lf 7527109346167288709164))) (node (node (node (lf 2080579607) (lf 8043708259921224646714) (lf 2080579607) (lf 2080579607)) (node (lf 5839069255) (lf 1157559260625666158) (lf 5839069255) (lf 5839069255)) (node (lf 1117024664621220008) (lf 130849266237462) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 6346391609265000529936)) (node (node (lf 15369347241) (lf 9372026973210245202010) (lf 15369347241) (lf 15369347241)) (node (lf 131405532684431) (lf 91264028819464) (lf 131405532684431) (lf 131405532684431)) (node (lf 136905641074869) (lf 137447141310514) (lf 136905641074869) (lf 136905641074869)) (lf 7600896313666168111132)) (node (node (lf 16174686377) (lf 1157562552718147598) (lf 16174686377) (lf 16174686377)) (node (lf 1108007568621101266) (lf 135247849242636) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 8389615709) (lf 9298140884738121613342)) (node (node (lf 1126004373065261210) (lf 1157562554328760358) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 14832738461) (lf 8560235084195285319694) (lf 14832738461) (lf 14832738461)) (lf 3424565) (lf 8855419034664868462636))) (node (node (node (lf 118759605141657) (lf 9372062984415078187066) (lf 118759605141657) (lf 118759605141657)) (node (lf 128107132035271) (lf 127550328242184) (lf 128107132035271) (lf 128107132035271)) (node (lf 62129856700463) (lf 1108016358136594454) (lf 62129856700463) (lf 62129856700463)) (lf 9298239956233342550032)) (node (node (lf 57727112241161) (lf 17247076360) (lf 57727112241161) (lf 57727112241161)) (node (lf 14027432137) (lf 108856349327368) (lf 14027432137) (lf 14027432137)) (node (lf 69277286588470) (lf 1071967769371164740) (lf 69277286588470) (lf 69277286588470)) (lf 9298140883638609985564)) (node (node (lf 65424767508503) (lf 111061479538710) (lf 65424767508503) (lf 65424767508503)) (node (lf 16711885001) (lf 130849266237452) (lf 16711885001) (lf 16711885001)) (lf 115457138711704186634616894) (lf 8855274917277769089064)) (node (node (lf 16980091037) (lf 141300532297796) (lf 16980091037) (lf 16980091037)) (node (lf 14967038111) (lf 891803990382395412) (lf 14967038111) (lf 14967038111)) (lf 3424597) (lf 9150485876150976970798))))))
set_option maxRecDepth 524288 in
private def p21476 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2ac2d78607073e14f41c0809b012e09040ee40ab9b62167c2ce85a311d207dc1e680cd0496091c12082390b62171402480a700de35cc34f407f8b3e16742d188e900fe21ec2a180aa80ff01fc0efc24104720772055c06301020a2c2cf859d0b4623a40fb83cd0b42239c2c9824704820e7430385af0c6a159c26384cb02f220ba03fc3811b62167c2ce85a30846105c1268247047211942a684c1098a065c1af884311ae019403f40639b62168c2cf859d082e09341238239018a1d9c03188df010a214434f8061108602ac4e084651b0a1532055c59f0b3a168c4748241047214f42a181de80c716742d18423049a091c03f8db10b3a168c11c8417049a03143b380630b42239c1b980ab0702167c47481f7079a033415888c90992015405385c90b4e0c442ff8336815716742d18239082e36c412680c50ece090405b808310f60ce446488510d3e0154055853d03c10ce62ce85a3049a108c123807f056316742d18239082e36c412680c50ece167c47485a111ce164c211841d06e606a403188d706260d7c1dc84f30a7a0ac4263833c856307dc1e685671b2e14aa055c59f0b3a168c47481f7079a03342d088e70b26109c126824b09920dac2b386370c7618fc2d285a70b56184c2ff85cd08220ce405582b10faa0a5c45f82ed1aa118863f287d48b8f16742d184270496093402886810b8e167c47483cd019a10746d98621015536ce2d1859d08460934123805500ff01fc34f4db18b3a168c213824b049a0144340841d1252188600f82bf0fa9175e31085d69b5f109c21182889b5b12fc27345bd8c5a16f22f5c5eb045d077e0ef887a9b57033c03c804b1b5316f431685b29b4f04cc4eb45e18c8a17822e0c61b0b8136961378a11068e281a6d1c9c9025e289a6d0ca0b025e271a48ac5a30b3a04f424f47af944a28ec1628a54815707dc05545f5922a17d44ff827314111e4e2d1859d0f2610f43d747938b4616743c988a0921710fc4854d9f8ba218422dac5bd0c5a18522d4c5a90b69174632285d09b3b05ec282497986860c3248ac5f504f224523f4c00312f11f962d1859f0b3a1f943f488e89b370e441884d5180a21a023d7c4430f5d276650882a714811e4e21f87928fd311b43f447e58b4616743f2491584e22892487c9f71aa2276a3f2c46908de1f92142c5a30b42109c211828508ad16e61238239032d16b62d685b89217006448a44eb8b42167c211841d09d213ac25f833e917310dc2d185a10216116245ac4590216246400289d88fab0904125859d0b4622d42cf88b908d604943ea461f8b52187a2fac90f121609bc48a44f18c4217d2275c4f1085e13aa428c423049a091c03d484d884e107415f48438b3a168c426859f10a2109c20e8469057e210a6ccc0db08b1365e3148d958c7218da6c9c3370bfa18a26c8c4bf0865170e2d685c29b1f27c40e78a5c9b1b29a40e789f49b1728cc1628a649aff168c2d0859d1afe12726c4c2a905251b266c481ed03d21b226c4c6c503ea1baa6c3c4110afe190c30844b98b460c0c25c492f925a24bc1274d858982065a6c1c5a3097117a62f4822e9b0312a42434d7f886214526bbcd77045d35f623384329af7130428a4d798b5a1872315c5a70c5517f631c85fc8c3316ac30c84109aef179c321c6450c8535d622a853a9ae7035c03e8423049d177e31685de9ae313042194d6f86fa0bfc144407d81ae01f26b6c4610865160e2ca85829ad7165c1e6822f015617a46adc6390b8d354e2cd84b1045e187c31085ec9a8b165c2cd84729187104430386450c21200e21c84328c03191430045f78c8a17da3dcc5a30b3e1674461847d11791e062cf87b910051dfe125823908c605023bdc5a30b421e043bd843d0efd206e16082948fe3168c2d08d44876f1fc423085a30b3a127411c87f108c2167c2ce824110361fc41db82db05ae354a69ec4bd09cd0ede11c87f108c2167c2ce841d082e090469e83b69097168c2d084410886212a6a2c4410886234a69ec4c51ac134e623089778b46167424e47f18b3e167412082391a721fc440dc1db0aa5062e0c589768fe3206c6ad83811a7203b4125823913da050469e89f301da16842ce8247047213044fb8195025e1fc46a283109ad30cbc1874d6386860c4240dcd5b1ac612f42608d5d103626e45338d59839a353a40dcd5901da08e412381951035359e197825890370e042d0859f02ca206c18747f18b42167409787f10fda359627a83109ac734e469ec59f0b3a34f26b0c1db0a9d357e533832f1421357600789829ab734e42cf859d098a34f669e854e9ab306146a8484f8026286a40ec1930a2d206e26684cf109d20662d1859f1032206c234881c9aaf108c20e83409aab027402e4d538016004c4a54d518306263a6a7c18502d135260b981669a8b13e46a0c4fb102d34fe27c88c08f73168c2cf8d410f7134e62cf859d0862119469e85511a7e0e0407682390496050421882931a9e04bc6a28d491a71353e6a081169a9b0a9c1494d4b8b4216741ab85149a9327cc6a3c1cd02d135162d0859d02f6145c6a1ca61030a27ca6a0c5a30b3e11b423788129a7f26a451e812f023607344f547b98f7211a43db4d3d848208e40ed4d3b813a009a69cc12f136934de1ae85149a6b003c009897c9a6704bc08d4d31884e108c697c2630505) (ReplayFast.packedGroup 6 0x211c28085710b02155c2a9864d0c9e12f42ac8cc902de0c9c4ab8619023e12bc239484782d60c8c28e84cd19921c0e25e843909d9191615382548c7315c427e462d87260c421bdc0cf06f518760668d6a8c370db43814617908e00c2073c43901cd17ce2d08d748a5f1664297452d8b3214b2054c0cd0151029e06680a68aff16542bf45818b2a16022bec5950af9011606880448a571664295404b81a2012a023c0d1008d01e6067807880eb033c03a4077819e01da2b3c5970acd173e2f985ce8c1b186c30645f98c3617e22e9c61b0ba5180e31686028c1318e430445e38c72178a303c6450c0d104630e84108c2b185c20846138c2a1042308c613082117be3088410845f17bc11745ed8bda08ba1ccc59707ce14fc1e08398817f032c05f404981a20122060c0cb01812116232884487f316741fc407b81ae01ea2e6c0d10b9916d61e185b48f731fec3dc405181b20142026c0d9009902b606a80ac818f034c06340c581a6031225bc5a3096d12d62d184b48967168c259456f8b3e15ba29dc5a10a7516462ce85908a73168429c45378b4214da29ac5a10a69163e2ce858e8b1b16742c6458b8b3a162a2b6c59f0ad915ae2cf856a92fb1184132c4a104ca129c13684448bab18b42ea4975894e0b0425045f1845e10446bc85f08bcf179c1174957845e17cc2f84951894e127a487c44911d3129c25048e785be09aa43fc16910fe0c42471cd4313ad176e32285da91bf0a9c4ff48db923e00044af48d78022003449f48d1801a252244ac5a10b3a145c0bd8894869b256c1a6893e912b05a443a83108c77167c2ce863a908b167c2ce83b309821532421c35d0a351e4e26788d88eeb1dd43c944fb884e108c141424d8b4216741268d3f1085093627a84fb1089013e12684270496013a444c4a9144d221e28f85028f13168c3c48889088610fc44348898b46168445d844111111dd63ba878c8fff167c2ce83ad0a991dd627d8774876f0ecc1db47a789f605a23d2c7a314c11dbe2d0876e8f13168c2d087888f430ecc2a6478f8f42276a3b9ca2514b20d1c52347718b421e3a3b7c7710ffe1dcc21e876e8f1f1e943d3843d0f1d20162d1859f100a11ac40447f1825a369a3d0c9c9068e27323c6c5a10f421e323d1ca27068e29323d0c5a10f421fc43d1478d8f42225421f878c8f5716842ce803111c610fc3d548cf93be003c4c948c98b46167c01888dd0a8221ba45fc38106210e661cc857f0c1a186c326488b8ab6151a3b3c5a30b3a1d9a436c59f0b3a222c43a886d0a7e21aa2a4c5730a91222e2cf859d1116219a44bc39506211e962d185a1112e236c22187a48ee3168c2d087709097212c4648a2a909722fc42548c18ef2146a403c8c1100e11f445d48478b46168446984f7108d2326511834b12f922fe1a3834d13051e862d187a0914b049c08d48558582049c251418b831625d4487818713851dee3c985a30b421eb42a0877b10ee110c42a47ad8b4616842cf87ac909729441a4898e8f63289400889868f431e843f888928f2716842ce80310f261ec422088a4906f20dc51947ff887e11043ff477190221dc422187fc907300444ba48378022264a406c47d02351de60bd81688eeb168c2d08775109620dc21f88388317243c0c2818a8eeb168c2d087770ef210f43ba479d8fea1504409479b8a7e0a523c4c79b0f3a10f43c447b18b4216743c987b08fd7060c0b444898ae61222380c5a10b3a1c0440684f709ea1faa406c59d0b421c0442184f910192286530812f13b51e8e21e87a29117233c2a088d090ff13ec2a447ad91ca1eb4221889e90eb1514031485183a6046a405c55b0a3e21f23dbc2a713411ed63db847b0f691b163df86c5003e19ca3e6c59d0fb2109c145841d0576168c3e687d70f6a11f4405484f909e272a417c26f04a92056091893690170ab449b47e18f8615043f047fb890211fc01847e5936a074c5324785805a00bc38b47678ff6222c23e88868e07033402a81a500f1135626a84e108650fe61fc85908e031fb46a0880a8ddb0bfc1e8842a8963166c258469f8b3e06dc26e8536815f035405746818822367c06045b5819a07ac04380a686f706a41b984110b6a01d203dc37b00f518ee260854e8c6f295409789d280c7092c120884d00c518a64ab89510a3e256a310c1a7020917fe2618d4a8b6f186c2db45cd82a20bd402345c9944a261c1a48a468b8f12ec2e2c435086516ee31f85b18c3617322d7c4bb0865039e07384ea86730ce438086ed01121afa19cc3390e92021443a45ab936a12a44d845a58b4a074c0e689f88b4f02244e045a59382073c4cc439f806216842ce887f087e1e1219cc08701061d82158c1d3023101fe4e98a59030a27c2018c241083a09342ce85a3006202bc38140318b3a168c213824d0496091c12082391b6201446b986810d3e00c43ea801f11fe01bc4924031883a00c421382ba80c7049431040318b461674031807f119200c446f83af0157108c20e833e80ff16742d085a311ce092c11c8241048e35cc34f81a906e6109c12680510d02167c47480cd0b26108c26480550b8e16942dd862900f214bc00d843b05122282018c5a30b3a01fc1f188d70846105c1f288bf047209341f48767018e0b641ae83070b3e23a41e6806301020a2c204802900621a040198815028e)) (q (ReplayFast.packedGroup 6 0x2dac65482c10b110ffe08580f683370ffc0cd863919860014591463987fe066c5258d2b149218e41538d068c73049c07d817b01ee03f429e829305221c0c1f282c104ce09ac13683430896367428285270242084c132cd770b01066e09384f308c213e40cd80ed025a386c6a88bdf17c232a428f82c104ca12941a18638833713e4230819b054e32a4160826704d61284252826d0686129c2b8825309fa369c23884c91989066e6588d05033634221ffc3ff1419388613c864487ff04e41ff81809aeb0e4c6ba43ff825a36dc1ff4e1f89f2386c5d343ff824e13cc70e8bd906120a44160826704d600f41bb83fe9c3b13cc70d8df91675386e23082df0b13099c2c4826a9c3300f41ffc3ff06bd385e57080031871385619a898e804b048c0124e13861a3846136834304d1383e148846d090d3836153825b095237a4223826d06de099c6ec82c10af2120a705c2c1090209ac1a185049c1314944ef84449c0f09b46f44e0595be30da701c2a71bed0fe62aa854f043e0fe20fdc5570a9a07ec2b74e01836614da6ffc27f04cd37f613886449bf709bc32249518022316a0cdc51f01ee03ec07e817b12a106660cd8233033135260e68d489bf3118409182ad12e937de1498381063e0c8c12c4df5830e351a1d4c4c504fe0a041d48329063e0d5419d842a9363147c4d84df3800e2b921d4c3a3075210aa56fc00315bd375e2aa856f046216426a8ccb1025a2f52194c4c5064105fe0c38168817f0b046a8407188c23792036c2a5055637ac08f812108da376c6eb830d06220ca414685ef0be2121c2e8817f00e204cc05f806c9b67096c1538deb1bb636cc2928dd89be305ac0b24def858a0a426f6c2fb096937ae08b8119024e06f407d817b0a0a15c4240847d1bd60a526cec293022e046423b8381024e06f42ac80fb1b3a15426f5c3810aa215642394de9895211226f3c001175d379625e85c49bc7147422c4de189521214149811b08e215c41c081bd0ab215426efc471090a15642a9c5710aa3154c21885509bbb04cc08b4ddb87120b2414a4dd9895213c46eb811f024209f6155827c9baf04c42bd848489e312a408c811708e611d4102812b079607b413ec2a50be2185429384f1088a111c080827c9bab0b141304dd3852211fc23a45d38ba608ba2c4c4a506ee16241af4dd1851a0c422f1c5e30bd1372e28184fd0b2a083c4e785809b870a9c6798311051a09841398b069af30d1c6bc8cf29b6f0a9c6a0c29119eb0b045edc26704da1912506c30905220b04133826b060e13cc1bb88e9851210541af4309855a0a9c5bf4139858e11841848da7024e045c09c8461141a147c6d3813d09f223a46558c1b001a2e9a506c5031b6e05ec07e80f891d333d40068bda827311846d381270236045c2798db30b32147c29285270242047c09c830711d20a9c6e448e989f204e41838a0d19ba36fc0e282c11b85211e13c8ad28613211c1a5834708c231f4149829106120b04474812304b22de263ec2a718ad2ca628f817309a5211e1a5834309f209a4135826d05820a541488309054e211c63042c7858e31f40018b2897cb0a9c6b342c79a82361427c8d4108c2369c186813d058e0a441538cf1001a2f5a163c2c7065e372c67842c79a420b1c5f24dcf99e2326c6e6c2a707260a4a6e5c2c717ad37160eb8dc49b930a441608dbe9b8f05cc0b24dc583b2093a6a0c139060e13cc6a08dbe9b870a4414a82ab054a0e242f84d41858235041484dc187c207fc0574dbf88c209ac133837709720d7c2c4849c827304e46dec10701ed36ee10e80c69b7305ac0b34db789fa111c2b884a708da36d6257849c9b4f03ec07b817b0a0a15c4252849f05f6369a6d9c50302f603e407e844b088e09b42368db1895e099a6d3c15f1b05367e153833104b136762b88d9c92a313fc223857112a1365e0bd80fa9b0b0d1c1a58c6a9af30a9c4be82589aeb18b46b9c29513330d0c4cc481b9036099a6b5c13d01ed35461338d4b84da09526a1c2df04cd25d608b829108ea049c4ba4d41855a0a9c5be4d3f86660c32666c127022d33260bd811b024e03ea663c26d195b0b0413348e9822e11d409388e899570cc41864ca9854e0a424fcc12701ed13e62308802830313e40c049b5865e0c32381c4ad023e11d227cc9b5195626d427c830d064631040c381650a0605ac28e851f0e0633324e7c6190c9926d627c89cf136a329c0088c34936b13e44e78461100626d414882c1195a147c4d889df84da099a4e7c311061a0e044e749d1802230da4e7c4611006268414882c1139e061c621832f186d273e23081690a0a06f42b88553093a15642538470936b0ab45b449b189fa11142b884a70939268615682a716d513e61a584f918812666160826a89f30d2c27c8c3492fb0c2414944f986960d1c1a1899902d2046c27c8127187225f416089a105212666230834b037a200c621851f133226861568b5093330a4c1c0830909a2134c2ac81630aa615c427f498f854e09624c1c123055a11da423c51f09a211a422244af85820a420c0cca9095e260c1868311071227444e7853d02d206040be811902ce047c090884712ae13f43278580895f260c188838307120e0418684af030e30fa4c1c34b187d200e25e88028a030ab414844af837e07140de8cc708c227444e7853d02ca) (ReplayFast.packedGroup 6 0x45c08c8deb024e374c0e6834301ee0a9c13480fd1c0e325a036c5f904fa01040368a730262383c16289a1054e334a098c06d14e6048408f8041024e04c40ea8291058a12046698d970a0a0d2c1848d8483ab0a9c0ea82c519a507562368ddb0906165415282a7055603dc07d80fd02f609ec1a38dd50022140c1b78c5d000e149c48485f080db0204020853d13a2047c090806d0236383c0de82c104d60d0c6e882931bc20e046ef859b08f6141427e8203033e07544f785e280db2744040804108f213cc093811301ee03ec08481070966065c0ec821f00da0a44240847f10f501b602082a7189227844f18c03069601b213ec5f9008209f457b8291058a18e40918dd3022d2bde15682a70c72001c53b427d8082274409189d51c1e0b041358267068609b4188828d1bc209545be427b854e11b44fe8cf113f62bfc6f4827b04f929ce02081171bd6374c1a3834b18f9275609381130bc9274602081171bd6374c1a1834b054e09ac13482c104da13c462e49a19bc2338a2fcc04113a226846f785f893a304bc0028117024629bc6cf8a768bf3268414889d1024617e45b849d19bb6045c6a28dd3054e0a344e28cb3068b0c441a28dd8930b086c0cb493588020b823bcc26d04d11c0e4c38985049d183661e800315c9182e2b38d950bd113c6254844509ea120a18cc34509e105261658133025b383c08b4041863210ec0968041098a0c1c29e8e0316fe303c09182ad1a760522303c10b01f1052609182ad05220524149439b82161de407c42eb824604620a4c3e5022e11dc23a83c102920bac1cd84b10c3e182a18cc041098a380c18c45e58ef203ea18cc319025a0104183853d181e2dfc09182ad1306009c08b81190c1a1c0c148829303da0f3404e8205037a0f9430385e48c6b2bdc0018c508c1b18d408b45e583aa0e6c30685e48c6b0a4c1c081bd09e6049c08980f701f611dc08485590aa2087c0cb4607870214f46a284770ab20f042a8839b0ae2181c30686350ace147c27f818502fa27541174319825a2e5c6868123055a32a41608025022e00fc017812700722f8a096c041098a11840968437086504b62308041025a274408d8df9100624d40de8b8116e60c640e683b116c92746230880313a237e44c78b49066a2e624e8c97516f90c6628f84c50aae15542b8855909fa13441a18323063104e61d88328825b010409c8df9025a118440189d1126b38844c78a81066a29ba096cdf9024e1184262812d0bf32dac7108a72827311844018df917322df470a8b48825b03dc0728432808304b409c8041022e048c5c9404182720104002800f1585010623081390bf224d41ff813d1bca01046fc898f141b2d1c19a8b94926b32c465482c115ca1914136827104ce32da020cb7b16062f541568041004924ce6db8d048bf304e46fc8b9114fa38845bd4181926a24cc1274139825a04e408b81231a1104e60c080130271062625e84e50aa904e60c0812d0272045c6fc800d023a06240858b6b1b3e2d020c4c43701d605ac2fc8b6903122ce22fcc16502f6001c07c8a72831304f41ff4181825a06040c485f908c237940028aff17ca2c4a2fcc43709f2045c6fc811d0bf203f40798005030a2be45f28aec8bf303ac0b58a0d05220b041338d4b0bf1283615385f8831306246fc863996f2367c5a14189825a06042798117023637e40058639031205546e484f3054e28346df4189824204746fc846118da0a4414982c107020e241c9826b04ce0d0c1368189085e03ac0b582550bf3243c5b94189837a14f42ab85550ae2156428284710312061417581d5059a17e42f24c6d9bf20a9c4e8c00514ed243e0c281648c7313cc70e8ca91b3e0b0470f826b094b0cbc4bc42c7830a03ca0c0c12d027218e4487813d030237e42524181858e35040c089758246045a487ce171b6e37e45b5463987fe18e448744a5967a000453c42c7855a0a9c0c0cb3b000229da09cc139030104b6252812d12ea0b1a0adc15b096925d6093897500260ffc6f94975824e0ffc5ec8cb6894b049c16383ff025a12944ba801307fe0044620497598da32e2252c127058e0ffc6618013094917765e68271151912961a3800d08c210ec09389d1058212942b8850509fa082c0cf8ca5054e25d408f830d026a0c9419785dd0c5614ba652cca5030e30da4e8cca913a1330e09682c7024e330c4874cc599520a541c98c94998737e40078b54921f0ffc70b42c7825a049c1638d0708c2330c0098d51198a369c07b80fd121e254665489509987346c6618cee9a0f34ac68e8dfb1a0d230e461839a921f0b0412e890e9aa334146fe8b20998b32c46fd8cc0998738845884cb5802637ca60cc565078217c25ecc00516210b1e65a8127198a330c1638dc305220b0460c800d17b200e401f80251a132dfc6cf8b4a97b32f646cf8ba4983333cc6cf8c18998b32d46bc4cc38302004c636c00f18d932d609c8cb503012b661388ad895a7373c64a8e2115a532d60098df9171625f432282791493003c55f497d801e315a184c3090b1309e455f4309854e25f4129419b800a2afa096c12703360ffc2c48a49025a0c22525c2fb04cd0c26279830905220b04133826b04da0a043228e1917b129266db8cb48b13049c1ff8639025a37e46db846109e61624506c2df167518e623084f31bf2))) (q (q (ReplayFast.packedGroup 6 0x78446443178ae6297a047c85b009e00c404783ef062e00c43cd8a00862f0a9c1598930811f013c33f86f906de0bbc2af85930c22023c6ad83168df323c415388f28cff1edc4d44317883a14f420b826d10b600c4027853f0abe158418b83b50ab610ec2d0859f0cfe0a9c23f8a3f097e139c3d482688cff107420b83b50062168c2d0859f0b3a280450782ad097e139c05487a90a2a1be427a89d8862f168c37d80a905660ab4500408f809e157c1b7859305de1864221846f0ab6216c018853f0a7a09b42d18423083a105c33f808f076a276427a835f1199023e027885b006214fc2d18317011e276427b85b910910c5e027855b10b600c429f85410a7a168c2d0859f1192276427a8869062e1ea4273886504a2283a33fc6310c9a00c429e841d082e13cc29582270346160c23c867f076a130c6be467f8b461dc43ef80db1059013e42d853d0b46167c20e8417048208e402783b511ba21d424c46298b46167c20b80310b42239421189d909ea0d7c46a404f8b3e16842d1885b11ca10ec4b2804f086612fc23889d90a3e28fc1538a0e809f10c42cf85a310b614f41208239009e12660ee8878809f167c2d1885b086614f4233843b04da16844728965082e08e443a88dd08e211cc151811d133e09a413387a905be126427380c7009e1e043148765005619fa4cfc43b0be925962ff85f490b7259421e8469133e150429e8241047207742d08427083a0ad442d499f884e107415a87d489fb15cc27e4965922610f42d0859f084e10744b2846d056a22da4b5c5a30b3a0a4414982c110ea22942514965895211dc1538a0b0ecf1d9c42ac5a30b3a045c42a82949227280413c8912911f073c08d47e984f21fa22fcc5f9140e0ccc4b2478b8b461684447878b087e2232470ca3f146e34fc4b547d981ea145a3d5c7d913251ea620e841706260ed23c1c51f147d0e7e3c1839f10ea1eaa3c1c5a30b42167c3d488750a7e21e443e843f0f051ea62cf88c911c210fc3d485410ef923862d0859f11c21504438499b849608e407c81409137108c20b835e9133167c2ce88531136150444c497d85b600344a7496d94aa09bc513413f8b4616741258239028204fc16d849c8c77090411c863a908b29743ff8a470c5a0c342d0859d068635ec3b9463b8c7621140ed49518a3e13f23ffc4c50ffd25162d1859d05ae1272499c19701f12426151825490f703dc4ed481788461074189833c90270cbc18548078992095a3cec5a30b3e1e72400cd950c211ff630f85ca8fb3000c48f47d7861227aa240c4810b4616842ce88068f77260400789ca8f6b35744e6476f88f6204a3b3c875023118b6523832f14ad17e6197833512d9178e4fa81cd13711496528857314a513c652e857314b112ce099812f12890d162d1859d0689121e097811689070e040de855089031fec2d185a10b3a204423d881688ff28ec23aca1b04de28021c1ca33143209bc52e4345868a1ed43dd43458ff6168c2ce87d708fa1f6218cc5a30b3a1d9c3fd87fd08f62002184c1cf02d10b26097876e845b126c2c840d181a2185430985a90b7a012411680788557043c07c42a582b212d213ec0411c0a04bc08b812314ee000c5a9427b895211d20cfc00f1579052626283b1063d04c62b88482817f147c223406d808201b421b813102160ffc09380bf054e046c14981bd0702377c253825504da116a05fc3ff024e04b416280bf029233ba05fc3ff024e09ec1538ca9017e067a13dc3ff024e05240cfc1170246383c16286388293042c07c817b07fe049c21b84790292045c0918e0f0582099c1358b3b04fe0d0c09b8503096a378a098c0410262067c65482c1058a09ec5ed8bd884f72f6c65b419f826232c40028b02826301040988ca9058a067c08b81231b6e18e20eac0051491067e09882a7008232a4162812f1ba6048c67a8b6c8263010409881171c1e0b140cf897d195d067e0208131022e383c160826b0686010408b8e0f0586046c0de8121023e376c6e8829307020e0c6ef859b08f6141427e8203033e0c341b585f1138a06144f04131808204bc702406d808201b40ea827b054e32a416281311bc209f2098cca9058a09f47108131162109f64998d1a84f70754020806d1a0a281450184a904f6121c6f082c1058a0b246ec8e0919dd09ee5018a0503b233bc162895083b3049c07d80f702f603f47058e0d05210756020806d03b234145028a03196212a40978485090e37842bc82c51bb214940ea41d9854e07646f08cc1001e31ea0ecc12f1982388457241d5888e03fc58141319c16049c6cb406d8bf201b4020813103aa0a4414982c507262b4a0eac2a703b20a9c6ed82c5051a373c4fd89fd068904c609881d5008209ec70782c104d60d0c316827d1bc2323a13ec2a7192e266c4cf8db284f7049c07b80fb01fa05ec705829108da0a9c14a84830726165464b899b1c1907560208ddb022e35146e982a703aa0764162828d1b9e27ec18c831083b3331414a80110726309a0eac041022e374c1538deb068609ac13482c104da0a542788393192d04c6020813103aa275408d8e0f039a0b146e78c95054e37820eaca73026301046ed8131023e04844ea811b1c1e06f40e281cd05820b0c1358343061a0c441de8381051a377c6f0859b08f6325c4d68505064a05f42f841318082) (ReplayFast.packedGroup 6 0x16ae05887b7085a1ffc41b82c5885a1ffc11c824103c200c402684790f36092c2ff82d902860b14099879d11b5169e01885a30b42167c213842310f221dc42c846f0f8a037c21c843701d220842658a6914ae15cc3bd8a670bfe0a0a1ccc0b10f6e00c410a8399085a1ffc11c824101621edc0f08031009a11e43cd85a3049617fc16c8143058a04cc3ce87f50b4e203a1ccc42f064210b43ff823904820784183828b0846105c1b084f30b4a00c42d1859f10f20e644374319885a105c11c86c500c616ac18c842d0ffe0d342d1859f0eca090411c81e1138215043a145ab8d8a013423c834d086e16aa3dbc42d0ffe090411c83af03ba026218cc31901891c4609287108d8b10b43ff859d082e090411c8081018a078436285a50e911b1621687ff0472090404081e1082e031402685a30b3e1b143db87650e86150441b47b788fa214441b46c5885a1ffc11c82410102078420b80c5009a11e43cd824b0bfe0b640a182c502661c540e988da869b10b418cc84d0f990b164af895b015b15cc031404d885a21343e687ff048208e416281e10b4a092c12084270052013420e80ad0012092c12081251252048c36242c5885a21343e6879b0ffe108c20b824b048208e40f08125058a0c6416d82d71286252c4af892306c2074c1a681230f810c66120823903c2299453087e506310b162d0859d085e145c0bd842d0ffe21343e685a50bfe1e6c3db87c905891f361d7829e8f930b6c0b489488f6f262c16d893e80cb1cfc39780650d191ece29f87488f531ffc2d2479b885a109c20e82bf05391e2621b8288863316842cf8439086e297c4058a54858b004451340e388f2109c20e841705160b8407182c5056a0c62071c479051603bc213841705c212a421d85a30b42167c45e88bb099620ac27d80e30f111e1e1258241024a1f344028123026624da165c24b0482049416588150cea00bc3d9447f8aca17c218cc8df0b46167c4448a271166229c2ad87fb1bc2362a077c0ef0632013c21d85a30b42109c211841d056a0a0c3cd834308fe283c15388810faa220c25484f514be299c2578d7e88ff109c20e82b5084610ec141847f0f0e167c2ce836f070204640de88750aa20c523cdc04f084e107415a842308760a0c18c80ef0f3611fc15389ff0f521e1e2d1859f0f0d1ea61b7828d04c111fe2d185a10b3e220444288830f06132c21f87c908fe20923cdc423084e10ec141824b0482283c1538783024a1f2218cc04f0876168c2cf84270846107418c82b505061e0c3c3c46d08de227a3c1c5a30b3e22042358884815716842cf80ab09cd1d9e1a3830c8df329343d2830c8633013c2d1859d084e108c20e8417048208e437c8431097612f425f835b076a077408b8127093e0b8418c87a510da299237cc59f01de168c2ce86f90ece045c08c8855024e06f41c084a30aa20b0418a82908df316842cf84e7064603bc0278427082e0b8418c8a0b054e094a18cc43b084e108c08b8127050e0c6223fc0db0f0d11d6093812f0f050b8e27a826084fb28f452284670ae6156c2198a41097628fa077ca1b00222602027c5a30b3a109c20b804f01de09f4230849f093a049c16082e3122a0a54427427d809e023c213841705c209f407784750902049c2d185a10b3e12a44728de108de045a13ec04f144e09cc48b40ef88fe013e136804f01de0c546d88a4481df09b407785a30b3a118424f8269068625dc160812704fa0b2614a8771146d03be077879b04da099c1608ca9141503be047826d095232b40778d81088e049c07e80f70df203f409382c88df316842ce824704721be44ed479b84da023c51e8cad095236042238127025e03f43c1c0f7139509f62628d6d011e09b43c180ef008228f2077c4a9195a09a46c084470686049c07e850301ee03bc4e58ca904f91e0e2628d6d0bfe1e0c2548a608f0713142ff808f04da111c21980fd08c229846568d81024e04bc43d44838fe2254a14ac59f0b3a046c24182948eef061c28147718b3e167408d81d989060c42047c08f087a110c02788cf0b421674123823903b21be6260881c83b310ec2d1824b048e08e40ca818b02221dda047c08f0702013c0ec81270b3e167437c8551037a046a0ecc99f04da099c16082690686013c2138417049608e407b80fb0ee20b940ec80e100a213ac01a8d57018a052447087e905220ab447f4771809e168c2ce849f08c21be648f8279143107662c98a4511f2119c5328433025a14440ec8a6c8cff109c20e82ba88ff013c5198273123d0c2e0b489f4811f10f4027826d08760c2c2388315011e0a5416082670be9023e21d826d0b46167c46e847f14020944463826906860c4c0478a3686170c2c237891306df0a9c08b829510aa1fec5054315948a0a9c50c430b8526109c20e82b5009e291421e826d0876168c2d0859f115e11fc50082690686023c51b84c50bfe0c4c27387831481023e2d0859f0616204c1918d3d147d013e2d185a10b3e109c20e84170a7a216c018804f0a7e156c047836f056a22bc1da8315052636b451f43158b46109c20e82b5082e22bc1da80310b42167419183150f52145445684f504b228421b7c5a30b42109c20e82bb1161023e027885b0062150429e85a30b42023c0ef8876811f013c42d80310a7e14f420e8417048208e404780810776)) (q (ReplayFast.packedGroup 6 0xb0c6b682ae8587049c2d1859d0862127416082c314820abc2628a3705920d2c4c042c3824e0944157c9eb111e2912128c04d098235b2058c87301061bfa026c04d04a202c42ce842d0b46167c21782af0a9e291424f8127111e27aa157c59d085a06f42d180b1052f229424f428f823e22c2129c8ab08d622a2128c1f50b3a10b42d18db5016107d61258247048208e415682a7125d069e2138417049608e417281430689052e3e7812188f60a4208fc5a10b3e22dc23587d08163039405840e98c56184a071c32f04ad02c60268437087202c40718a3b095203a451d8a3f1402168c2d0859f084e108c20e88e50f5a147c1418a410bfe28dc19e832f118d03a60268a01084e107415a8439147e10dc51d84a901d210bc216859f0b3a11bc2ad8a450a9e06f423a811481d3168c2d0811f11621e54264844304a5038e213804d083a0ad421b8439016210bc21685a30b42167c2ce80e314ae282415387d5029603a452c857314ba15340d388b31162048427a88171159069e2ce859f085e10b42a6838108f60a3a0a5c04d086e1ebc14840e9885e16742d08515068610dc50484390bfe291c316830c81c710e402685a30b42167c20e8417095203a41538a0f01c6069c472851f13b217fc0a58a0714320ed41c888dc834f0a9c21c8a0f009a10bc216859f0b3a11bc2ad83150a9a0e041b7414b8b3a167c216842f0a9a0e042d085150bfe0d0c1888a0681d312a40188427009a107415a8437087210bc2d185a10b3a164c211811f11621e540d3844311020a0c07488f704a222a41b583c70296299c29585150c6234c445383ef058618620a5c1a70ae615ec13d81f50296182a128ca0f0646094a074c5a30b4222c4211841d0a3e0484264833d0bfe094c50840b1809a10bc21685a10b3e1674213841d147a02c452a80e914c2145421c82b51416297c153811f0ab629942a6854f102e06f4090846b023104862d185a111621324454411f8b4616842cf88b30f3210fc45b40e9816229540268a3d0b4616842cf8427083a282c15a82a70872297c28f88b70f2e22c423584410fa2094c07484cf105102c650585a30b42117c136804d0c8a28f2026c121023e02c4026842f085a167c2ce8423083a10e421b80df067a0944157854d058a0e0414b8a0b1ad2297a14bc4270846105c4a2828306b60a5c425878c852f21145044251885a02c408f8121087210dc06f841d0846013419e842f0b4616742138417052e251424e82db050609441ad884b0f1a235c51242af884e108c5328a1914d229744a2832f05060e0c3c542978b4616842cf8a0b14be2954197855b118e232c21f879e824310b409089450162047c14b8439141626d452f42978242109c21183430f1209a2090c04d085e0944425811f024210bc21685a30b3a02c4513849f024e167c08d81bd0a9e10e451989ff145221d44094121823e02c4217842d0b4616842ce8297093e048428a863b068627cc44a8a64824302c421685a30b3a0a5c24f804d0242047c211841706b61e9415787db08d20b8c21a8a0b1ace297a171c5a10fba168c3ed8a5509f610f43e542af8b46109c211846b086e0a0c505896d11250a5e090811f009a10bc2d18427084610741288ccd052e0d1c2358439086e0a0c19e8d5f0ee6369444642978242333423585a3082e108c026842f085a09441ad846f115a00c42cf859d055e127416d82970a9a2334006853f12bd0abe0588814824301342cf8427084610740908439086e2824141833d0c5a17d444842518b42167421184171a6d048621685a30b3a10ec0908251093a127c160842d027e10ec08f804d084e108c20e8439067a0a0c4cf8063085e16842cf859d11462244171843f1abe1f643c84251823e02c4026859f084e108c20e843914160cf41418a5f12da0cbc44841218876168c2cf842708460a0c2fa889e823f013421680b1149a2514511859d0b4625f424e40b1816201341a6824b048e090411c8123030102c621c80b1069a169c1cc84a908e210bc362859d0b4214541a18895006215dc2ba804d0b3e16842d188e50846107419e88c7023e04844f283c506d6164c19782af04a223dc2f881a708911b162d380b1073212a40188573009a168c2cf8423083a10e419e8d5f118d169e0588399095200c42b9855b0b4e10e453345a7895200c429f85a6873310dc1cc45ab80c6168c2cf876f10110e66058842f0b421674031857314b214541a1889513e10d36031804d01620d3421b8a47095211cc2ad8439149d0d361a683990162169c29f84768b4f10bc2ce85a11ac614521ccc42f0b3a16841a68515068610b415188bf053d0d3605880630ae610e4533855b086e2964254847281630134217842d0b3e1674058854d07320d345364399885e16742d08515068602c4026859d0b3e10bc216854d14a610e450c89b514d10d3652985a30b42108c20e8439086e286419e8a6914ba0cbc254851f118902c6026842f085a167c2ce841d082e090411c80b11ac20ee2058c34d070201340588a5314da0c441a58992869b0e04026842f0b42167428a8343058a0c4452942c5885a18ea058c42f085a167c2ce87a0809b0d3402680b1058a203403143198266046a162c42d0f5102c618c80b1009a1e6c21687ff048208e43db81e107320a5c2d382c50b56074c4b980111349) (q (ReplayFast.packedGroup 6 0x36020a5c0f30b3a168428d8239048e22e40c94129822a090411c808f01e607740908307009e01342d185a10b3e092c43c847d08f612a43fb88610282050c16c81290a2203d443584590b9104a62d0859d0846105c4214115848208e404780f303ba12ec09087ab0b42167c52f89f30ab6073c43e85a10b3a05a40bd851b02ce0d0c266830c81e7045453080f309ee052c3d58169025103ce0a585a10b3e090411c81dd01e621f20a5c7ab022a298409088750a82359409083070b42167c44d88d9034e262a079c11502421eac29f80f2822b1eac2b98129039e0454093812f0bca276a08ac7ab0ae609f43d58129039e0452090c08f0f56018c09084bf0986052c18b8a668297018c047812109861eac09481cf048208e40ee85a30b42167c2ad887d10f2052c0c08a610a3e29520c0c4a909e104a609489f28297090411c808f0242077426180630b46167c125824710f222e40a081950fee20cc23e88e28243018c3d5808f0b46167c12582410472293409084bb149e07744f6855b039e21e423e83450fee291c45c8140825315cc4fb41218a4a293208fc0b10ebd03ce530887f13e502b604286ea81571fdc3fc853f0fe5023e0268433011e013c23187ab0156156c52f89f30b4201342cf84e902d603bc3d540ab811e013c23187ab13e6073c120823903ba02ac2a3859f0f56073c3e385a110fa168c43c8063009e118c47a804d0b260e041f380ad10ba0efc17880f3073e12b406d84e91046045452f816f02e2084c29485f081e7167c2d1887900c6013c23188f5009a168452a84591172036c3bf89d709d2208c3fb812914be05bc0b882131aa502b615184768157013c0558463102902ae0268432811f013421987ab011e02ac29f806281571eac047887508f2013c1258239015a03cc0a080ab05321e0408e811481e702b43d5808f10ea168c2cf8121023e03ca090c7ab011e21d402685a30b42167c2ce82410472145c0bd81dd0fee21e407a84a908b205a44f8411f80c612a445c84f081e7077c43c40ad8f56018c04788750b46167c120823908fa1262055c7b90b55023e3d5808f00c615cc120823903ba16842ce888b039e16944fb85150a2e0d0c05584a908fa27c402685a30b42116407e87ab039e05ec07988b9138502ae3d5804f11920ebc4f6881313c9023e3d5804d0b42167c2ce808f0a2a02ac274816b015a27dc077c1cf02cd039e14c8432811f01342d0859f011e02ac274816b0f56039c0e780ad13ed039e3d5854902ce27da055c7ab14ce36342a4408f8b42167428b817b011e3634185408f8b4201342cf84e7048208e40ee87ab0846107404785ff067d023e02684270846105c1ae8313050a0a0c2fa889880fb013c231894480b30a8413583811ac5013e1618059132619fc07784c5009e105c11c81f500fa03841628d5702920314055407d8496109c0288423048e01f433f8241024a013c0fa814b00b201342d185a108b20a240738783011e261a077c0ef009a168c2d0842708460dbc08f80dd08b20a2414a8266823f0dbc08f81230241052e2d185a1051d04862d187cf00c60484031804f0b46052c03682cb14c1048602c804f04a204844c5411f86de018c02785a3023e052c036893704a224ea08fc2390496091c12081810b46167c211841d125e249419f833104a501662d185a10b3e092c1208059023e0dac472846d024a1f9a1b5c5a100b2168c08f84690496090423781250fc50c561f982151b0d0b2610a8580852b0b04148804e834f29341a58a60823f109c20e82b500b2168c2d088b1023e092c1208124831711ec65440e78b461a6433a87cf12161db2055c04d1ada013c213824b00a2069c01a8037024e0b0414a405980c60b0c2138423083a105c123823900b2062c15a80ab097612f41af819714da0c5407340ab809a02aa0c5c04f03ea01640c580031231062e20e8423067a109c15a859f048e09040bc85f906d622aa073c4f509ee20f202cc2c301de01342d185a10bfe016426284bf14da29a428f8a5d08ae09b450c831504a9016611c824701de17fc0cb804f0b46167c213841d0882062c02c82b501ce0b2202cc0ef0bfe11040c58239048e065c0278427083a09040bc8d57057602bc0fa883b10321b5c266805912e1110611c824701de17fc0cb80f9088201342d0859f01c213a2220c423083a0d0418f8381117203bc0278daf10350f160018a9885cb1bc43a6808310ad0b2e2578d38834f092c1208125084e105c11c82e502860b2c49189530246069a165c427083a0aec02782cb0f0d0ed6351870d010e1c221ccc70b00be1a621c1c70b0cea00b4148436f83ea013a1b5c4cb104d0d3605485cd0b52172a1a2c4a914990b8e48d800513b50b260fa883f108211ac3de42c5809a13aa161c2c3009e168c2cf8427083a092c12082b503ea04943ea853f0fa622cc148847b12d62052161c04f03ea0a4c02740ef9a6a013407787b1117220e44e442af8966120a13ec1231275013e50082af147a0b0c51d84a9009a013c2d185a10b3e109c211827d147e0a2444e8807113d09f61578a3d058628ec2548031009a013c2d0859f04ae0c8c27382c5097a09f2162c59f0b42168c213841d056a22cc026832309ce12fc25d8628858722e43dd42af8b461674157849f08c229143dd80fb02f61f5a157c04d024e) (ReplayFast.packedGroup 6 0x5440a781470fc221bc3be80ab02b6360c2288453092621c4429885f06e6006c179802d0c2a03442d4809d00890d8e06a86e5083e08fc29e856d10e60f340fb80d30e820fcc10a80d70d36036433e8595019210a4124836312ae193c319858309e611044378d830876110c438844f10a60bcc1b885f08887107c11f853d0ada21cc06b869b06e6156c29744418192255c31280d70d36036433e8425048a0bd419685f108760dcc29c887086c7034c3a083f3042a035c34d80d90cfa16542128245019206940ce81a903421df44188871103e10ac43782f5088214e420284f30a1a218c2c1886706c6273a220c43b08aa12c4429862306e21862215c429049211446c140c1883e08fc29e856d01a6035419c811f08461b9443981f70e820fcc10a80d90cfa1654214824908f212d4437847d02a20bd405580d70d36036433e80d30e82032412482370282050c01480c1106203d43be8019034a109e02485a90bd90306030819d0ba6030208fc0d301aa15142a0811e8847034c06a853f015b02b43a3441d934e0ab4495441786260162157c2f9055d103e2c680710b2110160db84df0a750be613482f904d50bde14f82f705410f56202858c865311940fd423185ee131405f84c5065208c418f43d386620c3a1e8c46305410ede085845a8753036406982d9006d0e7e2de85ea86df07dc2b3436b9202000c49e435d886a14c422e435b858200da0dac1b5035a03e21a2c27904ad02be04883d5015d0cb60a882f509610c9e0d4837300ee36a402441af805608440604111835e055407a8110862f06a4295431386fa0dd4134430b86aa09aa178c2d905390b8e13584a1094611840d3425184a2292c25b42cb8972292c6c142c584ce09ac1bb82888587118c16d829c857b0d2418642b98ad615bc20983d30b22155a157c28904d10a5e1e9856c81c3038407b41b1836203e214ac10b036603e2147c4390b5d0a162a88557097a15ba141c26704d6018e1fa806284fb0aa412a42619002159a12ec3df015d094e13c825484a30c0c25b424f827a03ea126cce304e23362125c2bd08360ae2123c4010b1d08b6200822c848309bc12b4217875a0ca2031c37700c5031e10b80c6807f0b0401f80388473042c22e423186ea07d61fd805883cb0eb414f41e388ca0a7a0efc50d1c01076e1bc853883b3102c206840f0a82082430541bb837617ca0d1c1a3099614aa0d3c3fd043e144c2c64181891a12d20a5cd83096a04fe2b6812988c204866f2856e822b10dc07540f389ae07f421984610ad902fe1e883d7063d023e087807f831e03e2018c031075101f60188dc480c700c43764059806210aa027c031049d01360f1823103c900c6031808f097a016402685a30b4201fc01888b514ad00c6031808f097a045402c8a5f009e119413d82a3053e01f4027806308ca18ec04784bd022a016452f84a9006227d4533838107660c442f187a680ff018c04784bd00b2048c49c405980b2013c03184650c7616e202cc1150b46168403f81210252147c02c84a9017e204407e899a80b30484094851f01e601f4027806308ca1ffc31d81150a7a108c20b88f500b20d6c37c87a3064e0cb430b8951062212ac1f38dca81e70454027806308ca18ec2d185a1027e204407987ec8253013c03184650c7604545308d81058204a44ed83b7054104a6160807d009e018c232863b022a298402c8a2b054203e41c080fd062209746f44121824e04a407d81208253049c07d851f024e0454027806308ca0abc09482d909020a841db89d6825301f4027806308ca1ffc31d81150846105c1ad8da3068e185c44380f38952238a03fc04f00c611943ff863b022a01342d185a101e601fc157863708ae09b409489d70ff6052c4e4878f04c1052e08a807d009e018c23282af024204a44eb87fb05b23684150824d0702204a094c04f022a018c23283b7025e004c15082d9144d048608a804f00c6119431d88a080ff03cc027806308ca18ec03f82e281e701f4027806308ca1ffc31d859f0b3a108c20b88b913e201641ad877303b203ca02cc11500fa013c0318465049608e407d814305b2016203fc04f00c6119431d807d0b3e04fc3808343024227c44e9807f061a243c26787ee824301f402685a30b42116407e89b513ca0b1c4e3411580c634e402782db024204544a44121809e018c2328945022a00344f44115809e018c2cf859d08ca168c24f812700fa18ec08d81bd0aa20ecc4a281cd0ee226f41a389a480fb018c02784650ffe168c2cf859d13da01f424f8127023606f40e68551076626aa03ec04f00c611943ff807d1446105c211863b06b6023c25e8a4f14a20454523851f0b4616841238239149a0d14223844511a603f4136825d0eea36044fc819480fb013c03184650ffe023c25e8a4f0c76294408a8a470a3e01f45268345088a09b41338cad05b23604099894e822b013c03184650ffe22e43da40f38b42167c0b3830d099a1e4a047c04f00c611942cf859d048208e42a6854f0766076a031c0f30f56073c027808f0862018c4bb82db128a23444f440f3811e10c42d1859d052e018e0318121011e03cc25d87ab022a156c4fa853f0a8216842ce83110686230208ac115068604a43d588750622048208ac04f011e04a408a84310296363c254847108e60a8c14e82c10226))))) (q (q (q (ReplayFast.packedGroup 6 0x3240228083029a07ac2f585bd01a2014c08f8078845b015400a8078845701140f580830086034c06a80e90ebe159c265846b0e4e036c1da4207885209242298d8283d3006c179818d80f205d604e804a829b034c2cd85990eb610ac3ae411f808a034c04180d101b20054333404581a2036406980c901aa08fc20f86b70cba081c02286ff0ade131c08f84dd09b61b4c37a81e70342015c1b688ed026a1b0c21586fb02a217ac2ef8174826b00640a7839f00f1047e20f823f01aa011437f856d0ade12f406986b7040e034421482490dfa06a41b9811f1b061bec0a6854b026a079c36984e3086504d606a80d90cba05441b981a90b32131c06489570bce08bc31985d10bb616dc2978317087a1bbc09a80d501a61adc212842907e20fb43798d2f0ded04d620c823709e6164423c80d501b219740a880d30d6e04d43678117045a048c379802d0b9904d60d7802b001e04d20a6c0d501b219741248429008a1bfc06886fd03520dcc08f8d830df605442cc841f047e15bc26380d30d6e081c02180c906720fcc0e089570c9e18cc2c084a90a5d047e06a86fd0b32107c11f856d0ade131c06986b7040e036432e80c90852092421d8071086a14bc25a86330df605444ab81e903ce1b1c6cc86d280d3106411b854b0b8e103a022c0d301aa1adc10380d90cba0344214855903da011437e81a906e601a42a8811f087606340a6814702a21b1c36786fb0922056a0c6c5590aa20dcc0d4859701aa036432e80d30d6e1064064823712ae179c31985fb0c4a176c29684f30b2211e41b18d530df6123c24886f30d9e0fc401682cd002604d208fc0d5049210a46c186fb01a611a417280ab8852107c15f40698b2e035406c865d01a61adc0218419019210a4124823700d2163419c83f3015610ec6c186fb02a212a413240ab81a6035435b83f30b2e036432e80c901561bec0a882f512ae17c431985630a5d02ae06980d50d6e0fcc2cb80d90cba03242148249096a11e42c086490c9a193c31589570a5e051c2b186cf0c32124c17686f280d3165c06a80d90cba010c06980c9085213cc034843b0a5a189c319864312ae05340a381510d8e1b3c37d815b092211e42be833880d313cc021859701aa036432e80c9085209246c18a5b0df6054421f846b12ae1b0c36386330346036c369404583da165c2ac80d301aa1adc10380d90cba03440218425048a03242148249008a154419c80691b0614e429d8a5b0df613cc26384a902a215f4323864f1b2a255c2b381a1078e1b4c26f86f480d3010c06a80d90cba247400d80190dde1154361406580322472022c559084a10641228237008a16442c6853708c212f42aa404583da165c06980d50d6e081c06c865d01a2010c0648429049213cc28586d900c206744c88585096a1bec0a881cd0bce17840c64043883208dc29e80450b1a02ac28585090086074c06980d7083e08fc29e856d01b2032406a842904921d0433e88730dca1a6c43388310b2e0f340fb806906ce0fb40ce820d0ab626342988d8310de054417a85f0808714f420c82370b1a13cc2c7841f047e15b406980c901ae0e1c1ca838f023e070c05685970086021411580650e7e0d9c3098603069d010e2cb80d301b2032406a86ab0cb61b543718061033a08341b3834f0c0a18042b085c30bce17bc0218076823f034c06a84428157011420f823f0a7a15b406980d50156047c221c089010e150c35e411f8a7a106411b858d09e6163c06c80d50882047c221822b010a196c17a82ed0dce123c36f444383860dcc0d4841f047e14f42b680ad0b2e0e3c1c380d90192035421482490182186421d86311b0614ac2ae85f10846021432d81510dcd108e06c80d30cc605443a1411f883e08fc29e856d015a070c20c82370b1e16342798423023d110606980d50e8a021437440ad81a60354056442381b2035411580850422196c36682f509221b9a115c0d901a6198c17a82ed0e86123c39d41c381a6035406b8687010a1a3208fc22704560e3c1c380c906e61864318811e815714f420c8237008a1634279841f047e15b406c80d3019210a412480d70156360c22181c30e8219f4439869b10e221bc2cb81f703520dcc0a884230b5a170c4ab80b9016a072e2e6809d00e9070e06c80d30192070c0e580d101061d743af866708821d6a221c0d90192035406b86e50dfe1bf432e868b0df6070c0e584418b2e06a41b9815112ae108e319811f8ab614aa055c53d083208dc022858d09e6163c20f823f0ada034c06a843b015607440e181cb023e108c37e80830eb9108e06884f301b2032406a859903520dcc29686270c5e18cc2f0861f12ae108c060844101060fc41f680b70cba1bcc37b818d028e126c28986ca888311e406c80d30cce0cb40a3875b09221c5a211c47901b2034c1b180830cce0cb4176875b091e1d421b1c47901b2035432e832d05da1bec24786f2823f107c11f853d0ada034c06a80e90abe1bfa074c083079a1d7a068c0d301aa035c34780830d1503062cc81a906e603a429640ab88f2036406980c901aa035c3a0867d10e61b9434d88710b2e0f340d483730a5a18bc318861f065a21bc247885f07e20bb430c4045883e08fc29e856d01b2034c06480d50852092406b83390b2a047c21187410cfa21cc372869b07e60f340608363029a) (ReplayFast.packedGroup 6 0x196c1f481c3008610a412484b51b0611e421d809f0b0202b42a886490c9a193c1e0862b00e2110421580650d8101c606c80d50cb603240d483730a5e18642b282ed12ae1b7c0a384930d9900b603a80d901aa0114042865b07d2010c212824501a603242148249005a1b9c25a8d830456123c245809f0d9a1b7c01d80a3015a051c01582ed12ba165c2c2807112b214dc4aa84410a42148c23f402d81aa011404281c30086109420c8245046e00b403c80a50882071c36a80611322161408f40a581b20354042865b0d9a0bd42cd83e9038603241b980a50bde174402f81ae814b035411f841f07821bac058856c80f3011404280d500ea106411b8078805b01d402280850832035411b802d00f316442c784f300f2110405283c10dd602c62a580a2814b01140e183730352036406a80850cb60bd40a8859b00ea0fa4064823f083e03042f88619087e18c4360852b098e15bc05686c903e2036c3684079883208dc2c880d901aa021432d82f502a2166c1f481c3048a032411f841f0492071c09a86d50dc601840ce8367131212a438185310ade263460c80ac805b036406a80850cb60bd42cd83e90386032423c849709361b7c01680a300f211040e381350daa1b8c03083670d0101e61b980788147035411f841f07820ef437586e1010713542b7407981b2035432d82f502a2166c21280c9085218642f786230bee12c4166843b087a096c14386da80eb036406a8045010a196c0e180d30452085405c80b50422083419c86cd0daa08ac0e386e708820bd400a8326808b034c06a80450e8201d44378079042a084419c822b0fe501e606a80450dca034c3a08429049201d443784b51b06027c05881f7079a11e406b869b00f221c41b981a90106036433e80430192028c19c83f30b021934327861912ae0bb40a3885f09261fca051c429049212d406c867d01a61d04064822b091e1fcc42f814707e20bb42f840a187e60b2204fc23f083e04fa03ac0d7008a1a6c03c887106e606a404180d50dca036433e80d30e82032411f841f02a20bd405d80b10ada15bc050807503de07cc04f80a3103e1f0c6d5801901b61df2050c0d70d36036433e80d30e82035410a80b9016a08441068339064e1fcc4188069003204443be4075816e0bd40a885f1045e028405285b70b8217340598074816f054405b40bb82a20dcc0d481f701d202de05e80bb016e08bc2db85c1039503a60fb83cd05ea05441b981a90be2104405c80b50b5a173404e837a80f3020c02280d70d36035437280d90cfa034c3a08043084a0914064823f083e053403c81a5033a06843be8831103e10ac0e3886f06720bd41f980e90ade14dc0dd80b109e6214c1e68371062903a606b869b01aa1b9406987410192131c26f84dd10c602c41e4836d04c1020e02280d30e82010c06a823f0852107c124859b0b2a165c47d886f067202c42a581211b0501e60228175029a01e406b869b01aa1b9406c867d01a61d040218425048a032411785e90bd617046ca85d501d21df400c861b10c6020c29d843b020903a60228175029a01e406c867d008610ac07482f510dd05d6069874101aa08541068339038e20c20a6c0d5008a1b940698741047e107c0f781f7103e0d8c05840e981ae1a6c06a86e501b219f40698741084a032411785e90b82365406888530376020c43183c906da01542f880b700e903462e085b706e207a2041c4c709b602c41e6856680f3036433e814f02a21df4215886e808b010c06c80d3019203540688045010607ac3338079080e1034205836d06ce0dc41b987570eb21d2c3ae80e9026a0ce40a6817512ae053c0a88707040e1d6a0bac42501a606940d087070e4e137c0dd414d884a0914069864f0c8215fc2798537098e136c1724135884a106412282370a12047e29c840f0a6d03a606980d50406082439881c7067101e606980450106036433381eb01a2010c06480d501d21c1c00c814f034a047c19c814d0eb6166c17a813504061cc40e3875d087e01e402585b30baa188203cc1a5029e006404e80790b7e175c3104135834a053c00c822f026a16dc0ba414d81b2034c33380c90852092425a848f04561d4401d871705da1e1410288eb084d047e06881a501b2034c0418667029e00640f580c9085209242ca8209026a255c117809d0c9e16dc025840905ea16043ad8479096903a606980450106036433380d10086032406a823f083e053408f8227033a06a40d087310eba1c9c215875b05ea071c19c834f09e614343ac83eb0afe193430c80e906c713742b7434f81a6035404181c70672036433382f503d6109412280c90d3e14e470080e90ebe154421d84c714d6159c31e863f0c3e18642bc832c838f109420c8245046e142c29c840f1c01047e0e3811e832b091411b8194845710a412484910969047e0228083029a036406986670086032406a823f0852107c124811f028e054438b875b030212d41038479092612443a5875106720a1417983ef0ada160407489ce823f0114041814d01b2034c33381eb01a2010c21280c912ae17ac11786410b7a16dc0f4874b023e1c9c115875d0376131c26e80e905cb159c3af422b808a020c069811f0e4e034406c8667019205340f585eb0b7a08bc2db81e90e96081c3ad89570c8208fc20f822b0ade13941168756823f)) (q (ReplayFast.packedGroup 6 0x762025c01b01aa0114016808901b2034c043865700321ae417a81510b36035c34180c9047e107c2b684bd0096137427284e30d761acc21981a906e60ef42a58619067208240e0822e8097107c11f856d00360354022802d0112036406980870cae006435c81510b36035c3418043019210a412482370d4e079c0d0804b06720a141048465045e255c2db864f0b0211f435281430052173415d81250d5e00841da404b81aa034c353841f047e15b425e80d90cae0bd406b86830832032411b85910a9613cc21984d509b21acc35d83bd00ae0304254896e80370114016808901aa034c04380d70d06106411f841f046e0f8c1f3838d07160f9435a83390d62006c2c8858f0a26143c05286a908ca10cc2aa856f09c2138c35986a700ae058c4b1401b81aa011401680870112034c11f841f003607b40f386bd0d4e15bc023c4e301e5006e01680450112021c06980d507ce0ce41f286b109361a94102847901ae1a0c1f186b5026a1aec0d480d90cae006435c82f502a2010c0648d53087a1ab413180b1034e28bc07d801313b90066022802d010e022406980d50852092425a801907ce0f9419c848f0d610066022802d0112021c025804701a603542148249096a360c04f86bd03da0f042cb80d90cae035c3418043084a091406486190c7e17642b384c700321ab400d80650d7614dc48e85850aa1019626380d301aa109420f84c906821aca00cc0d301aa10a41248d830876036432b80d70d0601d410386bb0d4200640a786208097034c06b80d50d060dc41b986ad00ea1aea023c02d01a60114044808701aa10a412484b51b06027c35e81ed0b2e11e406c865701ae1a0c02180c908120bb417986b10d5a0194249807506721a9435d8209028e06a4132402d808a010c06c80d30192035411f8429083e09240e1802d0d56198c051804b088206a4023840905ea0bb43a1873b096a0194249814b08f20ce438a80ad0426051c0fb8264808f01140e1804b08820dcc0d480a301a6035401686ab078603643318043019210a4124804706720f9c30c84110c9a16b42e18085096a11e42c0822903d202ac39b8019040e1c12042c0450386012c22083730192034c06a802d0d560f0c051804706720f9c05a4047814601140e1804b08820dcc06980d5005a1aac1e180c9010a10442d680d90cc602dc39d80b904561c540a3802f0142011a05cc0d3005a028c02281c3009611041b980d50d560f0c0648085016b10440d480d9016a198a05bc0a3008a070c025844106e6034c06a802d0d560f0c0648085082206a406c866300ca02d621180150157170c2d6818c810b0114025844101a6035401686ab0786070c0218419047e107c11b83e3071a0e2c1f2873f0e7601943a180850156125405a80b10ada163452d80ad08d6143c21f83b50866037c38240b18b0a02c205ac0d304c60b5c39b843d147102c6212841906c102ae1b980d301aa1aac20c823f083e08dc2c8858f09e6143c05284650aaa10cc2b784e3098e138439083170e7a014c6c940a5883210a417083571469021601680d3008a0f9439d806508460f8c39f81c3009611041b981a901b2198c06a86ab083208fc214841f046e10ec04285910b1e13cc287852d0c62034439b8263126a11942e3856f0aa9021601680d30e86011404f80ad08d202ac39c40658852092424784b48097028c069802d008a0354042804b00ca0f8c1f3873f026a0ce2051c0d3005a010c06a823f0852107c124859b0b2a165c47d874306721d1c6c180690add012e069802d01aa1aac02281c3084a09141b6836706e21cf439f8737026a0ce403a84230142012c29c853b080a143426d87210e5e02b40f880530342083c30e404b80ea108c0698743010a03643318249046e10ec22a87050032069402585b30b6e17543118103096203b423c847d02821c52050c0d301b2198c06a86ab00e310a420f801f00e101d6214824900e9021606980d90cc610a412482f505e61d0c39b8075889e360a032c04501a6035401686ab0786036433181c3019210a41248619082218fc2d685c300ca1d0c6c1842b089e1c1439b814f034a07a2032c04501a6035401686ab0786070c021823f0852107c03284c70ade02b42348071857e1ce2032c0d301b2198c06a86ab047e107c1b787470ade136c26e873d0e420684116402d808a070c06c80d30192035411f841f010a0fa432d802d0672165403286e705ea01c42b6856f050a131c23280750882136c26e86e10da20ef41b680570c2225a42fe8393066d01d620f823f00e215b4016828508ca03540228085085201d406a8045010a019437383e901a600b419c859501b2196c17a81c306e6010c06486190c9a20340504075877e0ad436e407180e2036406a8045010a196c03286e705ea0544069802d0672165403a83e90386010c06480ad0aa20f0453184a914b6028c22081a906e617c430c85650c6214ba051c0d901aa196c48e801b00321b6c22a86c080e3036406a8045010a196c03286e705ea0544069802d0672165403a83e90386010c2128245019208fc20f84790b02192c326861f096210ec03c856d015a0f0430c8373088201c429d4079847e107c230828480e3131c3238d950c9a032406a83c10ace18640f8836d0da2137c370406581a6035401683390b2a01d406c8045010a) (q (ReplayFast.packedGroup 6 0x11c4d7851f095a12ac3ae8693078613fc4a88203033a0f8c1b385f0808f26dc0f584a701b2034c06b843b08b20124023875d0d261cac33583c300a60cb43fe80a68093265c0b5810b121e2652023c0d901a6035c023875f0cda1a54396832d00a6188c2d885b4808f1094069841f0996132419e87248087034c06c86630032005406a809500e224aa01dc429083e0ad2017c02d0036005406980d5012a08fc20f8079050a1194017803b0e9100be06980d5012a005400d802d00f226cc25489af047e107c142846500320364124823703d600bc1e1803b0cde010c0a18029069a0074388404381a61c7c09783ff132900ee4d989a703162672017c9b3134e034c3b0847d08f604b2016c01501a6035404a8419046e26fc017802d0b1e00ec2a185410ec100ee3d98740805b034c06a8095002a26fc017855b136e106411b802d00861d0438a853f00761d22021c41901a608dc2a185410e2e1d8401dc58d092e0a3a016c0d301aa025400a89bf005e156c4db841901b208dc02185430a82199c3b0802d0b1a00ec3a8404381a6035404a8015137e00bc2ad89b70832036411b87410cc614fc01687490e76163401dc495051d00be06980d5012a00544df841f047e15b400d801911de1d7c3a383c30a8a07ac3b5802f0392034c06c866d02a2032411785b10152007400f8476805f035c0698695033a06a439a81c70ed100b609380d901a60b04016401b802a034c06a809501b208fc214841f0492006c2b689bf005e12d401d875f0e8e19b42a2876b0456123c024802d0e3900ee124842901a6107c11f801b0ada005406a8095137e00bc6c184b5083208dc2ad89b700861d0429f803b0e91010e20c80d3046e150c2a087610077163424585c6805f1d0c3ad85430ec9006e017801b0032005406980d5012a08fc20f80d70076010c02486910eca011c2b7404981a610a41248d83091e027c3aa404388c2161406980d5012a1094122823f0ab2155425e8537136e010c2478753099605e4391403b805e006c00a80d301aa025409889b2805f006c00a80d301aa025411f841f050a11944d3841d0521006e00c801501a6035404a823f0852107c124801b005e01e414284b508ca01243ad402f8582036406984290492012c25a8d83045600ec4a080570cda00bc38e4057847e107c094404b85820364069866900961c64016c03b0059012e20f823f01a61d942b780d70d2215c409384851366011e023872900a6258200dc01501a6035404a84190852107c12482370ab2154400d84b50b221d6c260855508ca01264d3828d05761d3a00dc5590aa20b0400a80d301aa0254212824501b2161423089bb0aaa12f44cb85370036250401d822b027a26540ca81850e65006e06980d5012a00544db824501a608fc00d804304561c6c26581790e25010e12280d3047e1d8c26581790e51006e12280d901a608fc017866b099605e43304019802a034c06a809501b210a412486ab0d6e195c00c86b9096a360c04f86bd0a8626fc2a8822b091e010a00cc0d301aa1adc3558095002a1064214841f046e006400d86bd0a8611a44df86af0aa21644260855508ca0aea022c1270069006e06980d5012a005400c89b3095226bc11f841f0ada15bc03486bf050a11f423d8465025a269a00cc0d501a6005404a801900361af2021c6a500761ac4016c02f1281006e20f823f0ada11842b780d501a6035c341804709aa1a9c359805712c1006625380d301aa1adc3558095002a109412285590a8611ac4df86a30aa216142308555137610bc25e8537136e1aec265851f0d4e36644d74015884a091406c80d30192035411f841f01ae010c022802d0112021c341865700321ae42cd815105ea006c0258479002a0ce403c82090ada160435e86470c96190c1e081ed1b2a187c2f7856709620dcc263843b0a761aea00ac04b08f2006c06a8045005a022406c80d3010e195c00c86b905ea166c064823f083e019400a832d0c4618641e083bd0d7a1acc2b6856f0a96135200ac045005a022404380650096006c06a80d901a6195c00c86b905ea166c0218425048a032411f841f0876005427985850ada1af41e081ed08d6184430983b51b2a18ac2b384c70a761aec21f81a30d42036c35340158876019406a80d901a6195c17a859b01ae1a0c2128419048a08fc20f82370b1a14e423086bb0352005403a804907820ef435e80830d65012603280d501b2034c32b82f502a2166c06486150b520024024401581aa0364069865701ae0054341407581aa034c06b8683019210a420f80770b7a184c1df82bf0d5d012e00d80d5008a00b404480d901a6021c32b80190d720bd40a8859b01ae1a0c0218425048a08fc214841f009615bc35e83c103da01d419c85510412298c234847b09521abc3588a5b010a0d9c1b883730d6a1ab435d8537089a141c07382b4810b034c06b80d50d06109406485ef0be2190c0ce81a90afe1aa435d84f31c0101d606a8045005a02240698087083e08fc2b786bd00321ae420c8429046e16442c784c10aaa119423482bb0d5d019606a80d301ae1a0c1b383730d6a04d435d404b80360354022802d0112036406980870cae006435c82f502a2166c06b868300860324263804b0d7a0f040f685670c7e18641b6836706e61acc35a86bb09be04d435383390342) (ReplayFast.packedGroup 6 0x23e0018aea8087010c047821f039a0e6a047c43700cf11946b84043886e019c021828308c6171c231810505ae028c04782d7061e0e041e840a38866099c13585110a1e03e4229849c8087019c021843501460bd4252842f04d211340d740a380d60d9a047c32f03a1010e0ec832306620cbc0c981a90086290c69484bb0a6216bc12f834f011e028c0fe8191009e043407b8159005d010e60e82f50976097c1a781fd008606ec2b641a9867e0d2c0e884bb04be0d3c0fe81a90012003c5e541a985b20ea40f98267035209fc0dd805883a3003c667419383b20cbc19181d103260a3425d8db904bd064e19788970686064c16683370615064e0c98897068607441ca832f0646081c004826317b9081e1918359040e12ec298825f069e14540fe858f082615b2103c32f040d0dbe19783c4832707443f58323112e0d0c1b784bb0a62097c28c8515035a064a1b7c32f03c90db616c826686cf26d46914363868e32aa0f7c46503dd058e232816286c3001c56640cf819a033c02d4359832204ec07d40a3886203ec28b851907fa028a158c11d0561098e131834f897614c4273434d95de000c625434b801e32ea1a0c00315b90cfe0078cbe867b000c57e433987fa162a19bc4bb0a6206ba196c30505110a8616c82a107020f4a193c46510050c5e0b98d54862b000c59540b380062b6a046c0b301190c2e00483c485eb019c0018b3485e70e446b98d9a85db0f6c19f42e5839e02d2171c25505be277a021c0430b8d0b860e9854880cf0e540e9889700ce023216ece1100310b3616c826a853f0c8c166429780062a6a131c5590a8d06ee14b829e808710c4021853104c606ec28a40438a62010c22e815f1bd90b4e0ed845304cd0b3628e84ec8593000c0048a8a8577119415042b9950e002454f42b580022ae214fc3dd05350a7620d841505fe0ee414d428d80062c6a143c00316390a1600189108507000c58f426585b2099c135826d06860c441c089090535097e29884ec848f09fc25a4245958e0014620423980062cba11ac309186508b6001822c846330d4117c005157508b60078adc8457001455b422980062b3a10fc003001e2b8a0c9c21f0325089e6228225800a2b2a111c003001e2ba20d7c5190a2a06bc1354219843216420edc2df027a0b8c12741b789de139c0db81da840b08145da407188c601c2110c00315f508560c383088427000455f421180022b02107c13310a108361978094841307340b480f1023501be037869c840f000c589420580062a52101ccc71bd107d616e82d300b107ce1ac82dd04d507c60048bbc83df0ecc14f41ed860e01b20f5cccd01ed07a60018af083cf000c54641e580062b9a0efc1cd1a650766035830c8397000c58741c98a3e0d2c3bb41c782f637c2044c3a90111070e0048bdc83830cc470981288153002405441bb8a3206be10f824683530a041a9826881130bc416c8088834f100c06241a58b0a155a0d1c2b304a906860938974833b0cc40cac25704be0c320c6c1cd05d5062e1598258831300345d7418186620cbc5a64175856620ba0b5c2b3166d058e1d982a082a72fb40018aa682a3001c562414f989205360018aec826b001c09a414b9932073466f4147839a04620a1c26f15e905060088bf4827f001c0098011157104d60088aba815302a45d88003152104c61988344825b000c5f741298662095a090c0071581047e63480031621045e62d80031605044e0038011158504460018b14820b000c58b410398ae03ce0018afe81d30cbc1988c1a81cf00440038ac881bf001c0088abc81b7088406240d185720fe2064cbb300062a4a054c0070151028613780a081830dd41a0406b839a01ac0b440bd878a2ee205dc23504860434499406985aa0c2a032c06500d102e6217835106260c7205bc1cd016b33240b440b1854e37ba056c2a105ee07d2055c41b08420d02054c011151102961a8828104d1028e111858e814309c454b409f879e0f5c14f409592f201e2044c2830541021e1d6804b04620a82042c00f1759020e1e7805880f31de412b40778722353203ac4d3068605ec28e851880e30b5c031c26704d60a7403182a080d32e8419a8be080cb0cbc1988ba680af0c3c12c838105460a7a02ac3cd06dd014e0a98180809711940f24049886e08e2023c22507a901161bc81de805700444d1401b89860d5c19040198ae6141200ac01b002a034c06a809501b208fc214841f049224ac092812300320aec20e86748033034c06a8095002a006c124823f024a24ac09180d90ce619e4015853d0cb207ac1e1801907d2035c3298245051611941ce860f0b9e029c02980550ce219dc0c481788057036411f841f0ada26fc2a1867a8037034c06a8095002a006c06980d5012a00540158941022e03640698044805700640158116808710d42988456805f10d42988458805b0e441494019805a00bc00c854b083e08fc401856e8037048c49540198032010c017802d0036005420c8237008e1644260855508ca0124025846901a608fc214841f04920aec092870a8097034c11f8249024a1c3a024c1eb01b2034c124823708d6044c091875f0cda1c741e1834d0052050a023c019008607ac0178571005a006c06980d5012a00544778425048a032406b84790b0a11844dd8555085e131425e8537136e)))) (q (q (ReplayFast.packedGroup 6 0xda0fbc23703ee0cc4675427f86aa09fa15fc00f14e100ae16b802b009508662a682190aa907b61a3834918c502be0f68b0a813302bc04c41fb8662307a035c06b1751077e5e781df17cd03b6076822e8037055c10b84c5075a119400d835503f60f642aa82bf0a990be619882f883b730c46158887185d057e6a181db02be35aa17dc4bf0b8909fe010827f00950be6154825884d30aa46fb404b809609a217ac0f701f2049c0bd848913320062025c04b04cd0b9e614800315a90b5e1d181d8848f091c5f4408381060262025c35100950b4e200858a81af035c13341d3951e002455e40db875e036c14d40ef82e603ba0aec15d0602014205fc1d3004202fc14d40db85b2036a165c03704ba099a0fdc1fb0432375a164c1bd0aa50afe0188357043103fe61b8abd01fe3172126c00916b1057e229815e83a70e9c126414b8296074c0e78c8a856f0bac5c242b5866a062a0d9c1070212007a022c0450366069413442b1897a15a427442a796a60a9c5ab401d86ae0072152c32f03290a762cb859909a10a5e1548d40836310e46c84075885e05cc1998dc700ea34fa03dc1b100f5079e00081e7175908be117800f059108be1178bab000a2a22117c00b00120ad20dcc00f045d02160428bc6836306e40d8429182ca080e0bd81ff81f603e409380fd040636020f2c1e51885070e0e18c6e83e307fc0f8428d81463112144c00318ad0a1662f8003160d0a0e631828180062c2a11fc123047d098e0018a8e84bf31740018b04849b0e8401041f7898e093202ac1f700a9055e262815683c3130c0f040d786fa035a12ec377060a0082126c23706660cd466b42498246121a048c1cd0235015602a83cd012108661fe8218848f00445ff423f855a09ea099c133111d036e1d787cd053610c416a82cf063e0c84063837507b6008201bc03701b600e2043c08701d508f65838ab1066a2cb211bcc0718120cbc601421b84d2086c133421f9ad60b7c169415586b2055400f41fd898a35b20fcc00918b107d662b800917a107861ab81dd86420c7413582f907ee0f3c1898020834b0dfc29b418388ba091c22c40938132024c0fc825c82f3119425e843281a700d4069803c82c305841378ad882c3211c64d40c78126031c04b415984de09e4588405f885e0ebc190842f085a0ebc02f831e803b10bc00e832082af0eb418f414382c2055a06cc1cf19f1035e1eb82ff0041035609189830a860462069c2fd040d02e60c3818315d102b60568aed02862bba056c24d04e609e466940a798ae1624635409f9816305c5f78c0500862ff2048c5bb014d02360468b77039a2d9a046c1d3039e2d8a043c23d048605e2041c09303f2077203ec4c108c20692038cc9d039e3232031c4650111005600a81fc80c300540ac405f802a027a02cc0150159013e00a8062809700540fa403b802a021a018c01500e100ae00a80308047005403e4021802a016200fc015009d007600a826b07ee0be418e80b901050056048803b002a098c06c80d7050600ac496805f003a008400f80230ca5008606c80d501ae007434280210ca100ae00a80d3125900561318009002a07840f78263009625041d4802a8097098c00a81e1009602344a683a900c102360f08263008602341d4894681a7034c10f401d81aa035c34480d901ae1a6400e865481a7036406980d5046e1abc00e8664846f036406980d50046008432b41e185020a0c131800311fa0aa409181e0843f036406980d50e161a8c00f865e83c3098c06980d70731024610f83a9011b098c0088289121901860088a1e802b08fc11b81dd01a60354048823f046e077403081e104c60a1400a80031209005600a811b024e0e0413180d901a6023401a892083c3097c131406183c208fc11b81dd04c601840048947075200444f34061850a0184124899c80c30a141468a1505620182146c285049308fc12481250566048c3df406184c6034c06b812302d21c240308696850b07340e789be84c70a1449e828d12fe098c156892684c7098c148828d12fd0a46148829705160a0c06c80d30852107c49e82b707050a4606c80d306b60a4214bc123124d0a361d48903000e25ea144c00312f50a16000890283c3106411f841f046e07841dd8014850708fc124812485030a144bf42639206000449e425f8006241a10fc36b00020024481421b87f60d7a0aac0f902aa03ea103c15d00a107f61ba83d900b107ce30886090739055e0ab84a283e30f842b741d9867606ba0e8c1371b7902b620b82e6813f027c05641bb85f6124c15241a7806a069c01c41af897e0c7a0acc21b02b2013a029c10b086e03ac02983fe815b0dd405641a985b2058a0c9c2f707be0afa043c465010d01ae00781f080870044021806a8323076c6b5815f82be0b2a035c0b71b9a087a021c06b035200241838081008606446fa82968323022416c82cd08ca099c1bb819080d706a400483070102010c0c981af08ca000c0358897153906be14783070102010c0c9836f03b1064e04482d9059a11940c941a983b20cc40018aa88327099c1a98191853a0a22086c30302b5010e0088df5001204340218191000635d458e4191808604341838297059a0b64133827f05020d7c20983f5057e0a6a086cdf5021904462328de4821b010c08840a380062ba2021cdcd0085) (ReplayFast.packedGroup 6 0x76a037c01b08c2239c1a18d4304da0b7c046807b00b206f4037408d988a30fc4d88c4280f7006c051803111ce0d0c23c807b008232f203dc18702d2221c0e68c8880f313e4011406f82fe028a034c04f0145017e0c38df502ca32240b98bfa804700540118231001e00541a08023802a00740118244809735646164023803a00541138019003a0054011804b025e0014699888f037a2b3402cc1390762052404b83db0181012e09782c7000a223c07f8acd00960524191898f1581008e00c801d002a30dc61f80231886147c02c8c47039e0c0427e838106860c6c191807880b3052402f8323187609641548b50804730dc25f804b0045006600e8015003230c41048c448033005400c8d59045500666118c370032310c6a48be8803312fc00c80239c0630ea00ec0150046007400780a300b2008609c83b10686061c0b481bd012e07c4010401d802a007202fc01b05b20eb415d4023802a00740118059001e3344184800301710166007804e8097076400d83af01b6012c6b781ae809f061c184808e804707640a483230036012c007826d04ae2b7a00ec223001e37d41144019897e006c16c8089059a10b41aa82cb07420cec14d83dd036d005600d8015043e006431a80150032007462f80451b6e31d200ec015003201bc00180371661005600d801505b20224166805f00b1005600d8191002a006431a40158036064400c8015047231fa00ac0190036064400a8c7518be0a5c5ad401580320074027801b032200540c38023030e01a2027c01b0322005406b40238612344a00ac02302720d541a18149076202ac00a802080470524191801b03220764025826d04ae0a1200ec01b0322006400e80b71859007600d8191003200740118d27193e344469683971b122e6a011c01b0322006400e81871bea0c24650401d8036064411c81870082351c1734019803a008c00c804f18a6315408582f4808b0294022801a809f008c00e8019014a013c03d806b055610dc085860707fe11640bd8127094e02341848c84811b02142b98484810b320c6e38bf880f730cc01bc1cf07350066011801d009e00dc00c8c2500be36dc626401980460074027801b00f60b3402f83431856080c00c407b8046007401b807b05ca31e203dc2e5052e2d8201bcc4905ca3192011c0370046017c0f4814d00060a5c53a406b85fe006a01bc02300be007423c8467006e0bec05280bb0556021202fc01b011210c402f4037803a11e423381b1006e0a0418a820300d100de0c3803700d336dc0ee4037861234546e38c128047013c00e80370046324c6488c8f05ea07fc07e817b05ba37a201bc01d08f2006c05280bb006e011616c8089018e01a421880be806f119c21b810b0c0e06c40224023803a013c00d802305b20b341338351006d008e01182e51945008e173817f02960a5c046401d804611e4027806f00d605241918479003a01ec639898f18b901ee03d825903160a9a03dcc59047e2d4a035c01d05ce36dc613402388f2013c037802300d501be05d80a5003610dc099406b88f2007400d806b0272052419181d104a201ec037898f03d101be1258cd919aa2bb45b9806f180501ae00e82e719160a5c5b1402388f2013c0358157098a006c05280bb016604e41d88149005609fc15583db07b2025c10c8023085a043c0c14157809e01ac23c801d003602cc09c814906460744128807b062a055c4c7828682af092c6818b8318222c2c037c4a9055a01ba035c479003a05fc0de806b02ad0116022818280d704e41d8806b012d055e17380031b6e2b42099c10b030600ac155406b86863704010404f80d6013c05b80c986263132042c4370216060a035c08100360b6404482cd00b310c41a883550596106c05f404f809e37d403580591bea0cf2035c2e103d1016602c806b044202140018b3315662a0c19a8316810b006c16b804b04da000c0d18a8280d701ac6fa800315f229d415a8aa480d7006c16b804b04da37d400181a314e901661408df50299013e00180b715f500860c3817f0592141200ccc33003230c200dc1e1009e016400d802100d5013e00d8059010a006c02c804f177635645d5404f80b2006c027803103bd016600d804f0062007401081e100b22efc5e18bc5042a2ea202cc0b703cd006e00d8059001200840058c2280370164004801b009e00c400580c880b3002400d8059009e00c40108c33184a04cc616405980360024027803100b231441078c5480b3006c004804f0062073418c81568043013c01880208037016400d804e80b30c9c027c059009d07760b481cf03b9084663b8dc717e107766948dc71841035e23381b08193311c1078c40818f0b3c6ff404f84c60322010c3af01b6017c218804f05ee0b5401040598012098c1084021818e0f7c02c802106a20c6a02fc05f01b60ebc0ee8433063e0d5414c80d6834b069422c415785ca320200ec3ad08ca1314219801d042e055c10c84d50035077e0e6817f03be2f2218ec1cf1a650c4e6db8c4886170b94566426384c636dc11b42639b6e0024131401b8062006a155c2ab0a690c1e21b83b68197032c3404305811e311a180c54918890bfe25f81d903ba09fe1a8827e85fb2c340018c6485c30e5c17042ab8a6e380415542379bce2af20ecc3a503b1079e0f38a8d00122aea01bc32d06aa)) (q (ReplayFast.packedGroup 6 0x3ec0bd8309145a016e51881f280ab07d40e1805503860cbc05940558002013c53c4043800a2ffc00b8005190e079402180a903de0a8c6b38cae808700140f280ef01ad005e005811f0206005c5778043157d005e0058081013e01541988129061e0d1400b839500b602745c68111171501ee005811e80ab01ec081800b010e33846b48381072a359c02a8ce6810f002c6a48c17039a059c0b78171012205a41058147028a00140218087016e2b82043c32f053a35a41c2838b0002038c13b8275019617c4066808a80f7002c081800503ca347c5898ce5039a046c09383ff1a4204c460d4015802a181a030c10b01ee099c0dd830680a72e940188b9e805f042c01780f906ba171c181818f00a605dc03080e080d7002c0734069817e074a01fc1bd011900ee04d8381012d005608584370182021c08a81ad00d2005406d84b4802b01a4086845c801701ec01f800a801f09c41378a7e8017002c00a806b14f1002e05380150076003c262800b04d2072a01dc03b001d007e09b813b003d029e005801501e5003e05382e5001d029e00580150209003e007803f002a2b84035c0030015003e007800a807f0044005c00b014e0484005803b00d60b9409f800b802a029c633803b001600fc00a82e518e1029e0538007016204e409a8ac703fa0c2a058c0df0162029a09cc0df014e10dc6fd8150826b04fc05340df81be029e00a8c57002a029c63884c5002a04d2053c139007e00dc00a80a6827300540cd413584d22d52022ccdf008a337202bc33100ad009e09a8a7b004e2c6209acd9f14fa2c8413e829702b104ce60f8c0d168a04bc555404980920162086c303096903060248437021601a408680c102b5036e2108536809310dc06d8295021a0122097c2b304a5043e12a826d06da08ba06dc10901b502a665d80a915d5041e002801881ff002405b8bc081e3000c63d40c784f612a423983cb0acd02a612d80c6805300a400680a90425039e08982a501cd021e083808680f32c6c14b8a808057097c08b828300f200ac0e48bec814f029c5aa827d18ad009609d802481db0014551800317d1036e14a845880f704d403d40d78372329a063c003007d030e1988975166d030621085370091024e15788e9012502fe00182368177000c05d40b981422a3c138827317ad016608481b501d501060068a8e807f30e461b8be91572005461e83311b3e30ec0008059175500d60c08a0c804b030c01a4013855a02e2005c013002a0752002c0050016067a00ec975055a1404093803f0049002e002801d086e10e40208015001629bc5408a7d066a0252005c01d087210dc002804108720054005818b04920acc03282e3047901060208a7914de2a0453f8335048101060098aa9056a2c4a00ec013000a02fc00e800500262924060806700822acc6ac800b154206a4543404188ca010415080ec8083005459280411ab206a456b40c18182031c06aca6f1b3e29ea063c0c701930a5c55540c78382030600a8a7d052e2c6200ec0050026007405fca75154a2bbc00a802d804e2bca00ec013000a02fc01682bf0182007455a40c1802a00c40138b27063a2c8a016c013000a02fc016801d150900b600a802d003a2ad417c8b1e817f007458b40bb95120d145db40b981aa0a4a059c18b167902ae66a803119b501b60368cf6814b130420983ab0b0e0ca2051c1cf05d5024e00a821a80bf10e402f408f8b2e0982046c465076607bc0c98096810b07e45e9407b802a0d3203ccb0900063182037c003189d01ae008836080d3069422d403985b604f401c82c280bf05dc27740398072057407b405992f20b3202ac2a303c5013e197818a809b058c019804b83de0ecc049404782463772022c55b08e501060058a94807b0024561402d803a2c9a015c3331651009e198818a804701540134021855a00b200ec88f01e20c2200ac1e10029006e62c80031601006657180031875005600c801b002a08c200dc00f003200541a040198042006400e82248033006400d80231a8609b4010801d11ce0614015834300f601ac0468502805710dc0fe4021802a0a3400d80231a8609b400c8045002a008461d8645186d008e0158023007a31fc1248b5e804700ac00c8185007a0104011806b06120212011c019005600f40208023002a0664026804b030a356461981cf0ae620d2020c045030a011c0358059037a08446998040808f01140238d5905cd011e020812f1ab225d45a7403d801e00ae00a828d003200540108c410056311c01e81cf00d6310c0b3817317d100f60228c3b0056311c1708c228057011461d84c51c0630da010c019002a013c015806b004100ae00d802b00bd008e19c82d304d500660118019007a00c4064403d802a08b400cc0230036350c16f806f003201a403c808f190a073c08d8127007a00e402381430972128a047c1850036239c1a18d430a0609b4046c30902ca319464184cd04ad01e6007806980de006400d802311ce0d0c018801500f2028c0c385030612332c28f8cce803301bc00d802311ce0d546a182df002a01a400c81d904ba00e4093800f000a223c566407b830a356411a4069806201a403ccc371b6e30ea037c01b0046350c136801500f201bc03d814900b20c8c0de800f04ae353c631407b80de006c4738343001e08940c28d4f039a) (q (ReplayFast.packedGroup 6 0x9e45ef40198022005c1368061001629f413c8b90802f002c00881a3049a002c59f4011802200640e08a87002e2e8a00cc3ff024e030c04a401782d6094a008c011002e07040188001008e2ac200bc1c1002d004600881c107fe049c4ba8017800229ba008c00101aa002c01380c8801f04a45434009800a005400180f902160024014800b002602e41028013002204a45ce4009800a005400180f902160024007801706622a1c5d181ff04f21914029401780160812007c00b040a02ec0e08a868013005400180010016002404a803c8013002c004800105720cc45614003800a005400b800301f6049c4ba801b001e006413c800301f203f412781291bd22d2a00dc00b001e000c127801b03fe2e4a00dc1a101f50066005800f0006093c00c81ff1645006604a826506622aac14b8a6e801f002c0018607001e2c840e08aae801f000c30380190036000c3038019052e09940fd800e803707045a440198016000c30380f0802f006400b80128033005400280030c0e0064009801b04de04a4003817514dd006e009801b0662050200dc2570ece09c45954019800603ec09380f901fa00640aa80130c0e01ac21c81770976001c00d826f08960a7c12b401b92ea29fa001c0190006006c0bb801f01c1006e005801d03ee006c00581f70016003c037401d838e000a00dcaf900b62bca001c0030216006c08a400f84ae025402e40038016008410e8025003a03ac07a802b036605ec00c8197001e000c016802318f601445fa4023801610c413c802317d62fcc17280e317f200cc5fb40238016008c0978b588067075c019402d958a00b454f40038016000c01a8b21155e0cc40088042806b002c218802d154a2ab400882e502d2004c55a820d037a09940198078805b00b400580268067002c15885690a66017c1768200805b002c0338033005a002c1728023164d00ce005802314f9003e00c819702f60a3c007402b818a069c20a820680430094010801d885a10e40bd800f8016003c0358013052e022400e81331a4a371c674402181d603d4069400f801600d4007802100260834044898f171d009608e80dd03d50086005803515020d145cc401b823a33341ff4019821201fc00c400f801600d400782568033002c121823b024a04246b58233004203dc07c81b500b2049c08a842d085e10e4049808908420b14019801d0016046c0de801b01a2026400c4021848608ec0928059002610e4035401d841a01e40018b5d052e31da00dc00b12ea2dd200cc0b700e1005e0058112802b002c08b8153002e001400a800300d200745a94017800a005c00c801515da006c58282e5016a2c340de8311070201f4583823f14ed006e0178d3f1611006600a8343157a0d24009826b0582140453b4017800a005400b81ed00260bcc0578b0c802f001400a80af161a00146cd8015802e053c00a80190036004c0038b070072010200dc439006205e45bf80a31a25006600a802519fd00560a78017002a006c00c8021098e0c9c1728d17170a285c50982b7024606fc0e280c712ea36540958c13161a17a40b68527020201cc0be81aa804310e403382e505f9005e00b801519aa312466c8021015612a45b981231bba01140318bcc80332df4051818d05d6343c01f8c96802f005c00c802598b200840af80848033005c0188039002600840c44017802a005c005802a802f005c00c82e5001634546098d0b066605cc01d4019829602d200bc017002a0064232802501fe0224010402580ce029407280f901ee01346dd804a8033002c67d8cfd19fe3034680833302e60af41488012802f002c62d8c5918c200dc632806700ea2fb200ac437002e0064012801518b23124630806718ca00de0778bec804b00bc00c84370c0e01241ff4019821635ac0344017829a042c07c817b006e05a400181bd039a2c04568808d1619001600b80051c09005e0128055000a0c1408384650032015c5518b41009e0acc0f28253002d016e152804280a306740284055804a00646cf80ec8033015402d800b000a006414b8b6e80b7002c02d405580160014182805500b732d4009405588ca08bc17882a3021d009602a805b00490176138801280b7016c0838331000a091c132822e80b701dc02ac00b000a183201dc167037a0c3c01d805c80a30704009404980922612021c0950025009604a81950025008e1988129012a09bc00940218022004a00bc1111801004e0058017002633846698d9f1809004e00b80210016288450e8b8919de048c156818b1a9a32a408c825500260ef41f281cd05d20da44614021802e18e400b802100460a24027802480472bfc0278b128043005c1568123098e008457f8d9f1b9a004c01184768043005c0288043004208fc67c8df919e5014626380248087002c0028caf19e200dc017806d19f1009615681231b3e263c6a6825512ce0c941958013023211dc1c48275037e023a00bc00b002e34645c38ced03160cc460a4017869a010c03d8005002e32bc198818b16d9005e021828b00f6009400b832700a20cc409483d3061a096406782ef06ca0f8c1df82e500b501465bc80d905d5010e0968aa8804b002c08f8043002e0a2c02a8039020603a412c8257061a0c3c15183bf04da0bbc1b283e30702078c14d82d103a2014425a8307015a058401280830066) (ReplayFast.packedGroup 2 0xa005400180090002004c008800d0026005c003800b001e2a5200bc00b014209c40178a95150e0d8c54d4011801605ec00680bd00ca095c2ee82711b8e2a1a000c005002a000c0058011002e09b4030801b0032048c1598001155a2c8413d8b230062009a00dc00b152a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21476 : (runProg 6 (evenMask 217) (s21476,get4 s21476 0) p21476).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1.H3 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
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
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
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
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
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
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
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
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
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
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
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
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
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
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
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
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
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
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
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
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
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
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [15] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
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
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6197 := (m.poolC false [9, 34] [15] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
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
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6325 := (m.poolC false [12, 51] [15] 0 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 51] [63] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6495 := (m.poolC false [24, 33] [63] 0 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6509 := (m.poolC false [24, 51] [15] 0 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 60] [15] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 60] [63] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 60] [15] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 60] [63] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6637 := (m.poolC false [40, 54] [15] 0 0 (by decide))
  have Z6639 := (m.poolC false [40, 54] [63] 0 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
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
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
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
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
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
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h21 h50 h51 h54 h57 h66 h68 h75 h82 h85 h89 h115 h118
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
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
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u70 := (R u82 (R u66 (R u65 Z67 65) 66) 82)
  have u74 := (R u82 (R u66 (R u65 Z69 65) 66) 82)
  have u98 := (R u82 (R u66 (R u65 Z71 65) 66) 82)
  have u18 := (R u82 Z883 82)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u54 (R u49 (R u21 Z2688 21) 49) 54)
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
  have u139 := (R Z3424 u196 196)
  have u141 := (R Z3445 u198 198)
  have u147 := (R Z3500 u196 196)
  have u149 := (R Z3521 u198 198)
  have u153 := (R Z3559 u200 200)
  have u156 := (R Z3585 u200 200)
  have u162 := (R Z3632 u194 194)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u180 := (R Z3793 u194 194)
  have u182 := (R Z3810 u194 194)
  have u183 := (R Z3820 u196 196)
  have good : Claims4 f s21476 := ⟨⟨⟨⟨⟨⟨(R u3 (R u1 Z89 1) 3),Z5550,(R u3 (R u1 Z89 1) 3),(R u3 (R u1 Z89 1) 3)⟩,⟨Z1570,(R Z6540 u98 98),Z1570,Z1570⟩,⟨(R u112 Z2435 112),(R Z7221 u74 74),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3716⟩,⟨⟨Z618,Z5757,Z618,Z618⟩,⟨Z1852,(R (R Z6728 u68 68) u70 70),Z1852,Z1852⟩,⟨Z2807,(R Z7394 u75 75),Z2807,Z2807⟩,Z4900⟩,⟨⟨Z1009,(R Z5958 u68 68),Z1009,Z1009⟩,⟨(R u112 Z2071 112),(R (R Z6840 u68 68) u98 98),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R (R Z3022 u57 57) u187 187),(R Z7745 u98 98),(R (R Z3022 u57 57) u187 187),(R (R Z3022 u57 57) u187 187)⟩,Z5186⟩,⟨⟨Z1373,(R Z6264 u75 75),Z1373,Z1373⟩,⟨Z2295,(R (R Z6998 u70 70) u98 98),Z2295,Z2295⟩,Z3235,Z5370⟩⟩,⟨⟨⟨Z263,Z5604,Z263,Z263⟩,⟨(R u96 Z1606 96),Z6575,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2481 112),(R Z7271 u74 74),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3830⟩,⟨⟨Z678,Z5785,Z678,Z678⟩,⟨(R (R Z1923 u69 69) u97 97),(R (R Z6749 u68 68) u74 74),(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨(R Z2836 u115 115),Z7485,(R Z2836 u115 115),(R Z2836 u115 115)⟩,Z5057⟩,⟨⟨(R u54 (R u21 Z1104 21) 54),(R Z6030 u70 70),(R u54 (R u21 Z1104 21) 54),(R u54 (R u21 Z1104 21) 54)⟩,⟨(R (R Z2135 u73 73) u97 97),(R Z6863 u68 68),(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨Z3055,Z7784,Z3055,Z3055⟩,Z5236⟩,⟨⟨(R u32 Z1425 32),(R Z6312 u98 98),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2326,(R Z7046 u74 74),Z2326,Z2326⟩,(R u112 (R u96 Z3309 96) 112),Z5404⟩⟩,⟨⟨⟨Z354,Z5678,Z354,Z354⟩,⟨(R u96 Z1651 96),Z6624,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2647,(R Z7328 u75 75),Z2647,Z2647⟩,Z3879⟩,⟨⟨Z749,Z5836,Z749,Z749⟩,⟨Z1977,(R (R Z6771 u68 68) u75 75),Z1977,Z1977⟩,⟨(R u113 Z2930 113),Z7612,(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z5077⟩,⟨⟨(R Z1196 u85 85),Z6110,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R (R Z2188 u74 74) u98 98),(R (R Z6904 u70 70) u74 74),(R (R Z2188 u74 74) u98 98),(R (R Z2188 u74 74) u98 98)⟩,Z3109,Z5263⟩,⟨⟨(R u21 Z1474 21),Z6348,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨(R u48 Z2351 48),(R Z7072 u98 98),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3437,Z5458⟩⟩,⟨⟨⟨Z518,Z5730,Z518,Z518⟩,⟨(R (R (R Z1786 u33 33) u51 51) u163 163),Z6696,(R (R (R Z1786 u33 33) u51 51) u163 163),(R (R (R Z1786 u33 33) u51 51) u163 163)⟩,⟨(R u113 Z2718 113),(R (R Z7359 u75 75) u98 98),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z4771⟩,⟨⟨(R u82 (R u66 Z923 66) 82),Z5866,(R u82 (R u66 Z923 66) 82),(R u82 (R u66 Z923 66) 82)⟩,⟨Z2024,(R Z6809 u68 68),Z2024,Z2024⟩,⟨Z2989,(R Z7698 u89 89),Z2989,Z2989⟩,Z5141⟩,⟨⟨(R u96 Z1247 96),(R Z6174 u74 74),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R Z2240 u75 75),(R (R Z6931 u70 70) u75 75),(R Z2240 u75 75),(R Z2240 u75 75)⟩,(R u54 Z3167 54),Z5306⟩,⟨⟨(R Z1516 u85 85),(R (R Z6493 u89 89) u98 98),(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u112 Z2390 112),Z7155,(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3572,Z5501⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z99 1) 3),Z5564,(R u3 (R u1 Z99 1) 3),(R u3 (R u1 Z99 1) 3)⟩,⟨(R u32 Z1576 32),(R Z6548 u98 98),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2458 48),(R (R Z7245 u74 74) u89 89),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3735⟩,⟨⟨Z634,Z5765,Z634,Z634⟩,⟨(R (R Z1870 u68 68) u98 98),(R (R Z6732 u68 68) u75 75),(R (R Z1870 u68 68) u98 98),(R (R Z1870 u68 68) u98 98)⟩,⟨(R (R (R Z2813 u51 51) u53 53) u183 183),Z7420,(R (R (R Z2813 u51 51) u53 53) u183 183),(R (R (R Z2813 u51 51) u53 53) u183 183)⟩,Z4912⟩,⟨⟨(R u82 Z1017 82),(R (R Z5989 u68 68) u98 98),(R u82 Z1017 82),(R u82 Z1017 82)⟩,⟨Z2084,(R (R Z6845 u68 68) u98 98),Z2084,Z2084⟩,⟨Z3031,(R Z7751 u98 98),Z3031,Z3031⟩,Z5211⟩,⟨⟨Z1378,(R Z6278 u75 75),Z1378,Z1378⟩,⟨Z2306,(R Z7002 u70 70),Z2306,Z2306⟩,Z3251,Z5374⟩⟩,⟨⟨⟨Z300,Z5622,Z300,Z300⟩,⟨(R u32 Z1629 32),Z6592,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2485 112),(R Z7299 u75 75),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3859⟩,⟨⟨Z695,Z5798,Z695,Z695⟩,⟨Z1931,(R (R Z6755 u68 68) u74 74),Z1931,Z1931⟩,⟨(R u54 Z2841 54),(R Z7582 u89 89),(R u54 Z2841 54),(R u54 Z2841 54)⟩,Z5061⟩,⟨⟨(R u21 Z1149 21),(R (R Z6040 u70 70) u75 75),(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨Z2140,(R Z6870 u68 68),Z2140,Z2140⟩,⟨Z3066,Z7816,Z3066,Z3066⟩,Z5243⟩,⟨⟨(R u32 Z1432 32),Z6320,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2333,(R Z7053 u75 75),Z2333,Z2333⟩,Z3335,Z5410⟩⟩,⟨⟨⟨Z378,Z5698,Z378,Z378⟩,⟨(R u96 Z1655 96),Z6637,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R (R (R Z2651 u50 50) u51 51) u180 180),(R (R (R Z7343 u75 75) u89 89) u98 98),(R (R (R Z2651 u50 50) u51 51) u180 180),(R (R (R Z2651 u50 50) u51 51) u180 180)⟩,Z3883⟩,⟨⟨Z777,Z5849,Z777,Z777⟩,⟨Z1991,(R (R Z6776 u68 68) u75 75),Z1991,Z1991⟩,⟨Z2958,Z7620,Z2958,Z2958⟩,Z5100⟩,⟨⟨(R u32 Z1210 32),(R Z6128 u89 89),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2204,(R (R Z6911 u70 70) u74 74),Z2204,Z2204⟩,(R (R (R Z3131 u53 53) u57 57) u189 189),Z5267⟩,⟨⟨(R u21 Z1481 21),Z6416,(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨(R u48 Z2361 48),Z7105,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3454,Z5464⟩⟩,⟨⟨⟨Z531,Z5739,Z531,Z531⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),Z6708,(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨(R u54 Z2748 54),(R Z7363 u75 75),(R u54 Z2748 54),(R u54 Z2748 54)⟩,Z4780⟩,⟨⟨(R u82 Z927 82),Z5871,(R u82 Z927 82),(R u82 Z927 82)⟩,⟨(R u48 Z2035 48),(R Z6816 u68 68),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2994,(R Z7705 u89 89),Z2994,Z2994⟩,Z5145⟩,⟨⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R Z6202 u74 74),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R u48 Z2253 48),(R (R Z6960 u70 70) u89 89),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3191,Z5310⟩,⟨⟨(R u32 Z1521 32),(R Z6500 u89 89),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2405 48),(R (R Z7175 u74 74) u75 75),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3615,Z5508⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z103 1) 3),Z5581,(R u3 (R u1 Z103 1) 3),(R u3 (R u1 Z103 1) 3)⟩,⟨(R u32 Z1580 32),(R Z6564 u98 98),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2471 48),(R (R Z7255 u74 74) u98 98),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3758⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z5772,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R Z6739 u68 68),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,⟨Z2822,(R Z7442 u89 89),Z2822,Z2822⟩,Z4933⟩,⟨⟨(R Z1040 u68 68),(R Z5998 u68 68),(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R Z6849 u68 68),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z3041,(R Z7764 u98 98),Z3041,Z3041⟩,Z5221⟩,⟨⟨Z1404,(R Z6290 u75 75),Z1404,Z1404⟩,⟨Z2312,(R Z7016 u70 70),Z2312,Z2312⟩,Z3262,Z5380⟩⟩,⟨⟨⟨Z335,Z5658,Z335,Z335⟩,⟨(R u96 Z1643 96),Z6599,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u113 Z2515 113),(R Z7305 u75 75),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3863⟩,⟨⟨Z724,Z5811,Z724,Z724⟩,⟨Z1937,(R (R Z6760 u68 68) u74 74),Z1937,Z1937⟩,⟨Z2865,(R Z7590 u98 98),Z2865,Z2865⟩,Z5065⟩,⟨⟨(R u21 Z1163 21),(R Z6072 u70 70),(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨Z2145,(R Z6880 u68 68),Z2145,Z2145⟩,Z3080,Z5253⟩,⟨⟨(R u96 Z1445 96),Z6328,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2340,(R Z7059 u75 75),Z2340,Z2340⟩,Z3392,Z5416⟩⟩,⟨⟨⟨(R (R Z405 u68 68) u70 70),Z5707,(R (R Z405 u68 68) u70 70),(R (R Z405 u68 68) u70 70)⟩,⟨Z1723,Z6648,Z1723,Z1723⟩,⟨Z2672,(R (R Z7349 u75 75) u89 89),Z2672,Z2672⟩,Z4733⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5856,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z2007,(R (R Z6783 u68 68) u98 98),Z2007,Z2007⟩,⟨(R (R (R Z2967 u50 50) u57 57) u186 186),Z7632,(R (R (R Z2967 u50 50) u57 57) u186 186),(R (R (R Z2967 u50 50) u57 57) u186 186)⟩,Z5116⟩,⟨⟨(R u32 Z1221 32),Z6148,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2217,(R (R Z6919 u70 70) u75 75),Z2217,Z2217⟩,Z3154,Z5287⟩,⟨⟨Z1485,Z6427,Z1485,Z1485⟩,⟨(R u112 Z2376 112),(R Z7128 u98 98),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3460,Z5478⟩⟩,⟨⟨⟨Z568,Z5744,Z568,Z568⟩,⟨Z1822,(R (R (R Z6715 u68 68) u70 70) u75 75),Z1822,Z1822⟩,⟨(R (R u54 (R (R Z2755 u50 50) u53 53) 54) u182 182),(R Z7369 u75 75),(R (R u54 (R (R Z2755 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2755 u50 50) u53 53) 54) u182 182)⟩,Z4800⟩,⟨⟨(R u3 Z953 3),(R Z5914 u98 98),(R u3 Z953 3),(R u3 Z953 3)⟩,⟨(R u48 Z2044 48),(R (R Z6831 u68 68) u89 89),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2998,(R Z7735 u98 98),Z2998,Z2998⟩,Z5160⟩,⟨⟨Z1314,(R Z6224 u74 74),Z1314,Z1314⟩,⟨(R u48 Z2260 48),(R Z6965 u70 70),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3211,Z5336⟩,⟨⟨(R u32 Z1532 32),(R Z6512 u89 89),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2410 48),(R (R Z7180 u74 74) u75 75),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3619,Z5531⟩⟩⟩,⟨⟨⟨⟨Z158,Z5589,Z158,Z158⟩,⟨(R u96 Z1602 96),(R Z6568 u98 98),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2476 112),(R Z7261 u74 74),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3762⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z5781,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨Z1900,(R Z6745 u68 68),Z1900,Z1900⟩,⟨Z2829,(R Z7452 u98 98),Z2829,Z2829⟩,Z4957⟩,⟨⟨(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149),(R Z6020 u68 68),(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨(R Z2130 u97 97),(R Z6856 u68 68),(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨(R Z3049 u115 115),Z7769,(R Z3049 u115 115),(R Z3049 u115 115)⟩,Z5231⟩,⟨⟨(R (R Z1410 u75 75) u89 89),(R Z6308 u89 89),(R (R Z1410 u75 75) u89 89),(R (R Z1410 u75 75) u89 89)⟩,⟨Z2316,(R Z7024 u70 70),Z2316,Z2316⟩,(R u48 (R u32 Z3283 32) 48),Z5388⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z5669,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u96 Z1647 96),Z6606,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u113 (R u82 Z2557 82) 113),(R Z7323 u75 75),(R u113 (R u82 Z2557 82) 113),(R u113 (R u82 Z2557 82) 113)⟩,Z3875⟩,⟨⟨Z738,Z5816,Z738,Z738⟩,⟨(R (R (R Z1973 u70 70) u98 98) u118 118),(R (R Z6766 u68 68) u75 75),(R (R (R Z1973 u70 70) u98 98) u118 118),(R (R (R Z1973 u70 70) u98 98) u118 118)⟩,⟨(R Z2892 u118 118),Z7601,(R Z2892 u118 118),(R Z2892 u118 118)⟩,Z5069⟩,⟨⟨Z1181,(R Z6092 u70 70),Z1181,Z1181⟩,⟨Z2162,(R (R Z6890 u70 70) u89 89),Z2162,Z2162⟩,Z3103,Z5259⟩,⟨⟨(R u96 Z1456 96),Z6340,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2344,(R Z7065 u75 75),Z2344,Z2344⟩,Z3399,Z5429⟩⟩,⟨⟨⟨Z478,Z5721,Z478,Z478⟩,⟨(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),Z6668,(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R Z2676 u115 115),(R (R Z7354 u75 75) u98 98),(R Z2676 u115 115),(R Z2676 u115 115)⟩,Z4753⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5860,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z2016,(R Z6787 u68 68),Z2016,Z2016⟩,⟨Z2983,(R (R Z7691 u89 89) u98 98),Z2983,Z2983⟩,Z5133⟩,⟨⟨(R u96 Z1236 96),Z6162,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2232,(R (R Z6925 u70 70) u75 75),Z2232,Z2232⟩,Z3158,Z5298⟩,⟨⟨Z1508,Z6440,Z1508,Z1508⟩,⟨(R u112 Z2386 112),(R Z7133 u98 98),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3514,Z5487⟩⟩,⟨⟨⟨Z591,Z5748,Z591,Z591⟩,⟨Z1834,(R (R Z6722 u68 68) u70 70),Z1834,Z1834⟩,⟨Z2787,(R Z7376 u75 75),Z2787,Z2787⟩,Z4808⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5950,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R u112 Z2061 112),(R (R Z6836 u68 68) u89 89),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3009,(R Z7740 u98 98),Z3009,Z3009⟩,Z5179⟩,⟨⟨(R (R Z1356 u74 74) u89 89),(R (R Z6256 u75 75) u98 98),(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R u112 Z2274 112),(R (R Z6992 u70 70) u98 98),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3228,Z5360⟩,⟨⟨(R u96 Z1548 96),(R Z6532 u89 89),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2430 112),(R (R Z7187 u74 74) u75 75),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3686,Z5541⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z90 1) 3),Z5557,(R u3 (R u1 Z90 1) 3),(R u3 (R u1 Z90 1) 3)⟩,⟨(R u32 Z1573 32),(R Z6541 u98 98),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2436 112),(R (R (R Z7238 u74 74) u89 89) u98 98),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3719⟩,⟨⟨Z621,Z5758,Z621,Z621⟩,⟨(R Z1865 u98 98),(R (R Z6729 u68 68) u70 70),(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨(R (R (R Z2808 u51 51) u53 53) u183 183),(R Z7396 u75 75),(R (R (R Z2808 u51 51) u53 53) u183 183),(R (R (R Z2808 u51 51) u53 53) u183 183)⟩,Z4904⟩,⟨⟨Z1014,(R (R Z5966 u68 68) u75 75),Z1014,Z1014⟩,⟨(R u112 Z2073 112),(R (R Z6841 u68 68) u98 98),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R (R (R Z3023 u51 51) u57 57) u187 187),(R Z7746 u98 98),(R (R (R Z3023 u51 51) u57 57) u187 187),(R (R (R Z3023 u51 51) u57 57) u187 187)⟩,Z5189⟩,⟨⟨Z1374,(R Z6268 u75 75),Z1374,Z1374⟩,⟨Z2300,(R (R Z6999 u70 70) u98 98),Z2300,Z2300⟩,Z3236,Z5371⟩⟩,⟨⟨⟨Z267,Z5606,Z267,Z267⟩,⟨(R u96 Z1607 96),Z6576,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2482 112),(R Z7294 u75 75),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3831⟩,⟨⟨Z679,Z5786,Z679,Z679⟩,⟨Z1924,(R (R Z6751 u68 68) u74 74),Z1924,Z1924⟩,⟨(R Z2838 u115 115),Z7488,(R Z2838 u115 115),(R Z2838 u115 115)⟩,Z5058⟩,⟨⟨(R u54 (R u21 Z1105 21) 54),(R Z6032 u70 70),(R u54 (R u21 Z1105 21) 54),(R u54 (R u21 Z1105 21) 54)⟩,⟨Z2136,(R Z6865 u68 68),Z2136,Z2136⟩,⟨Z3056,Z7795,Z3056,Z3056⟩,Z5239⟩,⟨⟨(R u32 Z1426 32),Z6314,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2327,(R Z7047 u74 74),Z2327,Z2327⟩,(R u112 (R u96 Z3310 96) 112),Z5405⟩⟩,⟨⟨⟨Z372,Z5679,Z372,Z372⟩,⟨(R u96 Z1652 96),Z6626,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2648,(R Z7329 u75 75),Z2648,Z2648⟩,Z3880⟩,⟨⟨Z764,Z5837,Z764,Z764⟩,⟨Z1980,(R (R Z6772 u68 68) u75 75),Z1980,Z1980⟩,⟨(R u113 Z2933 113),Z7614,(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z5083⟩,⟨⟨(R Z1198 u85 85),Z6112,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2189,(R (R Z6908 u70 70) u74 74),Z2189,Z2189⟩,Z3115,Z5264⟩,⟨⟨Z1476,(R Z6408 u89 89),Z1476,Z1476⟩,⟨(R u48 Z2352 48),Z7080,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3439,Z5459⟩⟩,⟨⟨⟨Z519,Z5733,Z519,Z519⟩,⟨Z1796,Z6698,Z1796,Z1796⟩,⟨(R u113 Z2719 113),(R (R Z7360 u75 75) u98 98),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z4773⟩,⟨⟨(R u82 Z924 82),Z5867,(R u82 Z924 82),(R u82 Z924 82)⟩,⟨Z2025,(R Z6810 u68 68),Z2025,Z2025⟩,⟨Z2990,(R Z7699 u89 89),Z2990,Z2990⟩,Z5142⟩,⟨⟨Z1255,(R (R Z6190 u74 74) u89 89),Z1255,Z1255⟩,⟨(R u48 Z2243 48),(R (R Z6935 u70 70) u89 89),(R u48 Z2243 48),(R u48 Z2243 48)⟩,(R u54 Z3175 54),Z5307⟩,⟨⟨(R (R Z1517 u85 85) u89 89),(R (R Z6495 u89 89) u98 98),(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u48 Z2402 48),Z7159,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3591,Z5503⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z5574,(R u3 (R u1 Z100 1) 3),(R u3 (R u1 Z100 1) 3)⟩,⟨(R u32 Z1577 32),(R Z6556 u98 98),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2461 48),(R (R Z7248 u74 74) u98 98),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3738⟩,⟨⟨(R (R (R Z639 u5 5) u9 9) u141 141),Z5767,(R (R (R Z639 u5 5) u9 9) u141 141),(R (R (R Z639 u5 5) u9 9) u141 141)⟩,⟨Z1871,(R Z6735 u68 68),Z1871,Z1871⟩,⟨Z2815,(R (R Z7434 u89 89) u98 98),Z2815,Z2815⟩,Z4916⟩,⟨⟨(R u82 Z1019 82),(R (R Z5992 u68 68) u98 98),(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨(R (R (R Z2105 u9 9) u33 33) u169 169),(R (R Z6846 u68 68) u98 98),(R (R (R Z2105 u9 9) u33 33) u169 169),(R (R (R Z2105 u9 9) u33 33) u169 169)⟩,⟨Z3032,(R Z7753 u98 98),Z3032,Z3032⟩,Z5213⟩,⟨⟨Z1380,(R Z6280 u75 75),Z1380,Z1380⟩,⟨Z2308,(R Z7003 u70 70),Z2308,Z2308⟩,Z3258,Z5375⟩⟩,⟨⟨⟨Z308,Z5628,Z308,Z308⟩,⟨(R u32 Z1631 32),Z6596,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u112 Z2487 112),(R Z7301 u75 75),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3860⟩,⟨⟨Z697,Z5800,Z697,Z697⟩,⟨(R u54 Z1932 54),(R (R Z6756 u68 68) u74 74),(R u54 Z1932 54),(R u54 Z1932 54)⟩,⟨(R u54 Z2852 54),(R Z7584 u89 89),(R u54 Z2852 54),(R u54 Z2852 54)⟩,Z5062⟩,⟨⟨(R u21 Z1152 21),(R Z6042 u70 70),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨Z2141,(R Z6872 u68 68),Z2141,Z2141⟩,⟨Z3075,Z7819,Z3075,Z3075⟩,Z5244⟩,⟨⟨(R Z1437 u156 156),Z6324,(R Z1437 u156 156),(R Z1437 u156 156)⟩,⟨Z2335,(R Z7055 u75 75),Z2335,Z2335⟩,Z3337,Z5411⟩⟩,⟨⟨⟨Z379,Z5702,Z379,Z379⟩,⟨(R u96 Z1656 96),Z6639,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R (R (R Z2652 u50 50) u51 51) u180 180),(R (R Z7344 u75 75) u89 89),(R (R (R Z2652 u50 50) u51 51) u180 180),(R (R (R Z2652 u50 50) u51 51) u180 180)⟩,Z3884⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5850,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1993,(R (R Z6777 u68 68) u75 75),Z1993,Z1993⟩,⟨Z2959,Z7622,Z2959,Z2959⟩,Z5103⟩,⟨⟨(R u32 Z1212 32),Z6136,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2205,(R (R Z6913 u70 70) u74 74),Z2205,Z2205⟩,Z3133,Z5272⟩,⟨⟨Z1482,Z6420,Z1482,Z1482⟩,⟨(R u48 Z2362 48),Z7106,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3455,Z5467⟩⟩,⟨⟨⟨(R u3 Z532 3),Z5741,(R u3 Z532 3),(R u3 Z532 3)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),Z6710,(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨(R u54 Z2749 54),(R Z7364 u75 75),(R u54 Z2749 54),(R u54 Z2749 54)⟩,Z4781⟩,⟨⟨(R u82 (R Z931 u81 81) 82),Z5883,(R u82 (R Z931 u81 81) 82),(R u82 (R Z931 u81 81) 82)⟩,⟨(R u48 Z2038 48),(R Z6817 u68 68),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2995,(R Z7715 u89 89),Z2995,Z2995⟩,Z5146⟩,⟨⟨Z1307,(R Z6204 u74 74),Z1307,Z1307⟩,⟨(R u48 Z2254 48),(R (R Z6961 u70 70) u98 98),(R u48 Z2254 48),(R u48 Z2254 48)⟩,(R Z3206 u118 118),Z5312⟩,⟨⟨(R u32 Z1522 32),(R Z6504 u89 89),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2407 48),(R (R (R Z7177 u74 74) u75 75) u89 89),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3616,Z5526⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z104 1) 3),Z5582,(R u3 (R u1 Z104 1) 3),(R u3 (R u1 Z104 1) 3)⟩,⟨(R u32 Z1581 32),(R Z6565 u98 98),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2472 112),(R (R Z7256 u74 74) u98 98),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3759⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z5775,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R Z6740 u68 68),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,⟨Z2823,(R Z7443 u89 89),Z2823,Z2823⟩,Z4934⟩,⟨⟨(R u21 Z1044 21),(R Z6000 u68 68),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z2110,(R Z6853 u68 68),Z2110,Z2110⟩,⟨Z3044,(R Z7765 u98 98),Z3044,Z3044⟩,Z5222⟩,⟨⟨(R (R Z1407 u75 75) u89 89),(R Z6292 u75 75),(R (R Z1407 u75 75) u89 89),(R (R Z1407 u75 75) u89 89)⟩,⟨Z2313,(R Z7018 u70 70),Z2313,Z2313⟩,Z3264,Z5381⟩⟩,⟨⟨⟨Z346,Z5661,Z346,Z346⟩,⟨(R u96 Z1644 96),Z6600,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),(R Z7306 u75 75),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115)⟩,Z3864⟩,⟨⟨Z735,Z5812,Z735,Z735⟩,⟨(R u54 Z1943 54),(R (R Z6762 u68 68) u74 74),(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨(R Z2888 u118 118),(R Z7591 u98 98),(R Z2888 u118 118),(R Z2888 u118 118)⟩,Z5066⟩,⟨⟨(R u21 Z1164 21),(R Z6074 u70 70),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z2146,(R Z6881 u68 68),Z2146,Z2146⟩,Z3081,Z5254⟩,⟨⟨(R u96 Z1446 96),Z6334,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2341,(R Z7060 u75 75),Z2341,Z2341⟩,Z3394,Z5422⟩⟩,⟨⟨⟨Z471,Z5712,Z471,Z471⟩,⟨(R (R (R Z1733 u33 33) u50 50) u162 162),Z6652,(R (R (R Z1733 u33 33) u50 50) u162 162),(R (R (R Z1733 u33 33) u50 50) u162 162)⟩,⟨Z2673,(R (R Z7351 u75 75) u89 89),Z2673,Z2673⟩,Z4736⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5857,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z2010,(R Z6784 u68 68),Z2010,Z2010⟩,⟨(R (R (R Z2970 u50 50) u57 57) u186 186),(R (R Z7688 u89 89) u98 98),(R (R (R Z2970 u50 50) u57 57) u186 186),(R (R (R Z2970 u50 50) u57 57) u186 186)⟩,Z5122⟩,⟨⟨(R u96 Z1229 96),Z6156,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2223,(R (R (R Z6922 u70 70) u75 75) u98 98),Z2223,Z2223⟩,Z3155,Z5289⟩,⟨⟨(R u21 Z1486 21),Z6428,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨(R u112 Z2377 112),(R Z7129 u98 98),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3465,Z5479⟩⟩,⟨⟨⟨Z579,Z5745,Z579,Z579⟩,⟨Z1828,(R (R Z6718 u68 68) u70 70),Z1828,Z1828⟩,⟨(R (R u54 (R (R Z2756 u50 50) u53 53) 54) u182 182),(R Z7371 u75 75),(R (R u54 (R (R Z2756 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2756 u50 50) u53 53) 54) u182 182)⟩,Z4802⟩,⟨⟨(R (R (R Z958 u17 17) u51 51) u147 147),Z5922,(R (R (R Z958 u17 17) u51 51) u147 147),(R (R (R Z958 u17 17) u51 51) u147 147)⟩,⟨(R u48 Z2048 48),(R (R Z6832 u68 68) u89 89),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2999,(R Z7737 u98 98),Z2999,Z2999⟩,Z5167⟩,⟨⟨Z1317,(R Z6236 u75 75),Z1317,Z1317⟩,⟨(R u48 Z2261 48),(R (R (R Z6982 u70 70) u89 89) u98 98),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3222,Z5337⟩,⟨⟨(R u32 Z1533 32),(R Z6520 u89 89),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2411 48),(R (R Z7181 u74 74) u75 75),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3620,Z5537⟩⟩⟩,⟨⟨⟨⟨Z159,Z5594,Z159,Z159⟩,⟨(R u96 Z1603 96),Z6572,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2478 112),(R Z7262 u74 74),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3763⟩,⟨⟨Z671,Z5782,Z671,Z671⟩,⟨(R (R Z1919 u69 69) u97 97),(R Z6746 u68 68),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨Z2833,Z7455,Z2833,Z2833⟩,Z5007⟩,⟨⟨(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),(R Z6024 u68 68),(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨(R (R Z2131 u73 73) u97 97),(R Z6860 u68 68),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨(R Z3050 u115 115),Z7776,(R Z3050 u115 115),(R Z3050 u115 115)⟩,Z5232⟩,⟨⟨(R (R Z1412 u75 75) u89 89),(R Z6309 u98 98),(R (R Z1412 u75 75) u89 89),(R (R Z1412 u75 75) u89 89)⟩,⟨Z2318,(R Z7032 u70 70),Z2318,Z2318⟩,(R u48 (R u32 Z3284 32) 48),Z5393⟩⟩,⟨⟨⟨(R Z351 u67 67),Z5673,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u96 Z1648 96),Z6608,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2628,(R Z7324 u75 75),Z2628,Z2628⟩,Z3876⟩,⟨⟨Z739,Z5832,Z739,Z739⟩,⟨(R (R Z1974 u70 70) u118 118),(R (R (R Z6768 u68 68) u75 75) u89 89),(R (R Z1974 u70 70) u118 118),(R (R Z1974 u70 70) u118 118)⟩,⟨(R u113 Z2921 113),Z7604,(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z5070⟩,⟨⟨Z1191,(R Z6096 u70 70),Z1191,Z1191⟩,⟨Z2168,(R (R Z6891 u70 70) u98 98),Z2168,Z2168⟩,Z3104,Z5260⟩,⟨⟨(R u96 Z1457 96),Z6342,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2345,(R Z7066 u75 75),Z2345,Z2345⟩,Z3433,Z5430⟩⟩,⟨⟨⟨(R (R (R Z481 u2 2) u9 9) u138 138),Z5722,(R (R (R Z481 u2 2) u9 9) u138 138),(R (R (R Z481 u2 2) u9 9) u138 138)⟩,⟨Z1765,Z6670,Z1765,Z1765⟩,⟨(R Z2677 u115 115),(R (R Z7355 u75 75) u98 98),(R Z2677 u115 115),(R Z2677 u115 115)⟩,Z4757⟩,⟨⟨(R u82 Z920 82),Z5863,(R u82 Z920 82),(R u82 Z920 82)⟩,⟨Z2019,(R Z6791 u68 68),Z2019,Z2019⟩,⟨Z2984,(R (R Z7693 u89 89) u98 98),Z2984,Z2984⟩,Z5138⟩,⟨⟨(R u96 Z1242 96),Z6164,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2236,(R (R Z6928 u70 70) u75 75),Z2236,Z2236⟩,(R u54 Z3163 54),Z5303⟩,⟨⟨(R (R Z1513 u85 85) u89 89),Z6444,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u112 Z2387 112),(R Z7134 u98 98),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3536,Z5495⟩⟩,⟨⟨⟨(R (R Z614 u74 74) u75 75),Z5749,(R (R Z614 u74 74) u75 75),(R (R Z614 u74 74) u75 75)⟩,⟨Z1838,(R (R Z6723 u68 68) u70 70),Z1838,Z1838⟩,⟨Z2795,(R Z7377 u75 75),Z2795,Z2795⟩,Z4811⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5951,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R u112 Z2064 112),(R (R Z6837 u68 68) u89 89),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3018,(R Z7741 u98 98),Z3018,Z3018⟩,Z5183⟩,⟨⟨Z1360,(R Z6258 u75 75),Z1360,Z1360⟩,⟨(R u112 Z2275 112),(R (R Z6994 u70 70) u98 98),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3229,Z5363⟩,⟨⟨(R u96 Z1549 96),(R Z6533 u98 98),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2432 112),(R Z7189 u74 74),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3688,Z5543⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z91 1) 3),Z5562,(R u3 (R u1 Z91 1) 3),(R u3 (R u1 Z91 1) 3)⟩,⟨(R u32 Z1574 32),(R Z6543 u98 98),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2437 112),(R (R Z7239 u74 74) u89 89),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3724⟩,⟨⟨Z622,Z5759,Z622,Z622⟩,⟨(R (R Z1866 u68 68) u98 98),(R (R Z6730 u68 68) u70 70),(R (R Z1866 u68 68) u98 98),(R (R Z1866 u68 68) u98 98)⟩,⟨(R (R (R Z2809 u51 51) u53 53) u183 183),(R Z7397 u75 75),(R (R (R Z2809 u51 51) u53 53) u183 183),(R (R (R Z2809 u51 51) u53 53) u183 183)⟩,Z4906⟩,⟨⟨(R Z1015 u18 18),(R Z5970 u68 68),(R Z1015 u18 18),(R Z1015 u18 18)⟩,⟨(R u112 Z2074 112),(R (R Z6842 u68 68) u98 98),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R (R (R Z3025 u51 51) u57 57) u187 187),(R Z7748 u98 98),(R (R (R Z3025 u51 51) u57 57) u187 187),(R (R (R Z3025 u51 51) u57 57) u187 187)⟩,Z5197⟩,⟨⟨Z1375,(R Z6270 u75 75),Z1375,Z1375⟩,⟨Z2302,(R (R Z7000 u70 70) u98 98),Z2302,Z2302⟩,Z3248,Z5372⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u5 5) u134 134),Z5608,(R (R (R Z270 u2 2) u5 5) u134 134),(R (R (R Z270 u2 2) u5 5) u134 134)⟩,⟨(R u96 Z1608 96),Z6580,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2483 112),(R (R Z7296 u75 75) u89 89),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3832⟩,⟨⟨Z680,Z5787,Z680,Z680⟩,⟨(R u54 Z1927 54),(R (R (R Z6753 u68 68) u74 74) u89 89),(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R Z2839 u115 115),(R (R Z7578 u89 89) u98 98),(R Z2839 u115 115),(R Z2839 u115 115)⟩,Z5059⟩,⟨⟨(R (R (R Z1145 u70 70) u85 85) u118 118),(R (R Z6036 u70 70) u74 74),(R (R (R Z1145 u70 70) u85 85) u118 118),(R (R (R Z1145 u70 70) u85 85) u118 118)⟩,⟨Z2138,(R Z6867 u68 68),Z2138,Z2138⟩,⟨Z3060,Z7800,Z3060,Z3060⟩,Z5240⟩,⟨⟨(R u32 Z1430 32),Z6316,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2328,(R Z7049 u74 74),Z2328,Z2328⟩,Z3331,Z5408⟩⟩,⟨⟨⟨Z375,Z5684,Z375,Z375⟩,⟨(R u96 Z1653 96),Z6628,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R (R (R Z2649 u50 50) u51 51) u180 180),(R Z7330 u75 75),(R (R (R Z2649 u50 50) u51 51) u180 180),(R (R (R Z2649 u50 50) u51 51) u180 180)⟩,Z3881⟩,⟨⟨(R Z773 u75 75),Z5847,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨Z1989,(R (R Z6773 u68 68) u75 75),Z1989,Z1989⟩,⟨(R u113 Z2936 113),Z7615,(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z5091⟩,⟨⟨(R u32 Z1203 32),Z6120,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2192,(R (R Z6909 u70 70) u74 74),Z2192,Z2192⟩,Z3121,Z5265⟩,⟨⟨(R u21 Z1477 21),(R Z6409 u98 98),(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨(R u48 Z2359 48),Z7081,(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3451,Z5460⟩⟩,⟨⟨⟨Z522,Z5734,Z522,Z522⟩,⟨(R (R Z1812 u97 97) u115 115),Z6700,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R u113 Z2724 113),(R (R Z7361 u75 75) u98 98),(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z4775⟩,⟨⟨(R u82 (R u66 Z925 66) 82),Z5869,(R u82 (R u66 Z925 66) 82),(R u82 (R u66 Z925 66) 82)⟩,⟨Z2027,(R Z6811 u68 68),Z2027,Z2027⟩,⟨Z2991,(R Z7702 u89 89),Z2991,Z2991⟩,Z5143⟩,⟨⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R Z6196 u74 74) u98 98),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R u48 Z2247 48),(R (R Z6936 u70 70) u98 98),(R u48 Z2247 48),(R u48 Z2247 48)⟩,(R u54 Z3176 54),Z5308⟩,⟨⟨(R (R Z1518 u85 85) u89 89),(R (R Z6496 u89 89) u98 98),(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u48 Z2403 48),Z7160,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3595,Z5505⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z5576,(R u3 (R u1 Z101 1) 3),(R u3 (R u1 Z101 1) 3)⟩,⟨(R u32 Z1578 32),(R Z6557 u98 98),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2466 48),(R (R Z7249 u74 74) u98 98),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3739⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u141 141),Z5770,(R (R (R Z644 u5 5) u9 9) u141 141),(R (R (R Z644 u5 5) u9 9) u141 141)⟩,⟨Z1873,(R (R Z6737 u68 68) u89 89),Z1873,Z1873⟩,⟨Z2817,(R Z7437 u89 89),Z2817,Z2817⟩,Z4926⟩,⟨⟨Z1022,(R Z5994 u68 68),Z1022,Z1022⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R Z6847 u68 68) u98 98),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z3035,(R Z7755 u98 98),Z3035,Z3035⟩,Z5217⟩,⟨⟨Z1383,(R Z6282 u75 75),Z1383,Z1383⟩,⟨Z2310,(R Z7008 u70 70),Z2310,Z2310⟩,Z3260,Z5376⟩⟩,⟨⟨⟨Z309,Z5643,Z309,Z309⟩,⟨(R u32 Z1636 32),Z6597,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u113 Z2507 113),(R Z7303 u75 75),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3861⟩,⟨⟨(R Z721 u70 70),Z5803,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R u54 Z1934 54),(R (R Z6757 u68 68) u74 74),(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u54 Z2853 54),(R Z7585 u89 89),(R u54 Z2853 54),(R u54 Z2853 54)⟩,Z5063⟩,⟨⟨(R u21 Z1160 21),(R (R Z6062 u70 70) u98 98),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z2142,(R Z6878 u68 68),Z2142,Z2142⟩,⟨Z3077,Z7851,Z3077,Z3077⟩,Z5245⟩,⟨⟨(R u96 Z1440 96),Z6325,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2338,(R (R Z7057 u75 75) u89 89),Z2338,Z2338⟩,Z3339,Z5413⟩⟩,⟨⟨⟨(R Z403 u70 70),Z5704,(R Z403 u70 70),(R Z403 u70 70)⟩,⟨(R u96 Z1657 96),Z6640,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2668,(R (R Z7345 u75 75) u89 89),Z2668,Z2668⟩,Z3885⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5853,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z2002,(R (R Z6778 u68 68) u75 75),Z2002,Z2002⟩,⟨Z2962,Z7627,Z2962,Z2962⟩,Z5104⟩,⟨⟨(R u32 Z1215 32),Z6142,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2209,(R (R Z6914 u70 70) u74 74),Z2209,Z2209⟩,Z3152,Z5280⟩,⟨⟨(R u21 Z1483 21),Z6424,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨(R u48 Z2364 48),(R (R Z7118 u89 89) u98 98),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3456,Z5473⟩⟩,⟨⟨⟨(R (R Z535 u9 9) u139 139),Z5742,(R (R Z535 u9 9) u139 139),(R (R Z535 u9 9) u139 139)⟩,⟨Z1818,Z6712,Z1818,Z1818⟩,⟨(R u54 Z2750 54),(R Z7366 u75 75),(R u54 Z2750 54),(R u54 Z2750 54)⟩,Z4782⟩,⟨⟨Z936,(R Z5887 u74 74),Z936,Z936⟩,⟨(R u48 Z2039 48),(R (R (R Z6829 u68 68) u89 89) u98 98),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2996,(R Z7733 u98 98),Z2996,Z2996⟩,Z5147⟩,⟨⟨Z1310,(R Z6208 u74 74),Z1310,Z1310⟩,⟨(R u48 Z2255 48),(R Z6962 u70 70),(R u48 Z2255 48),(R u48 Z2255 48)⟩,(R Z3208 u118 118),Z5318⟩,⟨⟨(R u32 Z1523 32),(R Z6508 u89 89),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2408 48),(R (R (R Z7178 u74 74) u75 75) u98 98),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3617,Z5529⟩⟩⟩,⟨⟨⟨⟨(R u3 Z146 3),Z5583,(R u3 Z146 3),(R u3 Z146 3)⟩,⟨(R u32 Z1582 32),(R Z6566 u98 98),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2474 112),(R Z7257 u74 74),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3760⟩,⟨⟨(R Z668 u69 69),Z5776,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R Z6741 u68 68),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,⟨Z2827,(R Z7444 u98 98),Z2827,Z2827⟩,Z4935⟩,⟨⟨(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149),(R Z6008 u68 68),(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149),(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149)⟩,⟨Z2115,(R Z6854 u68 68),Z2115,Z2115⟩,⟨(R Z3046 u115 115),(R Z7767 u98 98),(R Z3046 u115 115),(R Z3046 u115 115)⟩,Z5224⟩,⟨⟨(R Z1408 u89 89),Z6298,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2314,(R Z7019 u70 70),Z2314,Z2314⟩,(R u48 (R u32 Z3274 32) 48),Z5386⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z5662,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u96 Z1645 96),Z6602,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u113 Z2550 113),(R (R Z7321 u75 75) u89 89),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3873⟩,⟨⟨Z736,Z5813,Z736,Z736⟩,⟨(R (R Z1971 u98 98) u118 118),(R (R Z6763 u68 68) u74 74),(R (R Z1971 u98 98) u118 118),(R (R Z1971 u98 98) u118 118)⟩,⟨(R Z2890 u118 118),(R Z7593 u98 98),(R Z2890 u118 118),(R Z2890 u118 118)⟩,Z5067⟩,⟨⟨Z1173,(R Z6076 u70 70),Z1173,Z1173⟩,⟨Z2156,(R Z6882 u68 68),Z2156,Z2156⟩,Z3099,Z5256⟩,⟨⟨(R u96 Z1450 96),Z6336,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2342,(R Z7061 u75 75),Z2342,Z2342⟩,Z3395,Z5423⟩⟩,⟨⟨⟨Z472,Z5713,Z472,Z472⟩,⟨(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),Z6660,(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162)⟩,⟨Z2674,(R (R Z7352 u75 75) u89 89),Z2674,Z2674⟩,Z4742⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5858,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z2014,(R Z6785 u68 68),Z2014,Z2014⟩,⟨Z2978,(R (R Z7689 u89 89) u98 98),Z2978,Z2978⟩,Z5127⟩,⟨⟨(R u96 Z1232 96),Z6158,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2226,(R (R Z6923 u70 70) u75 75),Z2226,Z2226⟩,Z3156,Z5290⟩,⟨⟨Z1489,Z6433,Z1489,Z1489⟩,⟨(R u112 Z2378 112),(R Z7130 u98 98),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3510,Z5480⟩⟩,⟨⟨⟨Z588,Z5746,Z588,Z588⟩,⟨Z1831,(R (R (R Z6720 u68 68) u70 70) u89 89),Z1831,Z1831⟩,⟨(R (R u54 (R (R Z2757 u50 50) u53 53) 54) u182 182),(R Z7373 u75 75),(R (R u54 (R (R Z2757 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2757 u50 50) u53 53) 54) u182 182)⟩,Z4804⟩,⟨⟨Z967,Z5938,Z967,Z967⟩,⟨(R u48 Z2050 48),(R (R Z6833 u68 68) u89 89),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3005,(R Z7738 u98 98),Z3005,Z3005⟩,Z5173⟩,⟨⟨(R Z1333 u18 18),(R Z6244 u75 75),(R Z1333 u18 18),(R Z1333 u18 18)⟩,⟨(R u112 Z2269 112),(R (R Z6985 u70 70) u89 89),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3225,Z5353⟩,⟨⟨(R u32 Z1534 32),(R Z6524 u89 89),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2428 112),(R (R Z7182 u74 74) u75 75),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3656,Z5538⟩⟩⟩,⟨⟨⟨⟨Z261,Z5596,Z261,Z261⟩,⟨(R u96 Z1604 96),Z6573,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2479 112),(R Z7264 u74 74),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3764⟩,⟨⟨Z676,Z5783,Z676,Z676⟩,⟨(R (R Z1920 u69 69) u97 97),(R Z6747 u68 68),(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨(R Z2834 u115 115),Z7473,(R Z2834 u115 115),(R Z2834 u115 115)⟩,Z5025⟩,⟨⟨Z1095,(R Z6026 u68 68),Z1095,Z1095⟩,⟨(R (R Z2133 u73 73) u97 97),(R Z6861 u68 68),(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨Z3052,Z7778,Z3052,Z3052⟩,Z5233⟩,⟨⟨(R u32 Z1419 32),(R Z6310 u98 98),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2319,(R (R Z7037 u74 74) u75 75),Z2319,Z2319⟩,(R u112 (R u96 Z3300 96) 112),Z5394⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z5674,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u96 Z1649 96),Z6616,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2645,(R Z7325 u75 75),Z2645,Z2645⟩,Z3877⟩,⟨⟨Z740,Z5833,Z740,Z740⟩,⟨(R (R (R Z1975 u70 70) u98 98) u118 118),(R (R (R Z6769 u68 68) u75 75) u98 98),(R (R (R Z1975 u70 70) u98 98) u118 118),(R (R (R Z1975 u70 70) u98 98) u118 118)⟩,⟨(R u113 Z2924 113),Z7606,(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z5071⟩,⟨⟨Z1193,(R Z6106 u75 75),Z1193,Z1193⟩,⟨(R Z2183 u98 98),(R Z6892 u70 70),(R Z2183 u98 98),(R Z2183 u98 98)⟩,Z3105,Z5261⟩,⟨⟨Z1466,Z6344,Z1466,Z1466⟩,⟨(R u48 Z2349 48),Z7069,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3434,Z5445⟩⟩,⟨⟨⟨(R (R (R Z484 u2 2) u9 9) u138 138),Z5723,(R (R (R Z484 u2 2) u9 9) u138 138),(R (R (R Z484 u2 2) u9 9) u138 138)⟩,⟨Z1770,Z6672,Z1770,Z1770⟩,⟨(R Z2678 u115 115),(R (R Z7356 u75 75) u98 98),(R Z2678 u115 115),(R Z2678 u115 115)⟩,Z4763⟩,⟨⟨(R u82 (R u66 Z921 66) 82),Z5864,(R u82 (R u66 Z921 66) 82),(R u82 (R u66 Z921 66) 82)⟩,⟨Z2021,(R (R Z6807 u68 68) u89 89),Z2021,Z2021⟩,⟨Z2985,(R (R Z7694 u89 89) u98 98),Z2985,Z2985⟩,Z5139⟩,⟨⟨(R u96 Z1244 96),Z6166,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R Z2237 u75 75),(R (R Z6929 u70 70) u75 75),(R Z2237 u75 75),(R Z2237 u75 75)⟩,Z3165,Z5304⟩,⟨⟨(R (R Z1514 u85 85) u89 89),Z6446,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u112 Z2388 112),Z7142,(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3539,Z5496⟩⟩,⟨⟨⟨(R (R Z616 u68 68) u75 75),Z5750,(R (R Z616 u68 68) u75 75),(R (R Z616 u68 68) u75 75)⟩,⟨Z1840,(R (R Z6724 u68 68) u70 70),Z1840,Z1840⟩,⟨Z2796,(R Z7384 u75 75),Z2796,Z2796⟩,Z4854⟩,⟨⟨Z989,(R (R Z5954 u68 68) u70 70),Z989,Z989⟩,⟨(R u112 Z2065 112),(R (R Z6838 u68 68) u89 89),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R (R (R Z3020 u51 51) u57 57) u187 187),(R Z7742 u98 98),(R (R (R Z3020 u51 51) u57 57) u187 187),(R (R (R Z3020 u51 51) u57 57) u187 187)⟩,Z5184⟩,⟨⟨Z1364,(R Z6260 u75 75),Z1364,Z1364⟩,⟨(R u112 Z2279 112),(R (R Z6995 u70 70) u98 98),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3233,Z5368⟩,⟨⟨(R u96 Z1558 96),(R Z6535 u98 98),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2433 112),(R Z7193 u74 74),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3708,Z5547⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z92 1) 3),Z5563,(R u3 (R u1 Z92 1) 3),(R u3 (R u1 Z92 1) 3)⟩,⟨(R u32 Z1575 32),(R Z6544 u98 98),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2457 48),(R (R Z7241 u74 74) u89 89),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3733⟩,⟨⟨Z628,Z5764,Z628,Z628⟩,⟨(R Z1869 u68 68),(R (R Z6731 u68 68) u74 74),(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R (R (R Z2810 u51 51) u53 53) u183 183),Z7414,(R (R (R Z2810 u51 51) u53 53) u183 183),(R (R (R Z2810 u51 51) u53 53) u183 183)⟩,Z4910⟩,⟨⟨(R u82 Z1016 82),(R (R Z5986 u68 68) u89 89),(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨Z2083,(R (R Z6844 u68 68) u98 98),Z2083,Z2083⟩,⟨Z3028,(R Z7750 u98 98),Z3028,Z3028⟩,Z5203⟩,⟨⟨Z1376,(R Z6272 u75 75),Z1376,Z1376⟩,⟨Z2305,(R Z7001 u70 70),Z2305,Z2305⟩,Z3249,Z5373⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u134 134),Z5618,(R (R (R Z272 u2 2) u5 5) u134 134),(R (R (R Z272 u2 2) u5 5) u134 134)⟩,⟨(R u32 Z1628 32),Z6588,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2484 112),(R (R Z7297 u75 75) u98 98),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3858⟩,⟨⟨Z694,Z5792,Z694,Z694⟩,⟨(R u54 Z1930 54),(R (R (R Z6754 u68 68) u74 74) u98 98),(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨Z2840,(R Z7579 u89 89),Z2840,Z2840⟩,Z5060⟩,⟨⟨Z1148,(R (R Z6038 u70 70) u75 75),Z1148,Z1148⟩,⟨Z2139,(R Z6868 u68 68),Z2139,Z2139⟩,⟨Z3061,Z7813,Z3061,Z3061⟩,Z5242⟩,⟨⟨(R u32 Z1431 32),Z6318,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2332,(R Z7050 u74 74),Z2332,Z2332⟩,Z3333,Z5409⟩⟩,⟨⟨⟨Z377,Z5694,Z377,Z377⟩,⟨(R u96 Z1654 96),Z6632,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R (R (R Z2650 u50 50) u51 51) u180 180),(R Z7331 u75 75),(R (R (R Z2650 u50 50) u51 51) u180 180),(R (R (R Z2650 u50 50) u51 51) u180 180)⟩,Z3882⟩,⟨⟨(R Z775 u75 75),Z5848,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨Z1990,(R (R Z6775 u68 68) u75 75),Z1990,Z1990⟩,⟨Z2946,Z7619,Z2946,Z2946⟩,Z5097⟩,⟨⟨(R u32 Z1209 32),(R Z6126 u89 89),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2203,(R (R Z6910 u70 70) u74 74),Z2203,Z2203⟩,(R (R (R Z3130 u53 53) u57 57) u189 189),Z5266⟩,⟨⟨(R u21 Z1480 21),(R Z6412 u98 98),(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨(R u48 Z2360 48),(R Z7096 u89 89),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3452,Z5462⟩⟩,⟨⟨⟨(R u3 Z530 3),Z5738,(R u3 Z530 3),(R u3 Z530 3)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),Z6704,(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨(R (R Z2731 u85 85) u118 118),(R Z7362 u75 75),(R (R Z2731 u85 85) u118 118),(R (R Z2731 u85 85) u118 118)⟩,Z4779⟩,⟨⟨(R u82 (R u66 Z926 66) 82),Z5870,(R u82 (R u66 Z926 66) 82),(R u82 (R u66 Z926 66) 82)⟩,⟨Z2028,(R Z6815 u68 68),Z2028,Z2028⟩,⟨Z2993,(R Z7704 u89 89),Z2993,Z2993⟩,Z5144⟩,⟨⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R Z6197 u74 74),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R u48 Z2249 48),(R Z6945 u70 70),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3181,Z5309⟩,⟨⟨(R u32 Z1520 32),(R Z6498 u89 89),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2404 48),Z7168,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3614,Z5506⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z102 1) 3),Z5577,(R u3 (R u1 Z102 1) 3),(R u3 (R u1 Z102 1) 3)⟩,⟨(R u32 Z1579 32),(R Z6560 u98 98),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2467 48),(R (R Z7253 u74 74) u98 98),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3741⟩,⟨⟨Z654,Z5771,Z654,Z654⟩,⟨(R (R (R Z1892 u33 33) u53 53) u165 165),(R (R Z6738 u68 68) u98 98),(R (R (R Z1892 u33 33) u53 53) u165 165),(R (R (R Z1892 u33 33) u53 53) u165 165)⟩,⟨Z2821,(R Z7438 u89 89),Z2821,Z2821⟩,Z4932⟩,⟨⟨Z1024,(R Z5996 u68 68),Z1024,Z1024⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R Z6848 u68 68),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z3037,(R Z7758 u98 98),Z3037,Z3037⟩,Z5220⟩,⟨⟨Z1395,(R Z6288 u75 75),Z1395,Z1395⟩,⟨Z2311,(R Z7009 u70 70),Z2311,Z2311⟩,Z3261,Z5377⟩⟩,⟨⟨⟨Z310,Z5649,Z310,Z310⟩,⟨(R u32 Z1642 32),Z6598,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u113 Z2508 113),(R Z7304 u75 75),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3862⟩,⟨⟨(R (R Z723 u70 70) u74 74),Z5807,(R (R Z723 u70 70) u74 74),(R (R Z723 u70 70) u74 74)⟩,⟨(R u54 Z1936 54),(R (R Z6758 u68 68) u74 74),(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨(R u54 Z2856 54),(R Z7588 u98 98),(R u54 Z2856 54),(R u54 Z2856 54)⟩,Z5064⟩,⟨⟨(R u21 Z1161 21),(R (R Z6064 u70 70) u98 98),(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨Z2144,(R Z6879 u68 68),Z2144,Z2144⟩,Z3078,Z5247⟩,⟨⟨(R u96 Z1444 96),Z6326,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2339,(R (R Z7058 u75 75) u98 98),Z2339,Z2339⟩,Z3341,Z5414⟩⟩,⟨⟨⟨(R Z404 u68 68),Z5705,(R Z404 u68 68),(R Z404 u68 68)⟩,⟨(R u96 Z1658 96),Z6644,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2671,(R (R Z7346 u75 75) u89 89),Z2671,Z2671⟩,Z3886⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5855,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z2004,(R Z6780 u68 68),Z2004,Z2004⟩,⟨Z2965,Z7631,Z2965,Z2965⟩,Z5110⟩,⟨⟨(R u32 Z1218 32),Z6144,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2212,(R (R Z6917 u70 70) u75 75),Z2212,Z2212⟩,Z3153,Z5281⟩,⟨⟨(R u21 Z1484 21),Z6425,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨(R u112 Z2375 112),(R Z7126 u89 89),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3458,Z5477⟩⟩,⟨⟨⟨Z567,Z5743,Z567,Z567⟩,⟨Z1821,(R (R (R Z6714 u68 68) u70 70) u74 74),Z1821,Z1821⟩,⟨(R u54 Z2754 54),(R Z7367 u75 75),(R u54 Z2754 54),(R u54 Z2754 54)⟩,Z4783⟩,⟨⟨Z941,Z5895,Z941,Z941⟩,⟨(R u48 Z2041 48),(R (R Z6830 u68 68) u89 89),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2997,(R Z7734 u98 98),Z2997,Z2997⟩,Z5152⟩,⟨⟨Z1311,(R Z6218 u74 74),Z1311,Z1311⟩,⟨(R u48 Z2259 48),(R Z6964 u70 70),(R u48 Z2259 48),(R u48 Z2259 48)⟩,(R Z3210 u118 118),Z5330⟩,⟨⟨(R u32 Z1531 32),(R Z6509 u89 89),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2409 48),(R (R Z7179 u74 74) u75 75),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3618,Z5530⟩⟩⟩,⟨⟨⟨⟨(R u3 Z150 3),Z5585,(R u3 Z150 3),(R u3 Z150 3)⟩,⟨(R u96 Z1601 96),(R Z6567 u98 98),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2475 112),(R Z7258 u74 74),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3761⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z5779,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨Z1899,(R Z6742 u68 68),Z1899,Z1899⟩,⟨Z2828,(R Z7447 u98 98),Z2828,Z2828⟩,Z4955⟩,⟨⟨(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),(R Z6016 u68 68),(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨Z2121,(R Z6855 u68 68),Z2121,Z2121⟩,⟨(R Z3047 u115 115),(R Z7768 u98 98),(R Z3047 u115 115),(R Z3047 u115 115)⟩,Z5230⟩,⟨⟨(R (R Z1409 u75 75) u89 89),(R Z6306 u89 89),(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨Z2315,(R Z7023 u70 70),Z2315,Z2315⟩,(R u48 (R u32 Z3280 32) 48),Z5387⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z5668,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u96 Z1646 96),Z6604,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u113 (R u82 Z2552 82) 113),(R (R Z7322 u75 75) u98 98),(R u113 (R u82 Z2552 82) 113),(R u113 (R u82 Z2552 82) 113)⟩,Z3874⟩,⟨⟨Z737,Z5814,Z737,Z737⟩,⟨(R (R Z1972 u70 70) u98 98),(R (R Z6764 u68 68) u75 75),(R (R Z1972 u70 70) u98 98),(R (R Z1972 u70 70) u98 98)⟩,⟨Z2891,Z7598,Z2891,Z2891⟩,Z5068⟩,⟨⟨Z1180,(R Z6088 u70 70),Z1180,Z1180⟩,⟨Z2159,(R (R Z6884 u70 70) u74 74),Z2159,Z2159⟩,Z3101,Z5258⟩,⟨⟨(R u96 Z1452 96),Z6338,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2343,(R Z7062 u75 75),Z2343,Z2343⟩,Z3397,Z5427⟩⟩,⟨⟨⟨Z475,Z5720,Z475,Z475⟩,⟨(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),Z6664,(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R Z2675 u115 115),(R (R Z7353 u75 75) u98 98),(R Z2675 u115 115),(R Z2675 u115 115)⟩,Z4751⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5859,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z2015,(R Z6786 u68 68),Z2015,Z2015⟩,⟨Z2979,(R (R Z7690 u89 89) u98 98),Z2979,Z2979⟩,Z5129⟩,⟨⟨(R u96 Z1235 96),Z6160,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2229,(R (R Z6924 u70 70) u75 75),Z2229,Z2229⟩,Z3157,Z5293⟩,⟨⟨Z1502,Z6436,Z1502,Z1502⟩,⟨(R u112 Z2385 112),(R Z7131 u98 98),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3512,Z5484⟩⟩,⟨⟨⟨Z590,Z5747,Z590,Z590⟩,⟨Z1833,(R (R (R Z6721 u68 68) u70 70) u98 98),Z1833,Z1833⟩,⟨(R (R u54 (R (R Z2759 u50 50) u53 53) 54) u182 182),(R Z7374 u75 75),(R (R u54 (R (R Z2759 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2759 u50 50) u53 53) 54) u182 182)⟩,Z4806⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5942,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R u112 Z2058 112),(R (R Z6835 u68 68) u89 89),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3006,(R Z7739 u98 98),Z3006,Z3006⟩,Z5178⟩,⟨⟨(R u82 Z1351 82),(R (R Z6252 u75 75) u89 89),(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨(R u112 Z2273 112),(R (R Z6991 u70 70) u89 89),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3226,Z5359⟩,⟨⟨(R u32 Z1535 32),(R Z6528 u89 89),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2429 112),(R (R Z7185 u74 74) u75 75),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3680,Z5540⟩⟩⟩,⟨⟨⟨⟨Z262,Z5603,Z262,Z262⟩,⟨(R u96 Z1605 96),Z6574,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2480 112),(R Z7266 u74 74),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3829⟩,⟨⟨Z677,Z5784,Z677,Z677⟩,⟨(R (R Z1922 u69 69) u97 97),(R (R (R Z6748 u68 68) u74 74) u75 75),(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨(R Z2835 u115 115),Z7484,(R Z2835 u115 115),(R Z2835 u115 115)⟩,Z5053⟩,⟨⟨(R u54 (R u21 Z1099 21) 54),(R Z6028 u68 68),(R u54 (R u21 Z1099 21) 54),(R u54 (R u21 Z1099 21) 54)⟩,⟨(R (R Z2134 u73 73) u97 97),(R Z6862 u68 68),(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨Z3054,Z7779,Z3054,Z3054⟩,Z5234⟩,⟨⟨(R u32 Z1420 32),(R Z6311 u98 98),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2320,(R Z7045 u74 74),Z2320,Z2320⟩,(R u112 (R u96 Z3306 96) 112),Z5401⟩⟩,⟨⟨⟨Z353,Z5676,Z353,Z353⟩,⟨(R u96 Z1650 96),Z6620,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2646,(R Z7326 u75 75),Z2646,Z2646⟩,Z3878⟩,⟨⟨Z748,Z5834,Z748,Z748⟩,⟨(R (R (R Z1976 u70 70) u98 98) u118 118),(R (R Z6770 u68 68) u75 75),(R (R (R Z1976 u70 70) u98 98) u118 118),(R (R (R Z1976 u70 70) u98 98) u118 118)⟩,⟨(R u113 Z2927 113),Z7611,(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z5072⟩,⟨⟨(R Z1195 u85 85),(R Z6108 u75 75),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R (R Z2184 u74 74) u98 98),(R Z6894 u70 70),(R (R Z2184 u74 74) u98 98),(R (R Z2184 u74 74) u98 98)⟩,Z3108,Z5262⟩,⟨⟨(R u21 Z1471 21),Z6346,(R u21 Z1471 21),(R u21 Z1471 21)⟩,⟨(R u48 Z2350 48),(R Z7071 u89 89),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3436,Z5455⟩⟩,⟨⟨⟨(R u3 Z517 3),Z5727,(R u3 Z517 3),(R u3 Z517 3)⟩,⟨(R u3 Z1774 3),Z6692,(R u3 Z1774 3),(R u3 Z1774 3)⟩,⟨(R Z2679 u115 115),(R (R Z7358 u75 75) u98 98),(R Z2679 u115 115),(R Z2679 u115 115)⟩,Z4769⟩,⟨⟨(R u82 Z922 82),Z5865,(R u82 Z922 82),(R u82 Z922 82)⟩,⟨Z2022,(R (R Z6808 u68 68) u98 98),Z2022,Z2022⟩,⟨Z2988,(R (R Z7696 u89 89) u98 98),Z2988,Z2988⟩,Z5140⟩,⟨⟨(R u96 Z1245 96),Z6168,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R Z2238 u75 75),(R (R Z6930 u70 70) u75 75),(R Z2238 u75 75),(R Z2238 u75 75)⟩,(R u54 Z3166 54),Z5305⟩,⟨⟨(R Z1515 u89 89),Z6448,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u112 Z2389 112),Z7152,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3566,Z5499⟩⟩,⟨⟨⟨(R (R Z617 u68 68) u74 74),Z5751,(R (R Z617 u68 68) u74 74),(R (R Z617 u68 68) u74 74)⟩,⟨Z1850,(R (R Z6725 u68 68) u70 70),Z1850,Z1850⟩,⟨Z2797,(R Z7393 u75 75),Z2797,Z2797⟩,Z4899⟩,⟨⟨Z999,(R (R Z5956 u68 68) u70 70),Z999,Z999⟩,⟨(R u112 Z2067 112),(R (R Z6839 u68 68) u98 98),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R (R (R Z3021 u51 51) u57 57) u187 187),(R Z7744 u98 98),(R (R (R Z3021 u51 51) u57 57) u187 187),(R (R (R Z3021 u51 51) u57 57) u187 187)⟩,Z5185⟩,⟨⟨Z1370,(R Z6262 u75 75),Z1370,Z1370⟩,⟨(R u112 Z2285 112),(R (R Z6997 u70 70) u98 98),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3234,Z5369⟩,⟨⟨(R u96 Z1561 96),(R Z6536 u98 98),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2434 112),(R Z7218 u74 74),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3710,Z5548⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21476 ok21476)
