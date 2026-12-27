import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s38149 : Store4 := (node (node (node (node (node (node (lf 141841429446666) (lf 3539287) (lf 1108019656671526932) (lf 141841429446666)) (node (lf 89464347826477860678582280) (lf 138549404860502) (lf 135256305746036) (lf 89464347826477860678582280)) (node (lf 99740291233317385788735498) (lf 9298140900131284402234) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 139654017433774) (lf 129751499767816) (lf 139654017433774) (lf 139654017433774))) (node (node (lf 43432789811215) (lf 3539327) (lf 9076870023447705403414) (lf 43432789811215)) (node (lf 16174686353) (lf 9298077831044803428376) (lf 16174686353) (lf 16174686353)) (node (lf 7583965257) (lf 17248124940) (lf 7583965257) (lf 7583965257)) (node (lf 136905775554777) (lf 135249326424076) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 86871620378770) (lf 837759151492251678) (lf 91267652698148) (lf 86871620378770)) (node (lf 1531963) (lf 6862972508620426952734) (lf 1531963) (lf 1531963)) (node (lf 6241869909) (lf 11140382753) (lf 6241869909) (lf 6241869909)) (node (lf 3252619) (lf 747675610448707598) (lf 3252619) (lf 3252619))) (node (node (lf 34636696870935) (lf 98966985949236) (lf 91266444984358) (lf 34636696870935)) (node (lf 1056825) (lf 9371846803936382615596) (lf 1056825) (lf 1056825)) (node (lf 1876131) (lf 630578721601978376) (lf 1876131) (lf 1876131)) (node (lf 3309861) (lf 84665750994964) (lf 3309861) (lf 3309861)))) (node (node (node (lf 92918464454789) (lf 3178857) (lf 10066624534) (lf 92918464454789)) (node (lf 90673421238059478307602444) (lf 7379382255796850196496) (lf 111057654333490) (lf 90673421238059478307602444)) (node (lf 114912724082829) (lf 9298239989218691383372) (lf 114912724082829) (lf 114912724082829)) (node (lf 2023667) (lf 1107960283043233800) (lf 2023667) (lf 2023667))) (node (node (lf 927837191354318991) (lf 981874338628845584) (lf 747682205102555162) (lf 927837191354318991)) (node (lf 134153036562613) (lf 9150296715071022415900) (lf 134153036562613) (lf 134153036562613)) (node (lf 16242131156) (lf 1062927584633036814) (lf 16242131156) (lf 16242131156)) (node (lf 67627146502203) (lf 693632409685622798) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 972878685320454294) (lf 810740302842593320) (lf 130849266090020) (lf 972878685320454294)) (node (lf 4094124077) (lf 7822257243650597011486) (lf 4094124077) (lf 4094124077)) (node (lf 14832803997) (lf 13557309514) (lf 14832803997) (lf 14832803997)) (node (lf 3293449) (lf 78069889384462) (lf 3293449) (lf 3293449))) (node (node (lf 122608365592731) (lf 1135007172595253302) (lf 9003083055948826001446) (lf 122608365592731)) (node (lf 2105521) (lf 8855337970971087274030) (lf 2105521) (lf 2105521)) (node (lf 7449960523) (lf 74769206771720) (lf 7449960523) (lf 7449960523)) (node (lf 3457327) (lf 129749620129812) (lf 3457327) (lf 3457327)))) (node (node (node (lf 5033287691) (lf 3539313) (lf 10066739222) (lf 5033287691)) (node (lf 131403519221927) (lf 8855355968876922372112) (lf 134148204068932) (lf 131403519221927)) (node (lf 100948774286038799349235726) (lf 9372063002007264231514) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 136905641074869) (lf 9003083039456151584776) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 114910844559503) (lf 927831143637172248) (lf 891797393312727066) (lf 114910844559503)) (node (lf 135802102669479) (lf 8043591149838238384156) (lf 135802102669479) (lf 135802102669479)) (node (lf 103367511432038939215052822) (lf 10805526548) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 139104664395965) (lf 82472901722126) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 10404369013426366930954) (lf 819749701120606252) (lf 1098989367538040868) (lf 10404369013426366930954)) (node (lf 12684992669) (lf 9372026940224896368670) (lf 12684992669) (lf 12684992669)) (node (lf 14967070927) (lf 2105466) (lf 14967070927) (lf 14967070927)) (node (lf 3195157) (lf 9002902898769591320590) (lf 3195157) (lf 3195157))) (node (node (lf 1319065) (lf 1116994973108994106) (lf 13556596804) (lf 1319065)) (node (lf 13826064583) (lf 954862082821095476) (lf 13826064583) (lf 13826064583)) (node (lf 132507057823949) (lf 7305586267904576503816) (lf 132507057823949) (lf 132507057823949)) (node (lf 3547567) (lf 13288128532) (lf 3547567) (lf 3547567)))) (node (node (node (lf 95118293082253) (lf 3244411) (lf 1107967979624480790) (lf 95118293082253)) (node (lf 7583703087) (lf 6862963498122637312024) (lf 9076897071433748742214) (lf 7583703087)) (node (lf 131405532684431) (lf 10805641224) (lf 131405532684431) (lf 131405532684431)) (node (lf 1684415537923153974) (lf 9395535884) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 1243039678521868309) (lf 837755297094647836) (lf 909811795312066586) (lf 1243039678521868309)) (node (lf 3825639465) (lf 8043699236229295472668) (lf 3825639465) (lf 3825639465)) (node (lf 16711884953) (lf 17248239642) (lf 16711884953) (lf 16711884953)) (node (lf 1153061708313116862) (lf 9002704740385986658318) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 15944730714125) (lf 918829992434565166) (lf 111061815083046) (lf 15944730714125)) (node (lf 12819325103) (lf 9298059825442386935848) (lf 12819325103) (lf 12819325103)) (node (lf 1827025) (lf 141300801011786) (lf 1827025) (lf 1827025)) (node (lf 3244315) (lf 1071934784827932686) (lf 3244315) (lf 3244315))) (node (node (lf 1324087979945549858) (lf 1080976068271767587) (lf 130855440597066) (lf 1324087979945549858)) (node (lf 118761216090310) (lf 9372062982216054931510) (lf 118761216090310) (lf 118761216090310)) (node (lf 69826572574799) (lf 1107960283042971656) (lf 69826572574799) (lf 69826572574799)) (node (lf 3162443) (lf 6979878932) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 10872832132) (lf 3408225) (lf 6125012669280108625942) (lf 10872832132)) (node (lf 101166882300070) (lf 1117024659922944112) (lf 111055641018418) (lf 101166882300070)) (node (lf 14631420107) (lf 9372062984415078187066) (lf 14631420107) (lf 14631420107)) (node (lf 111225898279995991730552880) (lf 9127804936) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 43433863536651) (lf 734173610343907344) (lf 10335059994) (lf 43433863536651)) (node (lf 1378133375302656034) (lf 6346391615862070296604) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 14027448521) (lf 1157554856002420748) (lf 14027448521) (lf 14027448521)) (node (lf 1153058410315284696) (lf 1062926485121548300) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 1253401) (lf 927831144039825438) (lf 13556596772) (lf 1253401)) (node (lf 67624193450035) (lf 7379508364282998194206) (lf 67624193450035) (lf 67624193450035)) (node (lf 6241820749) (lf 141298385092646) (lf 6241820749) (lf 6241820749)) (node (lf 3318163) (lf 9076545759876487626766) (lf 3318163) (lf 3318163))) (node (node (lf 52231030431771) (lf 1116991674574110772) (lf 891803992664358950) (lf 52231030431771)) (node (lf 1564857) (lf 9298077842039919706156) (lf 1564857) (lf 1564857)) (node (lf 16376496357) (lf 639585916293333000) (lf 16376496357) (lf 16376496357)) (node (lf 3227943) (lf 84669374873620) (lf 3227943) (lf 3227943)))) (node (node (node (lf 92919001391241) (lf 3178861) (lf 82470351699990) (lf 92919001391241)) (node (lf 129754989985965) (lf 8043483056850111528976) (lf 129749620686898) (lf 129754989985965)) (node (lf 130306155323533) (lf 9298239990318203011150) (lf 130306155323533) (lf 130306155323533)) (node (lf 66528305913909) (lf 8781541966586139164680) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 44531361898509) (lf 734172511369134104) (lf 9076545766473557393434) (lf 44531361898509)) (node (lf 1499191) (lf 7379454319987958022172) (lf 1499191) (lf 1499191)) (node (lf 16242131090) (lf 141297310679060) (lf 16242131090) (lf 16242131090)) (node (lf 13946306040904549089338) (lf 78068681179150) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 17044376608779) (lf 918826693899681832) (lf 111055641018404) (lf 17044376608779)) (node (lf 4094074909) (lf 9150422816960100646942) (lf 4094074909) (lf 4094074909)) (node (lf 9298154428528259072156) (lf 2105448) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3293453) (lf 1062927584633176078) (lf 3293453) (lf 3293453))) (node (node (lf 7010483411371519295630) (lf 900822190994817082) (lf 1098969576731738150) (lf 7010483411371519295630)) (node (lf 581699) (lf 819754093999734836) (lf 581699) (lf 581699)) (node (lf 68726792478797) (lf 74771354255368) (lf 68726792478797) (lf 68726792478797)) (node (lf 3309875) (lf 11140382740) (lf 3309875) (lf 3309875)))) (node (node (node (lf 42334217674763) (lf 3342709) (lf 10067181590) (lf 42334217674763)) (node (lf 131403384938639) (lf 5829873772398985314328) (lf 1108015258624950340) (lf 131403384938639)) (node (lf 131405666967755) (lf 9372081028500401651824) (lf 131405666967755) (lf 131405666967755)) (node (lf 9298276040563618513108) (lf 7453124193896525578252) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 7674566190327676371080) (lf 1116982327987077144) (lf 1098962979258777626) (lf 7674566190327676371080)) (node (lf 135802505322647) (lf 9371765730346996776988) (lf 135802505322647) (lf 135802505322647)) (node (lf 8120901719) (lf 10805755926) (lf 8120901719) (lf 8120901719)) (node (lf 1153060608667254972) (lf 7453160223793056235534) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 120407194837147) (lf 918828887084392492) (lf 134148204068900) (lf 120407194837147)) (node (lf 1564735) (lf 6862999535715749363752) (lf 1564735) (lf 1564735)) (node (lf 14966972575) (lf 141303619682354) (lf 14966972575) (lf 14966972575)) (node (lf 3211543) (lf 8781559984283183562766) (lf 3211543) (lf 3211543))) (node (node (lf 319523) (lf 1144016570873266234) (lf 16375513156) (lf 319523)) (node (lf 1646665) (lf 1144013269855027252) (lf 1646665) (lf 1646665)) (node (lf 132507057627309) (lf 84671522357256) (lf 132507057627309) (lf 132507057627309)) (node (lf 3260741) (lf 15972810772) (lf 3260741) (lf 3260741)))) (node (node (node (lf 112711552835717) (lf 3375485) (lf 82470351962134) (lf 112711552835717)) (node (lf 3288670225) (lf 6862999526919656341528) (lf 1098989367941038154) (lf 3288670225)) (node (lf 8781587041621250719886) (lf 141296371531784) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 140204444672183) (lf 91268860657676) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 30238650343447) (lf 954852741669879836) (lf 1107970178648178714) (lf 30238650343447)) (node (lf 8120639529) (lf 8855419025868775440412) (lf 8120639529) (lf 8120639529)) (node (lf 67626341195803) (lf 141298384551972) (lf 67626341195803) (lf 67626341195803)) (node (lf 1056893) (lf 78069889269774) (lf 1056893) (lf 1056893))) (node (node (lf 51129237069837) (lf 1080959579020197934) (lf 134151559610406) (lf 51129237069837)) (node (lf 12819292319) (lf 9372026945722454507560) (lf 12819292319) (lf 12819292319)) (node (lf 1810641) (lf 141303082745960) (lf 1810641) (lf 1810641)) (node (lf 3440925) (lf 82465788182548) (lf 3440925) (lf 3440925))) (node (node (lf 95668787273890) (lf 1135019264605519939) (lf 15838576744) (lf 95668787273890)) (node (lf 972891882211819656) (lf 9150485882748046737466) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 13503584177088541573198) (lf 7305658325498614562824) (lf 13503584177088541573198) (lf 13503584177088541573198)) (node (lf 3391821) (lf 1062958370958917652) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 22541666230281) (lf 3514795) (lf 7305604289999667413014) (lf 22541666230281)) (node (lf 101166882300040) (lf 1144046255204073539) (lf 134148203774002) (lf 101166882300040)) (node (lf 42336231399437) (lf 8855365006862502707272) (lf 42336231399437) (lf 42336231399437)) (node (lf 132507191877809) (lf 74773770420232) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 9961593105864873598986) (lf 810737552788455440) (lf 909811792090529818) (lf 9961593105864873598986)) (node (lf 33538661834773) (lf 6862900449926877265948) (lf 33538661834773) (lf 33538661834773)) (node (lf 16174948557) (lf 9529729038) (lf 16174948557) (lf 16174948557)) (node (lf 1153058410180837560) (lf 1071933684510654476) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 84628054252200188107210760) (lf 981871586225709086) (lf 16375513124) (lf 84628054252200188107210760)) (node (lf 104466222637210) (lf 8043591150937750011934) (lf 104466222637210) (lf 104466222637210)) (node (lf 6241755165) (lf 2105394) (lf 6241755165) (lf 6241755165)) (node (lf 3449251) (lf 108861181181966) (lf 3449251) (lf 3449251))) (node (node (lf 86441664369572614550798358) (lf 837769597188259894) (lf 8781559997477323096102) (lf 86441664369572614550798358)) (node (lf 1548473) (lf 9372026947921477763116) (lf 1548473) (lf 1548473)) (node (lf 66527500509225) (lf 639585920856735752) (lf 66527500509225) (lf 66527500509225)) (node (lf 3424553) (lf 84670582833172) (lf 3424553) (lf 3424553)))) (node (node (node (lf 756688309946753156) (lf 3244399) (lf 82471559659542) (lf 756688309946753156)) (node (lf 1062952877965025420) (lf 8043492064049366286352) (lf 1099008059235991602) (lf 1062952877965025420)) (node (lf 8707854109071898132620) (lf 9372081013107238862932) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1675405039931916340) (lf 8781559980984648679432) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 82209907356971112272592904) (lf 783715955561054232) (lf 111061009776666) (lf 82209907356971112272592904)) (node (lf 65424633258023) (lf 9297933718055750565916) (lf 65424633258023) (lf 65424633258023)) (node (lf 16443449557) (lf 1056788) (lf 16443449557) (lf 16443449557)) (node (lf 68727732084797) (lf 78072305057806) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 50031738724379) (lf 981877088682983464) (lf 134148203773988) (lf 50031738724379)) (node (lf 8389107741) (lf 8043699237328807100446) (lf 8389107741) (lf 8389107741)) (node (lf 8523604059) (lf 17248927854) (lf 8523604059) (lf 8523604059)) (node (lf 3293455) (lf 78073513263118) (lf 3293455) (lf 3293455))) (node (node (lf 8191210140627843072142) (lf 954865386523361338) (lf 13556596786) (lf 8191210140627843072142)) (node (lf 1459208065542299714) (lf 7600896326860307644468) (lf 1459208065542299714) (lf 1459208065542299714)) (node (lf 68727060930605) (lf 1071931485487005704) (lf 68727060930605) (lf 68727060930605)) (node (lf 3359035) (lf 909818389160312852) (lf 3359035) (lf 3359035)))) (node (node (node (lf 42334217805837) (lf 3408249) (lf 135249997512726) (lf 42334217805837)) (node (lf 1071953480082833550) (lf 8043483061248158040088) (lf 1108019656671526980) (lf 1071953480082833550)) (node (lf 131405666967695) (lf 10805583994) (lf 131405666967695) (lf 131405666967695)) (node (lf 9298262528114529304756) (lf 9395404812) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 10403111059) (lf 1143997876692082712) (lf 1062934181703090202) (lf 10403111059)) (node (lf 1107989974287310998) (lf 7822257242551085383708) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 8120901705) (lf 88520753217558) (lf 8120901705) (lf 8120901705)) (node (lf 115457138711704186634616894) (lf 9076473702282449567758) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 120407194820755) (lf 1080958476085649452) (lf 1099008059235991588) (lf 120407194820755)) (node (lf 8523341883) (lf 7527109343968265453608) (lf 8523341883) (lf 8523341883)) (node (lf 778321) (lf 17247830084) (lf 778321) (lf 778321)) (node (lf 3375385) (lf 1071934784022577166) (lf 3375385) (lf 3375385))) (node (node (lf 10773132750418941878306) (lf 981894680869027912) (lf 13288407110) (lf 10773132750418941878306)) (node (lf 40136939708425) (lf 8043618185729653817398) (lf 40136939708425) (lf 40136939708425)) (node (lf 1135039063399366860) (lf 9127100424) (lf 1135039063399366860) (lf 1135039063399366860)) (node (lf 3211591) (lf 4563812372) (lf 3211591) (lf 3211591)))) (node (node (node (lf 918828891648401540) (lf 3473789) (lf 82471559921686) (lf 918828891648401540)) (node (lf 11879702697) (lf 810731501582188568) (lf 130850071887976) (lf 11879702697)) (node (lf 1712209) (lf 1157559253780561928) (lf 1712209) (lf 1712209)) (node (lf 136356019716278) (lf 9395650572) (lf 136356019716278) (lf 136356019716278))) (node (node (lf 1252030385236410391) (lf 1134996726765027356) (lf 1107970178916728858) (lf 1252030385236410391)) (node (lf 12416639129) (lf 9372026939125384740892) (lf 12416639129) (lf 12416639129)) (node (lf 14832853147) (lf 17247387684) (lf 14832853147) (lf 14832853147)) (node (lf 2105597) (lf 1071934784022020110) (lf 2105597) (lf 2105597))) (node (node (lf 103914386186381) (lf 1144009973803499566) (lf 909818389160411174) (lf 103914386186381)) (node (lf 17114325151) (lf 9371765739143089799212) (lf 17114325151) (lf 17114325151)) (node (lf 2105561) (lf 1157560360003092588) (lf 2105561) (lf 2105561)) (node (lf 3408159) (lf 82467935666196) (lf 3408159) (lf 3408159))) (node (node (lf 26940786663461) (lf 1135020366734786638) (lf 999528) (lf 26940786663461)) (node (lf 58829174317131) (lf 8855355991966666555450) (lf 58829174317131) (lf 58829174317131)) (node (lf 140203907735759) (lf 8781397851398063046664) (lf 140203907735759) (lf 140203907735759)) (node (lf 3359055) (lf 1107996566926999572) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1188989885655154697) (lf 3228003) (lf 9002704744784033169430) (lf 1188989885655154697)) (node (lf 33538124849165) (lf 1144050655733727352) (lf 108858631045170) (lf 33538124849165)) (node (lf 59928551661581) (lf 9372081006510169096264) (lf 59928551661581) (lf 59928551661581)) (node (lf 1153054011731607728) (lf 1107960283043086344) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 113811198828687) (lf 918823943845543952) (lf 1098962979258662938) (lf 113811198828687)) (node (lf 64325524299813) (lf 7822131141761518780444) (lf 64325524299813) (lf 64325524299813)) (node (lf 16174948497) (lf 88520216051726) (lf 16174948497) (lf 16174948497)) (node (lf 68727732002875) (lf 9003074034455920082956) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 119309428007063) (lf 1134993975838007326) (lf 108856349179940) (lf 119309428007063)) (node (lf 12617998490) (lf 9371765731446508404766) (lf 12617998490) (lf 12617998490)) (node (lf 16980353243) (lf 13288128545) (lf 16980353243) (lf 16980353243)) (node (lf 3383707) (lf 130851414065166) (lf 3383707) (lf 3383707))) (node (node (lf 105014032031895) (lf 954863187500105782) (lf 1071947978162110502) (lf 105014032031895)) (node (lf 1515697) (lf 8043618181331607306286) (lf 1515697) (lf 1515697)) (node (lf 7449976939) (lf 9076437670186895654920) (lf 7449976939) (lf 7449976939)) (node (lf 3457325) (lf 4563697684) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1006739467) (lf 3408241) (lf 747680008495218710) (lf 1006739467)) (node (lf 61027123585063) (lf 9371720687753653223440) (lf 135248118464562) (lf 61027123585063)) (node (lf 43435743043599) (lf 1144046255204073558) (lf 43435743043599) (lf 43435743043599)) (node (lf 139104933028069) (lf 1098953083654569992) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 79724190736521) (lf 837753098071392280) (lf 134150754304026) (lf 79724190736521)) (node (lf 93694038668630720082395158) (lf 8043564128240474112028) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 65427317907527) (lf 111061479538708) (lf 65427317907527) (lf 65427317907527)) (node (lf 114852675792889672658288700) (lf 1107963581577723918) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 50031738707979) (lf 1144006672784883747) (lf 1062958370958917668) (lf 50031738707979)) (node (lf 16980091067) (lf 9150566932148176764958) (lf 16980091067) (lf 16980091067)) (node (lf 6376054815) (lf 17248993398) (lf 6376054815) (lf 6376054815)) (node (lf 3457297) (lf 78073513410574) (lf 3457297) (lf 3457297))) (node (node (lf 270361) (lf 981886984287633466) (lf 16375513138) (lf 270361)) (node (lf 47834058006599) (lf 900818887292551220) (lf 47834058006599) (lf 47834058006599)) (node (lf 13429788193594314407980) (lf 6124994647185017716744) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3440961) (lf 1098969576328445972) (lf 3440961) (lf 3440961)))) (node (node (node (lf 9887797121271134789642) (lf 3506553) (lf 82470351814678) (lf 9887797121271134789642)) (node (lf 1450033) (lf 8043492068447412797464) (lf 9076707920249398837318) (lf 1450033)) (node (lf 131406606491851) (lf 88519813136392) (lf 131406606491851) (lf 131406606491851)) (node (lf 69827109511223) (lf 9076473701182937939980) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 46731190542357) (lf 774708756574732316) (lf 891797395594592282) (lf 46731190542357)) (node (lf 3825655861) (lf 9150422815860589019164) (lf 3825655861) (lf 3825655861)) (node (lf 16711885013) (lf 88520753365014) (lf 16711885013) (lf 16711885013)) (node (lf 140204310388927) (lf 84671925010446) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 981886983952629915) (lf 819750800632234030) (lf 135248118464548) (lf 981886983952629915)) (node (lf 4228243487) (lf 9297996775047603634216) (lf 4228243487) (lf 4228243487)) (node (lf 1056849) (lf 10805526596) (lf 1056849) (lf 1056849)) (node (lf 3490073) (lf 9076861011850404134926) (lf 3490073) (lf 3490073))) (node (node (lf 1368103) (lf 1144024267454660680) (lf 135253218738246) (lf 1368103)) (node (lf 99135754527527676485877768) (lf 9371900852629469298742) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1135037413527748780) (lf 909801896485879816) (lf 1135037413527748780) (lf 1135037413527748780)) (node (lf 3342663) (lf 129749620244500) (lf 3342663) (lf 3342663)))) (node (node (node (lf 17043571204107) (lf 3383707) (lf 9076707893861119770646) (lf 17043571204107)) (node (lf 11879686289) (lf 7379535382582227583000) (lf 1108016358405095534) (lf 11879686289)) (node (lf 5436465169) (lf 747674506507853836) (lf 5436465169) (lf 5436465169)) (node (lf 66528440393833) (lf 9396092940) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 100615582834835) (lf 783715955963707422) (lf 909818389160312868) (lf 100615582834835)) (node (lf 16711622837) (lf 8043537107742221467678) (lf 16711622837) (lf 16711622837)) (node (lf 122610245001371) (lf 141303082745892) (lf 122610245001371) (lf 122610245001371)) (node (lf 3187075) (lf 91268994875406) (lf 3187075) (lf 3187075))) (node (node (lf 8117414157133615939724) (lf 900818886352986164) (lf 1098969576328544294) (lf 8117414157133615939724)) (node (lf 1056831) (lf 8855274919476792344620) (lf 1056831) (lf 1056831)) (node (lf 9445732885817342951584) (lf 6124949611188743929864) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3522847) (lf 1107967979624251412) (lf 3522847) (lf 3522847))) (node (node (lf 57727112241161) (lf 1117009266760155220) (lf 15838691436) (lf 57727112241161)) (node (lf 58829174300683) (lf 1135009369000951866) (lf 58829174300683) (lf 58829174300683)) (node (lf 139654084813006) (lf 9127362568) (lf 139654084813006) (lf 139654084813006)) (node (lf 3539285) (lf 135247849914388) (lf 3539285) (lf 3539285)))))) (node (node (node (node (node (lf 1204357) (lf 3359067) (lf 134148606820372) (lf 1204357)) (node (lf 89464347826477860678565896) (lf 139648916504662) (lf 16375562356) (lf 89464347826477860678565896)) (node (lf 120410416455883) (lf 9371927876426256826426) (lf 120410416455883) (lf 120410416455883)) (node (lf 1974385) (lf 130851011411976) (lf 1974385) (lf 1974385))) (node (node (lf 43433863553039) (lf 734170311808974864) (lf 1071939182874443798) (lf 43433863553039)) (node (lf 32439284441139) (lf 9372026936926361485336) (lf 32439284441139) (lf 32439284441139)) (node (lf 5436416017) (lf 88520081833996) (lf 5436416017) (lf 5436416017)) (node (lf 136905775554745) (lf 9396240396) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 100065759912082) (lf 837756396606275614) (lf 409636) (lf 100065759912082)) (node (lf 33539064487963) (lf 8043564129339985739806) (lf 33539064487963) (lf 33539064487963)) (node (lf 6241869901) (lf 11141390374) (lf 6241869901) (lf 6241869901)) (node (lf 3260675) (lf 8707610878401625505806) (lf 3260675) (lf 3260675))) (node (node (lf 52228882915351) (lf 981883685752750132) (lf 1062940778772856870) (lf 52228882915351)) (node (lf 1056817) (lf 7600977387255553949740) (lf 1056817) (lf 1056817)) (node (lf 1990819) (lf 8707493781512778776584) (lf 1990819) (lf 1990819)) (node (lf 3326245) (lf 84666958954516) (lf 3326245) (lf 3326245)))) (node (node (node (lf 92919001325701) (lf 3211625) (lf 82466727821334) (lf 92919001325701)) (node (lf 130304007577741) (lf 5829873768000938803216) (lf 1062960569982206002) (lf 130304007577741)) (node (lf 130306960629963) (lf 9372026965513663807564) (lf 130306960629963) (lf 130306960629963)) (node (lf 2007157) (lf 74774978527240) (lf 2007157) (lf 2007157))) (node (node (lf 113261375897743) (lf 1080953530431176720) (lf 7305658335394219212826) (lf 113261375897743)) (node (lf 16376070325) (lf 9297870667660967264284) (lf 16376070325) (lf 16376070325)) (node (lf 14631469202) (lf 1062927586042937358) (lf 14631469202) (lf 14631469202)) (node (lf 13946306041455445885018) (lf 78067741655054) (lf 13946306041455445885018) (lf 13946306041455445885018))) (node (node (lf 7969822190145161576584) (lf 819747502097350696) (lf 134148203626532) (lf 7969822190145161576584)) (node (lf 4094124061) (lf 837756397881344030) (lf 4094124061) (lf 4094124061)) (node (lf 16980353229) (lf 17248632906) (lf 16980353229) (lf 16980353229)) (node (lf 3326217) (lf 891790796242960398) (lf 3326217) (lf 3326217))) (node (node (lf 105014031999119) (lf 1144014369366392867) (lf 9076870032243798425638) (lf 105014031999119)) (node (lf 2105505) (lf 9371846805035894243374) (lf 2105505) (lf 2105505)) (node (lf 8255266891) (lf 747672307484491784) (lf 8255266891) (lf 8255266891)) (node (lf 3162419) (lf 134148203511828) (lf 3162419) (lf 3162419)))) (node (node (node (lf 5033385995) (lf 3178869) (lf 10066886678) (lf 5033385995)) (node (lf 131403519221903) (lf 9298077826646756917264) (lf 135247849914436) (lf 131403519221903)) (node (lf 100949364644900102929465358) (lf 9372081016405773746266) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104664461525) (lf 9076897037348888281096) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 97316510998665) (lf 954852741401444376) (lf 909811792090644506) (lf 97316510998665)) (node (lf 135802102669463) (lf 6863008536317934354460) (lf 135802102669463) (lf 135802102669463)) (node (lf 1777753) (lf 88520752660502) (lf 1777753) (lf 1777753)) (node (lf 1153060609204256988) (lf 675618012786769934) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 10404369013426501148682) (lf 837764099630121004) (lf 111058862293028) (lf 10404369013426501148682)) (node (lf 16980091053) (lf 9372080983420424912926) (lf 16980091053) (lf 16980091053)) (node (lf 17114587355) (lf 10805084210) (lf 17114587355) (lf 17114587355)) (node (lf 3277077) (lf 9076689875064563744782) (lf 3277077) (lf 3277077))) (node (node (lf 1319057) (lf 1116994970222878778) (lf 852036) (lf 1319057)) (node (lf 13826064583) (lf 981883680853770292) (lf 13826064583) (lf 13826064583)) (node (lf 132507057823917) (lf 675614717875765256) (lf 132507057823917) (lf 132507057823917)) (node (lf 3178821) (lf 13556596756) (lf 3178821) (lf 3178821)))) (node (node (node (lf 112710479126669) (lf 3277179) (lf 82471559774230) (lf 112710479126669)) (node (lf 3288703017) (lf 7379472332187444281368) (lf 1071967769371410506) (lf 3288703017)) (node (lf 131406606491791) (lf 9127862280) (lf 131406606491791) (lf 131406606491791)) (node (lf 1684412239320891446) (lf 76969169682444) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 1243039680132481045) (lf 900809546141335580) (lf 1062934181703385114) (lf 1243039680132481045)) (node (lf 3825639449) (lf 8043708243428550230044) (lf 3825639449) (lf 3825639449)) (node (lf 1117012018828214424) (lf 88521021358106) (lf 1117012018828214424) (lf 1117012018828214424)) (node (lf 9445881518900173848766) (lf 747675606019506190) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 33537051025429) (lf 927837191689322542) (lf 11140923430) (lf 33537051025429)) (node (lf 12819325087) (lf 9371846801737359360040) (lf 12819325087) (lf 12819325087)) (node (lf 2105567) (lf 1157554860163170378) (lf 2105567) (lf 2105567)) (node (lf 3277083) (lf 9076897040647423164430) (lf 3277083) (lf 3277083))) (node (node (lf 1324087980348203042) (lf 1080976071694614604) (lf 134153975529546) (lf 1324087980348203042)) (node (lf 972891882211819656) (lf 9372080996614564446262) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 69826572574767) (lf 91268592222216) (lf 69826572574767) (lf 69826572574767)) (node (lf 3244363) (lf 130849266237460) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 9463472261) (lf 3440993) (lf 84672461881366) (lf 9463472261)) (node (lf 96768366002312) (lf 1135039058432458864) (lf 6979878962) (lf 96768366002312)) (node (lf 1679437) (lf 9372080998813587701818) (lf 1679437) (lf 1679437)) (node (lf 111225898279994892218925104) (lf 74771354501128) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 43433863667727) (lf 756694357259911184) (lf 84665751076890) (lf 43433863667727)) (node (lf 1378133375436873762) (lf 6420178592157042720796) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 16174948559) (lf 1098966829160628236) (lf 16174948559) (lf 16174948559)) (node (lf 1153058410315284664) (lf 1098955282677383180) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 13745439023113) (lf 954849988058832926) (lf 852004) (lf 13745439023113)) (node (lf 67624193450011) (lf 7600869293167915466782) (lf 67624193450011) (lf 67624193450011)) (node (lf 8389369941) (lf 1157559255793827878) (lf 8389369941) (lf 8389369941)) (node (lf 3326211) (lf 747675611656667150) (lf 3326211) (lf 3326211))) (node (node (lf 52231030431767) (lf 1135006073083625524) (lf 8707755006783841157158) (lf 52231030431767)) (node (lf 1564849) (lf 9371864818334892130348) (lf 1564849) (lf 1564849)) (node (lf 66528037642313) (lf 78074452492296) (lf 66528037642313) (lf 66528037642313)) (node (lf 3260711) (lf 1062934181702746132) (lf 3260711) (lf 3260711)))) (node (node (node (lf 110511187435657) (lf 3244397) (lf 1071939182068531222) (lf 110511187435657)) (node (lf 129754184654988) (lf 9371648630159615164432) (lf 130849266532402) (lf 129754184654988)) (node (lf 130306960629901) (lf 9372081009808703979598) (lf 130306960629901) (lf 130306960629901)) (node (lf 68727329169461) (lf 9002902895471056437256) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 44531361882121) (lf 734173610880778264) (lf 10335174682) (lf 44531361882121)) (node (lf 31339772796967) (lf 8043537106642709839900) (lf 31339772796967) (lf 31339772796967)) (node (lf 1744981) (lf 17247272980) (lf 1744981) (lf 1744981)) (node (lf 2072701) (lf 78069889138702) (lf 2072701) (lf 2072701))) (node (node (lf 32437673631771) (lf 927833893154439208) (lf 6979878948) (lf 32437673631771)) (node (lf 8389107765) (lf 9297996769550045495326) (lf 8389107765) (lf 8389107765)) (node (lf 1826911) (lf 15838576673) (lf 1826911) (lf 1826911)) (node (lf 3326221) (lf 1071934784022134798) (lf 3326221) (lf 3326221))) (node (node (lf 8191075032088930599054) (lf 918836589504331834) (lf 1107976775986495526) (lf 8191075032088930599054)) (node (lf 614467) (lf 9371765743541136310324) (lf 614467) (lf 614467)) (node (lf 68726792478765) (lf 891787497707831304) (lf 68726792478765) (lf 68726792478765)) (node (lf 3326259) (lf 91262820859924) (lf 3326259) (lf 3326259)))) (node (node (node (lf 24740957921293) (lf 3211639) (lf 129752439291926) (lf 24740957921293)) (node (lf 131404458745999) (lf 6641530511643681980440) (lf 1099009158747635780) (lf 131404458745999)) (node (lf 114912858300559) (lf 9372081032898448162936) (lf 114912858300559) (lf 114912858300559)) (node (lf 9298276040563618513076) (lf 8707502790911056789516) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 7674638256168252850316) (lf 1116976278525206552) (lf 1107970178647736346) (lf 7674638256168252850316)) (node (lf 135801968320663) (lf 7379535384781250838556) (lf 135801968320663) (lf 135801968320663)) (node (lf 5973401625) (lf 10067386390) (lf 5973401625) (lf 5973401625)) (node (lf 2089087) (lf 675618016410648590) (lf 2089087) (lf 2089087))) (node (node (lf 102814874558611) (lf 927836092177694764) (lf 135247849914404) (lf 102814874558611)) (node (lf 4228341815) (lf 7379508369780556333096) (lf 4228341815) (lf 4228341815)) (node (lf 17114587295) (lf 17247977522) (lf 17114587295) (lf 17114587295)) (node (lf 3227927) (lf 9076707889463073259534) (lf 3227927) (lf 3227927))) (node (node (lf 417827) (lf 1144016568389754938) (lf 16509747268) (lf 417827)) (node (lf 44535120453701) (lf 9298239976024551850036) (lf 44535120453701) (lf 44535120453701)) (node (lf 139104127590573) (lf 693629113969360904) (lf 139104127590573) (lf 139104127590573)) (node (lf 3293509) (lf 16375513108) (lf 3293509) (lf 3293509)))) (node (node (node (lf 112711552966797) (lf 3391869) (lf 1071939182068793366) (lf 112711552966797)) (node (lf 7583703081) (lf 7379508360984463310872) (lf 1107996567195795530) (lf 7583703081)) (node (lf 8781650092566125297806) (lf 891801246032773128) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 140204310421687) (lf 747674508521160716) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 47830836387863) (lf 89620667351068) (lf 1062934182642941978) (lf 47830836387863)) (node (lf 8120639513) (lf 9150566931048665137180) (lf 8120639513) (lf 8120639513)) (node (lf 67626072629275) (lf 294945) (lf 67626072629275) (lf 67626072629275)) (node (lf 1056889) (lf 909805195020763150) (lf 1056889) (lf 1056889))) (node (node (lf 85837127663781805736280084) (lf 1080959575597277230) (lf 135251071254566) (lf 85837127663781805736280084)) (node (lf 17114325175) (lf 9372080988917983051816) (lf 17114325175) (lf 17114325175)) (node (lf 2105565) (lf 141303619682408) (lf 2105565) (lf 2105565)) (node (lf 3473693) (lf 747680004065902612) (lf 3473693) (lf 3473693))) (node (node (lf 100066833784994) (lf 1144026466477916236) (lf 15972810856) (lf 100066833784994)) (node (lf 118761216090248) (lf 9298059835337991585850) (lf 118761216090248) (lf 118761216090248)) (node (lf 13503584177088541573166) (lf 7453232278088559411208) (lf 13503584177088541573166) (lf 13503584177088541573166)) (node (lf 3457357) (lf 1098987168514752532) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 40133852274697) (lf 3539297) (lf 693636812966674454) (lf 40133852274697)) (node (lf 1417261) (lf 1135043453861691427) (lf 135247849619506) (lf 1417261)) (node (lf 59928551710733) (lf 9371873840927309676616) (lf 59928551710733) (lf 59928551710733)) (node (lf 132507057660081) (lf 1062924286098292744) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 96217938927759) (lf 819744752043212816) (lf 84669374955546) (lf 96217938927759)) (node (lf 29140480991253) (lf 7379409283991684235292) (lf 29140480991253) (lf 29140480991253)) (node (lf 14027432081) (lf 10805690382) (lf 14027432081) (lf 14027432081)) (node (lf 69827377979499) (lf 1107962482066489356) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 84628054252200188107194376) (lf 1080953531370700830) (lf 16509747236) (lf 84628054252200188107194376)) (node (lf 12752224443) (lf 9150395795362336374814) (lf 12752224443) (lf 12752224443)) (node (lf 8389369885) (lf 557089) (lf 8389369885) (lf 8389369885)) (node (lf 3482023) (lf 111060204470286) (lf 3482023) (lf 3482023))) (node (node (lf 86441664369572614550798350) (lf 900819991971561526) (lf 9002920926362240368678) (lf 86441664369572614550798350)) (node (lf 1548465) (lf 9298276000423524368428) (lf 1548465) (lf 1548465)) (node (lf 1621361844068098088) (lf 8707502788712033533960) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3522857) (lf 91262015537172) (lf 3522857) (lf 3522857)))) (node (node (node (lf 900803498022609028) (lf 3285391) (lf 91269531746326) (lf 900803498022609028)) (node (lf 1433647) (lf 9371657637358869921808) (lf 129750560243762) (lf 1433647)) (node (lf 1062970472298815628) (lf 1135026961187029078) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 1675407238955171892) (lf 9002920909869565952008) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 82209907429036952849072140) (lf 810737553325326360) (lf 10335617050) (lf 82209907429036952849072140)) (node (lf 65424633258007) (lf 9371720694350722990108) (lf 65424633258007) (lf 65424633258007)) (node (lf 16443482325) (lf 2105364) (lf 16443482325) (lf 16443482325)) (node (lf 68727732019261) (lf 1062927584632930318) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 32437673615371) (lf 1080956280485314600) (lf 8187838500) (lf 32437673615371)) (node (lf 12685107381) (lf 8043708244528061857822) (lf 12685107381) (lf 12685107381)) (node (lf 6376087583) (lf 16375881844) (lf 6376087583) (lf 6376087583)) (node (lf 3375377) (lf 78072305451022) (lf 3375377) (lf 3375377))) (node (node (lf 1318945) (lf 954865381221621818) (lf 852018) (lf 1318945)) (node (lf 1459212463588810818) (lf 837768492509249588) (lf 1459212463588810818) (lf 1459212463588810818)) (node (lf 62129722466349) (lf 1098953083653881864) (lf 62129722466349) (lf 62129722466349)) (node (lf 3350935) (lf 91266444738580) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9887652997286160605194) (lf 3424633) (lf 10067329046) (lf 9887652997286160605194)) (node (lf 1071961176731410574) (lf 6641539518842936737816) (lf 134148606820420) (lf 1071961176731410574)) (node (lf 122609439695047) (lf 1157502079175065608) (lf 122609439695047) (lf 122609439695047)) (node (lf 9298276040562678857908) (lf 76972793430028) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1237139) (lf 734173611149213724) (lf 1098962979258925082) (lf 1237139)) (node (lf 1107986675685179542) (lf 837755298369716252) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 5973286937) (lf 141297311350806) (lf 5973286937) (lf 5973286937)) (node (lf 115457138711704186097745982) (lf 675618017618608142) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 120409073901723) (lf 1135001675037114412) (lf 1108015258624950308) (lf 120409073901723)) (node (lf 4228309039) (lf 7822257249148155150376) (lf 4228309039) (lf 4228309039)) (node (lf 761945) (lf 141303082745924) (lf 761945) (lf 761945)) (node (lf 3408153) (lf 1098956382189453326) (lf 3408153) (lf 3408153))) (node (node (lf 1315075283132653602) (lf 1080973872671359048) (lf 129755660517446) (lf 1315075283132653602)) (node (lf 57729259986953) (lf 9371783759039157452854) (lf 57729259986953) (lf 57729259986953)) (node (lf 1135039063399366828) (lf 74770146426888) (lf 1135039063399366828) (lf 1135039063399366828)) (node (lf 3227975) (lf 108856349179924) (lf 3227975) (lf 3227975)))) (node (node (node (lf 918828892453732493) (lf 3506557) (lf 891795196571336726) (lf 918828892453732493)) (node (lf 11879702673) (lf 9150395792063801491480) (lf 134148606820456) (lf 11879702673)) (node (lf 5436465229) (lf 88520081440780) (lf 5436465229) (lf 5436465229)) (node (lf 139654621749430) (lf 9395798028) (lf 139654621749430) (lf 139654621749430))) (node (node (lf 1252047977422454807) (lf 1144003926019784732) (lf 11140382756) (lf 1252047977422454807)) (node (lf 16711622839) (lf 9372080982320913285148) (lf 16711622839) (lf 16711622839)) (node (lf 121510733373595) (lf 10805084196) (lf 121510733373595) (lf 121510733373595)) (node (lf 2105593) (lf 1098956382188896270) (lf 2105593) (lf 2105593))) (node (node (lf 121506572230797) (lf 819754099167117364) (lf 91266444836902) (lf 121506572230797)) (node (lf 516157) (lf 7379535393577343860780) (lf 516157) (lf 516157)) (node (lf 1777825) (lf 1157559260625666158) (lf 1777825) (lf 1777825)) (node (lf 3440927) (lf 909809593067159572) (lf 3440927) (lf 3440927))) (node (node (lf 31338833174565) (lf 1144027565989544014) (lf 130857722298476) (lf 31338833174565)) (node (lf 43435877294091) (lf 8043708259921224646714) (lf 43435877294091) (lf 43435877294091)) (node (lf 140203907735727) (lf 9002758780282980319240) (lf 140203907735727) (lf 140203907735727)) (node (lf 3457359) (lf 111058862293012) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1188989886728896521) (lf 3260771) (lf 9076491721079005593622) (lf 1188989886728896521)) (node (lf 59927477723173) (lf 1144050653250650179) (lf 1071965570347876402) (lf 59927477723173)) (node (lf 100344827939109294114947084) (lf 8855365009061525962828) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1153054011597390000) (lf 74773770567688) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 95668115996815) (lf 927831143100301328) (lf 1107970178647621658) (lf 95668115996815)) (node (lf 64324987297813) (lf 711654508803112988) (lf 64324987297813) (lf 64324987297813)) (node (lf 8855378520966094717072) (lf 141296774184974) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 68727731871803) (lf 9076861010750892507148) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 119309428007049) (lf 1144001175226966046) (lf 111055640870948) (lf 119309428007049)) (node (lf 12752216218) (lf 7379535385880762466334) (lf 12752216218) (lf 12752216218)) (node (lf 14832853149) (lf 13288874054) (lf 14832853149) (lf 14832853149)) (node (lf 3178761) (lf 134149948997646) (lf 3178761) (lf 3178761))) (node (node (lf 122606218076311) (lf 100066497577014) (lf 1098969576328986662) (lf 122606218076311)) (node (lf 1515681) (lf 9297996778346138517550) (lf 1515681) (lf 1515681)) (node (lf 8255283307) (lf 639585922064695304) (lf 8255283307) (lf 8255283307)) (node (lf 3506477) (lf 108856349065236) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1812045835) (lf 3457393) (lf 8781397859094644441110) (lf 1812045835)) (node (lf 61026049777679) (lf 9371765723749927010320) (lf 1098989367538040900) (lf 61026049777679)) (node (lf 52232104534031) (lf 1144052852273938518) (lf 52232104534031) (lf 52232104534031)) (node (lf 139104933028053) (lf 1107960283043528712) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 97316511015053) (lf 900809545872900120) (lf 135250265948186) (lf 97316511015053)) (node (lf 93696104730989123407855638) (lf 6862999529118679597084) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 65427317907479) (lf 17247830036) (lf 65427317907479) (lf 65427317907479)) (node (lf 114852675792889672121417788) (lf 78073513017358) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10404224882845128286218) (lf 1144006675268616232) (lf 1098987168514752548) (lf 10404224882845128286218)) (node (lf 12685058221) (lf 9298140884738121613342) (lf 12685058221) (lf 12685058221)) (node (lf 8523604047) (lf 999457) (lf 8523604047) (lf 8523604047)) (node (lf 3490065) (lf 7453376396575170412558) (lf 3490065) (lf 3490065))) (node (node (lf 270353) (lf 981886979388497978) (lf 16509747250) (lf 270353)) (node (lf 1468216364308684866) (lf 9371864822732938641460) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 13429734148749316948012) (lf 82472499068936) (lf 13429734148749316948012) (lf 13429734148749316948012)) (node (lf 3473729) (lf 1107976775717404692) (lf 3473729) (lf 3473729)))) (node (node (node (lf 86321394720901) (lf 3539321) (lf 1062931982679687190) (lf 86321394720901)) (node (lf 3288719405) (lf 6346436649659320827928) (lf 1062958370959196230) (lf 3288719405)) (node (lf 122609439694991) (lf 141296371269640) (lf 122609439694991) (lf 122609439694991)) (node (lf 66528440148023) (lf 84671790792716) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 46732801155093) (lf 810737553593761820) (lf 8707755000186771390490) (lf 46732801155093)) (node (lf 3825655849) (lf 9297996768450533867548) (lf 3825655849) (lf 3825655849)) (node (lf 14564368537) (lf 10335035418) (lf 14564368537) (lf 14564368537)) (node (lf 140204310257855) (lf 693632412504244238) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 981886983818403986) (lf 837765199141748782) (lf 11140481062) (lf 981886983818403986)) (node (lf 8523341871) (lf 900812290222784552) (lf 8523341871) (lf 8523341871)) (node (lf 106390194915959185433296928) (lf 17247977540) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3522841) (lf 1062927585573175310) (lf 3522841) (lf 3522841))) (node (node (lf 30239724216359) (lf 927853684363739212) (lf 13288554566) (lf 30239724216359)) (node (lf 99135754527527676485861384) (lf 1144014369366655030) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1957999) (lf 74773770305544) (lf 1957999) (lf 1957999)) (node (lf 3457353) (lf 134148203626516) (lf 3457353) (lf 3457353)))) (node (node (node (lf 25839664226315) (lf 3441023) (lf 909809596288811030) (lf 25839664226315)) (node (lf 16174686381) (lf 8043618169236979400728) (lf 1108019656939978868) (lf 16174686381)) (node (lf 5436448841) (lf 747674512614801420) (lf 5436448841) (lf 5436448841)) (node (lf 113643749955258445950812216) (lf 129751768203276) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 100615985504407) (lf 810737553727979550) (lf 1071947978161569828) (lf 100615985504407)) (node (lf 12416524441) (lf 6862963501421172195358) (lf 12416524441) (lf 12416524441)) (node (lf 14698504347) (lf 141303619682340) (lf 14698504347) (lf 14698504347)) (node (lf 3195139) (lf 747675606824828942) (lf 3195139) (lf 3195139))) (node (node (lf 990895282853224588) (lf 918833290969448500) (lf 1107976775717503014) (lf 990895282853224588)) (node (lf 499769) (lf 9150422824656682041388) (lf 499769) (lf 499769)) (node (lf 876611) (lf 76974940848136) (lf 876611) (lf 876611)) (node (lf 3178789) (lf 84664811470868) (lf 3178789) (lf 3178789))) (node (node (lf 57727649128485) (lf 1135023665269669972) (lf 134156391448686) (lf 57727649128485)) (node (lf 99740291233317385855918146) (lf 1144016568389910586) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 139654084812974) (lf 108860778528776) (lf 139654084812974) (lf 139654084812974)) (node (lf 3359063) (lf 1099008059235991572) (lf 3359063) (lf 3359063)))))) (node (node (node (node (node (lf 1335429) (lf 3318163) (lf 135248118464532) (lf 1335429)) (node (lf 101716168335497) (lf 1080983768276009050) (lf 16509780086) (lf 101716168335497)) (node (lf 13826097355) (lf 9298239979323086733370) (lf 13826097355) (lf 13826097355)) (node (lf 62129856946281) (lf 134149546344456) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 25840603750411) (lf 684626312694005776) (lf 9076897045045469675542) (lf 25840603750411)) (node (lf 11289668611578937106466) (lf 9372080980121890029592) (lf 11289668611578937106466) (lf 11289668611578937106466)) (node (lf 7583965201) (lf 141296639967244) (lf 7583965201) (lf 7583965201)) (node (lf 136905775325369) (lf 909804095509250060) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 100066162573463) (lf 900809546275553310) (lf 557092) (lf 100066162573463)) (node (lf 67624059232307) (lf 6715425577628246376478) (lf 67624059232307) (lf 67624059232307)) (node (lf 8389369947) (lf 17248337958) (lf 8389369947) (lf 8389369947)) (node (lf 3285391) (lf 8781397854696597929998) (lf 3285391) (lf 3285391))) (node (node (lf 34636696870927) (lf 1080962877555081268) (lf 1098969576328691750) (lf 34636696870927)) (node (lf 96718788214909369626001440) (lf 8855355984270085161004) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 16242213026) (lf 639585915219591176) (lf 16242213026) (lf 16242213026)) (node (lf 3162407) (lf 891797393312530452) (lf 3162407) (lf 3162407)))) (node (node (node (lf 110511187370117) (lf 3309929) (lf 82467935780886) (lf 110511187370117)) (node (lf 130304812884109) (lf 6862891436130552741904) (lf 1071967769371164722) (lf 130304812884109)) (node (lf 121509793849485) (lf 9372062994310682837068) (lf 121509793849485) (lf 121509793849485)) (node (lf 68727597867093) (lf 891787499989942280) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1187857) (lf 1116982327450206224) (lf 8707610884998695272474) (lf 1187857)) (node (lf 16376103093) (lf 9371657643955939688476) (lf 16376103093) (lf 16376103093)) (node (lf 16242081938) (lf 1157559254183215118) (lf 16242081938) (lf 16242081938)) (node (lf 13946306041455445884986) (lf 747675606019375118) (lf 13946306041455445884986) (lf 13946306041455445884986))) (node (node (lf 972878685320454280) (lf 837761900606865448) (lf 135247849472036) (lf 972878685320454280)) (node (lf 8389107771) (lf 8043618172535514284062) (lf 8389107771) (lf 8389107771)) (node (lf 14832738461) (lf 852001) (lf 14832738461) (lf 14832738461)) (node (lf 3178765) (lf 909805195020877838) (lf 3178765) (lf 3178765))) (node (node (lf 122606218043535) (lf 1144014371850010678) (lf 1071947978967466022) (lf 122606218043535)) (node (lf 9445588753034933305504) (lf 8855355985369596788782) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1941613) (lf 9126969352) (lf 1941613) (lf 1941613)) (node (lf 3195187) (lf 135247849357332) (lf 3195187) (lf 3195187)))) (node (node (node (lf 1155085) (lf 3277173) (lf 108861718052886) (lf 1155085)) (node (lf 105015105872015) (lf 9372026932528314974224) (lf 8188133444) (lf 105015105872015)) (node (lf 100949364644900102929432590) (lf 9298276037806919712880) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139104664330421) (lf 639588114242846732) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 114908697043081) (lf 89620398915608) (lf 84669375070234) (lf 114908697043081)) (node (lf 105015642742935) (lf 7379517370382741323804) (lf 105015642742935) (lf 105015642742935)) (node (lf 5973401685) (lf 141297310793750) (lf 5973401685) (lf 5973401685)) (node (lf 1153060609204256956) (lf 675618013994729486) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 87421711769747) (lf 900814494413422636) (lf 129749620686884) (lf 87421711769747)) (node (lf 16980091037) (lf 6862963506918730334248) (lf 16980091037) (lf 16980091037)) (node (lf 14967070879) (lf 17247830066) (lf 14967070879) (lf 14967070879)) (node (lf 3293461) (lf 909805197034340366) (lf 3293461) (lf 3293461))) (node (node (lf 1335331) (lf 1135009371618508858) (lf 15838576708) (lf 1335331)) (node (lf 1638599) (lf 1116991671688151092) (lf 1638599) (lf 1638599)) (node (lf 139104396091597) (lf 9002686722688942260232) (lf 139104396091597) (lf 139104396091597)) (node (lf 3195205) (lf 851988) (lf 3195205) (lf 3195205)))) (node (node (node (lf 112711552868493) (lf 3309947) (lf 891795194289618966) (lf 112711552868493)) (node (lf 3288702993) (lf 7527046284777389129752) (lf 1071967770176766026) (lf 3288702993)) (node (lf 8781650092566125297862) (lf 17248092168) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1684415537855774774) (lf 1062926485121433612) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 1243039680132513813) (lf 918823944650850332) (lf 1071941381092343834) (lf 1243039680132513813)) (node (lf 8120639541) (lf 8043735265026314502172) (lf 8120639541) (lf 8120639541)) (node (lf 1794139) (lf 141297579786266) (lf 1794139) (lf 1794139)) (node (lf 2105473) (lf 9529753614) (lf 2105473) (lf 2105473))) (node (node (lf 51129237069845) (lf 954858789453594670) (lf 129753513033766) (lf 51129237069845)) (node (lf 17114325179) (lf 8855355982071061905448) (lf 17114325179) (lf 17114325179)) (node (lf 1826977) (lf 1157560357721391178) (lf 1826977) (lf 1826977)) (node (lf 3293467) (lf 1098956382592204814) (lf 3293467) (lf 3293467))) (node (node (lf 100617059377319) (lf 1080976068271767619) (lf 135253487173706) (lf 100617059377319)) (node (lf 114362699792520) (lf 8043681238323460374586) (lf 114362699792520) (lf 114362699792520)) (node (lf 62129856700463) (lf 747672308289945608) (lf 62129856700463) (lf 62129856700463)) (node (lf 3293515) (lf 135247849619476) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 9396355205) (lf 3473761) (lf 693636809342795798) (lf 9396355205)) (node (lf 101166412513416) (lf 1135039055815114819) (lf 129749620391986) (lf 101166412513416)) (node (lf 51132458688581) (lf 8855355999663247949896) (lf 51132458688581) (lf 51132458688581)) (node (lf 132507192107217) (lf 891787497708077064) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 9961593097067841052682) (lf 774708755769425936) (lf 84666959036442) (lf 9961593097067841052682)) (node (lf 1482805) (lf 6641539521041959993372) (lf 1482805) (lf 1482805)) (node (lf 14027448465) (lf 1157509776159227918) (lf 14027448465) (lf 14027448465)) (node (lf 9445854497302812229816) (lf 909804095509397516) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 48929945329673) (lf 89620801568798) (lf 15838576676) (lf 48929945329673)) (node (lf 67623924949019) (lf 7822230222052832739358) (lf 67623924949019) (lf 67623924949019)) (node (lf 6241820701) (lf 409633) (lf 6241820701) (lf 6241820701)) (node (lf 3350935) (lf 9529868302) (lf 3350935) (lf 3350935))) (node (node (lf 86440483642843358226989070) (lf 1144013272338382900) (lf 9002902911963730853926) (lf 86440483642843358226989070)) (node (lf 1564833) (lf 8855364991469339918380) (lf 1564833) (lf 1564833)) (node (lf 66528037642281) (lf 639585918440816648) (lf 66528037642281) (lf 66528037642281)) (node (lf 3309863) (lf 1071941381091704852) (lf 3309863) (lf 3309863)))) (node (node (node (lf 110512261177481) (lf 3162479) (lf 1098960780235407382) (lf 110512261177481)) (node (lf 1062952877965025420) (lf 6862900443329807499280) (lf 134148204068914) (lf 1062952877965025420)) (node (lf 1062970472298815690) (lf 9298239993616737894484) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 1675407239156768852) (lf 909801898499457032) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 44533509398537) (lf 756694357796782104) (lf 10335322138) (lf 44533509398537)) (node (lf 34638307680295) (lf 6862963500321660567580) (lf 34638307680295) (lf 34638307680295)) (node (lf 64327135043605) (lf 270356) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727732084845) (lf 891790796242714638) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 50029859676187) (lf 954855490918711336) (lf 129749620391972) (lf 50029859676187)) (node (lf 4094009373) (lf 9371783745845017919518) (lf 4094009373) (lf 4094009373)) (node (lf 6376087639) (lf 17248911468) (lf 6376087639) (lf 6376087639)) (node (lf 3211535) (lf 1098956382189010958) (lf 3211535) (lf 3211535))) (node (node (lf 8191210140627843104918) (lf 918836583665786938) (lf 557106) (lf 8191210140627843104918)) (node (lf 46734412161093) (lf 7379535397975390371892) (lf 46734412161093) (lf 46734412161093)) (node (lf 59930564993069) (lf 74773770174472) (lf 59930564993069) (lf 59930564993069)) (node (lf 3359031) (lf 91264028819476) (lf 3359031) (lf 3359031)))) (node (node (node (lf 42333143965709) (lf 3252619) (lf 130851950936086) (lf 42333143965709)) (node (lf 855780697969049742) (lf 6862891440528599253016) (lf 1108016358136594500) (lf 855780697969049742)) (node (lf 131405666967751) (lf 88520082333708) (lf 131405666967751) (lf 131405666967751)) (node (lf 9298276040563618382004) (lf 693631310173995020) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 7674638256168252850312) (lf 1134996726496591896) (lf 84670583029786) (lf 7674638256168252850312)) (node (lf 855785096552431766) (lf 7527109337371195686940) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 8120901717) (lf 17248206870) (lf 8120901717) (lf 8120901717)) (node (lf 69827243729007) (lf 8781325797102559870990) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 120407060603027) (lf 94568939438124) (lf 8188133412) (lf 120407060603027)) (node (lf 4228341807) (lf 810740297675210792) (lf 4228341807) (lf 4228341807)) (node (lf 1144036915530023070) (lf 141300532297796) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3277079) (lf 909805198242299918) (lf 3277079) (lf 3277079))) (node (node (lf 1368227) (lf 918844286085726280) (lf 999492) (lf 1368227)) (node (lf 48933166964805) (lf 9372026952319524274228) (lf 48933166964805) (lf 48933166964805)) (node (lf 130307497500845) (lf 693629116385280008) (lf 130307497500845) (lf 130307497500845)) (node (lf 3342661) (lf 16509747220) (lf 3342661) (lf 3342661)))) (node (node (node (lf 774704907479523460) (lf 3416479) (lf 1098960780235669526) (lf 774704907479523460)) (node (lf 7583703057) (lf 7600869289869380583448) (lf 129750560243816) (lf 7583703057)) (node (lf 8781650092566125265038) (lf 1157533965012746248) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 139654621749490) (lf 7305658327697637818380) (lf 139654621749490) (lf 139654621749490))) (node (node (lf 47832447000599) (lf 981874339434151964) (lf 9076870025646728658970) (lf 47832447000599)) (node (lf 12416639157) (lf 9298140883638609985564) (lf 12416639157) (lf 12416639157)) (node (lf 12765696389844770185290) (lf 1318948) (lf 12765696389844770185290) (lf 12765696389844770185290)) (node (lf 1056881) (lf 78072305188878) (lf 1056881) (lf 1056881))) (node (node (lf 85837127663781805736280076) (lf 1116988376039227438) (lf 11141070886) (lf 85837127663781805736280076)) (node (lf 12819226783) (lf 6862999537914772619308) (lf 12819226783) (lf 12819226783)) (node (lf 1810593) (lf 141303753916520) (lf 1810593) (lf 1810593)) (node (lf 3490077) (lf 10066509844) (lf 3490077) (lf 3490077))) (node (node (lf 100067236438178) (lf 113260637110350) (lf 16375513192) (lf 100067236438178)) (node (lf 1663051) (lf 9371846811632964010042) (lf 1663051) (lf 1663051)) (node (lf 13503521126143666798638) (lf 747672311913824264) (lf 13503521126143666798638) (lf 13503521126143666798638)) (node (lf 3490125) (lf 1107994367903711252) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 40134926016521) (lf 3162467) (lf 8707556839604143472662) (lf 40134926016521)) (node (lf 26941055082509) (lf 1135043456478969976) (lf 8187838514) (lf 26941055082509)) (node (lf 59928820162629) (lf 9150539933640156676168) (lf 59928820162629) (lf 59928820162629)) (node (lf 1153054011731837136) (lf 1071931485487251464) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 113810124972175) (lf 837759150552727568) (lf 1062934181702828058) (lf 113810124972175)) (node (lf 64324987412517) (lf 7526983236581629083676) (lf 64324987412517) (lf 64324987412517)) (node (lf 16174948553) (lf 17248141326) (lf 16174948553) (lf 16174948553)) (node (lf 69827377979483) (lf 76974001782796) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 101715094462601) (lf 1116982328389730334) (lf 999460) (lf 101715094462601)) (node (lf 104466222637210) (lf 6863008537417445982238) (lf 104466222637210) (lf 104466222637210)) (node (lf 14832853205) (lf 1318980) (lf 14832853205) (lf 14832853205)) (node (lf 3514795) (lf 9530310670) (lf 3514795) (lf 3514795))) (node (node (lf 86441664369572614550765582) (lf 918834390481076278) (lf 9076707902657212792870) (lf 86441664369572614550765582)) (node (lf 1548449) (lf 9372080991117006307372) (lf 1548449) (lf 1548449)) (node (lf 1621357445551554600) (lf 8781289765007005958152) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3375405) (lf 294932) (lf 3375405) (lf 3375405)))) (node (node (node (lf 900812294115631236) (lf 3309935) (lf 747680004871340054) (lf 900812294115631236)) (node (lf 26941189316623) (lf 7379454313390888255504) (lf 1108019656671526962) (lf 26941189316623)) (node (lf 1695823) (lf 1144034160575987798) (lf 1695823) (lf 1695823)) (node (lf 139104933028083) (lf 1062924286098735112) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 82209907429036952849072136) (lf 819744752580083736) (lf 129752707727386) (lf 82209907429036952849072136)) (node (lf 65425170161703) (lf 6862972507520915324956) (lf 65425170161703) (lf 65425170161703)) (node (lf 134155184308437) (lf 17247387668) (lf 134155184308437) (lf 134155184308437)) (node (lf 114852675792889672658419804) (lf 1071934784021889038) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 50029859659787) (lf 1116985077504344104) (lf 909835981346619428) (lf 50029859659787)) (node (lf 12685107373) (lf 981871586225864734) (lf 12685107373) (lf 12685107373)) (node (lf 6376054863) (lf 17248977012) (lf 6376054863) (lf 6376054863)) (node (lf 3408145) (lf 1062927584633323534) (lf 3408145) (lf 3408145))) (node (node (lf 270367) (lf 102265520832570) (lf 15838576690) (lf 270367)) (node (lf 1459212463857246274) (lf 8043618184630142189620) (lf 1459212463857246274) (lf 1459212463857246274)) (node (lf 68726792233005) (lf 1107960283042840584) (lf 68726792233005) (lf 68726792233005)) (node (lf 3375425) (lf 1062940778772611092) (lf 3375425) (lf 3375425)))) (node (node (node (lf 9887797112474236461066) (lf 3449251) (lf 82467935895574) (lf 9887797112474236461066)) (node (lf 8781505959783715618958) (lf 6862900447727854010392) (lf 135248118464580) (lf 8781505959783715618958)) (node (lf 131405532717255) (lf 141296371138568) (lf 131405532717255) (lf 131405532717255)) (node (lf 2023543) (lf 82472767504396) (lf 2023543) (lf 2023543))) (node (node (lf 1269907) (lf 711654507528044572) (lf 1107970178647883802) (lf 1269907)) (node (lf 1107989974220062870) (lf 8043618171436002656284) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 8120901657) (lf 1062938032812687382) (lf 8120901657) (lf 8120901657)) (node (lf 115457138711701987074490430) (lf 693632410356760590) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 837756402579759250) (lf 1135001672419401772) (lf 129750560243748) (lf 837756402579759250)) (node (lf 4228309023) (lf 8043618178033072422952) (lf 4228309023) (lf 4228309023)) (node (lf 761937) (lf 141303216980036) (lf 761937) (lf 761937)) (node (lf 3424537) (lf 1107963581578412046) (lf 3424537) (lf 3424537))) (node (node (lf 1315079681179164706) (lf 1117002669690388552) (lf 130855172161606) (lf 1315079681179164706)) (node (lf 57729796874309) (lf 9371846809433940754486) (lf 57729796874309) (lf 57729796874309)) (node (lf 1080994217999302828) (lf 74771354386440) (lf 1080994217999302828) (lf 1080994217999302828)) (node (lf 3260743) (lf 111055640870932) (lf 3260743) (lf 3260743)))) (node (node (node (lf 918828892453707908) (lf 3539325) (lf 9076689879462610255894) (lf 918828892453707908)) (node (lf 16174686383) (lf 819738700836945944) (lf 135248118464616) (lf 16174686383)) (node (lf 5436465225) (lf 76974471151628) (lf 5436465225) (lf 5436465225)) (node (lf 139654554599606) (lf 108861046964236) (lf 139654554599606) (lf 139654554599606))) (node (node (lf 1252047979033116695) (lf 1144000075715338268) (lf 91262820859940) (lf 1252047979033116695)) (node (lf 12416622761) (lf 6641584558137745408030) (lf 12416622761) (lf 12416622761)) (node (lf 14967070923) (lf 141300800765988) (lf 14967070923) (lf 14967070923)) (node (lf 2105585) (lf 1107963581577854990) (lf 2105585) (lf 2105585))) (node (node (lf 990879889489084556) (lf 837768497676632116) (lf 1062940778772709414) (lf 990879889489084556)) (node (lf 516153) (lf 837764094462738476) (lf 516153) (lf 516153)) (node (lf 2105553) (lf 630578715964833800) (lf 2105553) (lf 2105553)) (node (lf 3473695) (lf 1071939182068416532) (lf 3473695) (lf 3473695))) (node (node (lf 22542605918217) (lf 116559171993684) (lf 134156257230956) (lf 22542605918217)) (node (lf 58829040082955) (lf 8043735281518988918842) (lf 58829040082955) (lf 58829040082955)) (node (lf 132507191861423) (lf 9076545756577952743432) (lf 132507191861423) (lf 132507191861423)) (node (lf 3391829) (lf 129749620686868) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1188989886728962057) (lf 3309923) (lf 693636814174634006) (lf 1188989886728962057)) (node (lf 59926403915789) (lf 1144052854756982908) (lf 1098987168514752562) (lf 59926403915789)) (node (lf 100344827939109294114897932) (lf 9298086866831360507980) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16577896691) (lf 1062924286098440200) (lf 16577896691) (lf 16577896691))) (node (node (lf 113260302041231) (lf 954852740864573456) (lf 91269800181786) (lf 113260302041231)) (node (lf 12617973941) (lf 8043492070646436053020) (lf 12617973941) (lf 12617973941)) (node (lf 14698586259) (lf 88520216346638) (lf 14698586259) (lf 14698586259)) (node (lf 69827243630651) (lf 9076870017950147264524) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 828750302635278472) (lf 774711505823563816) (lf 6979731492) (lf 828750302635278472)) (node (lf 1548349) (lf 7527109338470707314718) (lf 1548349) (lf 1548349)) (node (lf 14832804045) (lf 17248600134) (lf 14832804045) (lf 14832804045)) (node (lf 3211529) (lf 135249460641806) (lf 3211529) (lf 3211529))) (node (node (lf 105014032031887) (lf 1080963977066709046) (lf 1107976775717945382) (lf 105014032031887)) (node (lf 2105529) (lf 9371783754641110941742) (lf 2105529) (lf 2105529)) (node (lf 7315742795) (lf 675614712372822024) (lf 7315742795) (lf 7315742795)) (node (lf 3522861) (lf 111055640756244) (lf 3522861) (lf 3522861)))) (node (node (node (lf 5033271307) (lf 3482023) (lf 9076545764274534137878) (lf 5033271307)) (node (lf 11142328850567662002190) (lf 8043618164838932889616) (lf 129749620686916) (lf 11142328850567662002190)) (node (lf 61028197556239) (lf 9298239996915272777818) (lf 61028197556239) (lf 61028197556239)) (node (lf 139104933028021) (lf 74774978822152) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 114908697059469) (lf 900803493190197272) (lf 10335764506) (lf 114908697059469)) (node (lf 93696104730989123407757334) (lf 7379508363183486566428) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 65426780905495) (lf 141303082745876) (lf 65426780905495) (lf 65426780905495)) (node (lf 114852675792886373586534460) (lf 5682272792713718054926) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 10404368998033204142090) (lf 783720904101576748) (lf 1107994367903711268) (lf 10404368998033204142090)) (node (lf 12685058205) (lf 9371927861033094037534) (lf 12685058205) (lf 12685058205)) (node (lf 6375989279) (lf 1319034) (lf 6375989279) (lf 6375989279)) (node (lf 3522833) (lf 891790798524825614) (lf 3522833) (lf 3522833))) (node (node (lf 1319071) (lf 1080966176089964602) (lf 999474) (lf 1319071)) (node (lf 1468220762355195970) (lf 7822347327737772490804) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 13429788191944845393964) (lf 675614714251886600) (lf 13429788191944845393964) (lf 13429788191944845393964)) (node (lf 3506497) (lf 409620) (lf 3506497) (lf 3506497)))) (node (node (node (lf 95117487743109) (lf 3187075) (lf 1071939182068645910) (lf 95117487743109)) (node (lf 3288719401) (lf 6641584554839210524696) (lf 1071965570348154950) (lf 3288719401)) (node (lf 131405532717199) (lf 1157516372826439688) (lf 131405532717199) (lf 131405532717199)) (node (lf 69826975031351) (lf 8781343810401557757964) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 46732801187861) (lf 819744752848519196) (lf 9002902905366661087258) (lf 46732801187861)) (node (lf 3825655833) (lf 9371783744745506291740) (lf 3825655833) (lf 3825655833)) (node (lf 16711885001) (lf 10805788698) (lf 16711885001) (lf 16711885001)) (node (lf 1153061708850118878) (lf 7453178238191565750286) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 981886983952621714) (lf 837765192699297838) (lf 11140628518) (lf 981886983952621714)) (node (lf 8523341855) (lf 8855337967672552390696) (lf 8523341855) (lf 8523341855)) (node (lf 1827037) (lf 141300532576326) (lf 1827037) (lf 1827037)) (node (lf 3162395) (lf 9003083042754686468110) (lf 3162395) (lf 3162395))) (node (node (lf 10846928735012546469922) (lf 954875282128011340) (lf 13556842570) (lf 10846928735012546469922)) (node (lf 114912455614601) (lf 9371927874227233570870) (lf 114912455614601) (lf 114912455614601)) (node (lf 69826572574827) (lf 1071931485487136776) (lf 69826572574827) (lf 69826572574827)) (node (lf 3490121) (lf 135247849472020) (lf 3490121) (lf 3490121)))) (node (node (node (lf 43431850270731) (lf 3473791) (lf 1107967979624923158) (lf 43431850270731)) (node (lf 11879653521) (lf 7527172385566955733016) (lf 11879653521) (lf 11879653521)) (node (lf 7583965261) (lf 9395511308) (lf 7583965261) (lf 7583965261)) (node (lf 113643749955258445145505848) (lf 130851279847436) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 100615985488019) (lf 810734798842003486) (lf 1098969576328445988) (lf 100615985488019)) (node (lf 16711622825) (lf 8043555122140730982430) (lf 16711622825) (lf 16711622825)) (node (lf 999920078253801626) (lf 141303753916452) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3219847) (lf 747675608032788494) (lf 3219847) (lf 3219847))) (node (node (lf 1302559) (lf 927840490224205876) (lf 91267652796454) (lf 1302559)) (node (lf 499761) (lf 9371783753541599313964) (lf 499761) (lf 499761)) (node (lf 194620672196642) (lf 630578717978099720) (lf 194620672196642) (lf 194620672196642)) (node (lf 3195173) (lf 747682203089190932) (lf 3195173) (lf 3195173))) (node (node (lf 57728185999397) (lf 1144030862041055299) (lf 135255903092846) (lf 57728185999397)) (node (lf 99740291179273090748661770) (lf 8855419042361449857082) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131957436039342) (lf 111059801817096) (lf 131957436039342) (lf 131957436039342)) (node (lf 3424599) (lf 1108016358136594452) (lf 3424599) (lf 3424599)))))) (node (node (node (node (node (lf 1335443) (lf 3375457) (lf 693636808403271702) (lf 1335443)) (node (lf 828759099802173576) (lf 1080983764853276739) (lf 108856349327410) (lf 828759099802173576)) (node (lf 14631403723) (lf 9372026955618059157562) (lf 14631403723) (lf 14631403723)) (node (lf 111225898279995991998988336) (lf 135249057988616) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 43432789794827) (lf 734172510832263184) (lf 1098960780638715926) (lf 43432789794827)) (node (lf 1378131176279400482) (lf 6198817663272125448220) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 14027448525) (lf 141296640262156) (lf 14027448525) (lf 14027448525)) (node (lf 136905641107641) (lf 76972793675788) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 100066162565266) (lf 918823944785068062) (lf 13288128548) (lf 100066162565266)) (node (lf 67624059232283) (lf 6862999530218191224862) (lf 67624059232283) (lf 67624059232283)) (node (lf 6241869853) (lf 91270270189606) (lf 6241869853) (lf 6241869853)) (node (lf 3293443) (lf 9002758783581515202574) (lf 3293443) (lf 3293443))) (node (node (lf 52228882915343) (lf 1080962874132160564) (lf 91267652943910) (lf 52228882915343)) (node (lf 1564861) (lf 9150503889449974857772) (lf 1564861) (lf 1564861)) (node (lf 16443613413) (lf 5534662808028219293704) (lf 16443613413) (lf 16443613413)) (node (lf 3211559) (lf 909811792090447892) (lf 3211559) (lf 3211559)))) (node (node (node (lf 110512261111941) (lf 3342697) (lf 909809593067274262) (lf 110512261111941)) (node (lf 103365905588364) (lf 7379400270195359711248) (lf 1098989367538040882) (lf 103365905588364)) (node (lf 130305886871693) (lf 9372081008709192351820) (lf 130305886871693) (lf 130305886871693)) (node (lf 68727597867061) (lf 8707754990291166740488) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 9346855575561) (lf 1144003925214478352) (lf 8781397861293667696666) (lf 9346855575561)) (node (lf 134153036562613) (lf 6862945485923151052828) (lf 134153036562613) (lf 134153036562613)) (node (lf 133055538430098) (lf 1157560353694859278) (lf 133055538430098) (lf 133055538430098)) (node (lf 13946297033705294348346) (lf 9529622542) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 1269787) (lf 900812295390167080) (lf 8187691044) (lf 1269787)) (node (lf 4094074925) (lf 8855274911780210950174) (lf 4094074925) (lf 4094074925)) (node (lf 16980353181) (lf 1319016) (lf 16980353181) (lf 16980353181)) (node (lf 3244301) (lf 78072305303566) (lf 3244301) (lf 3244301))) (node (node (lf 122608365592719) (lf 1144014369366499382) (lf 9076897053841562697766) (lf 122608365592719)) (node (lf 565315) (lf 7822239241346715402292) (lf 565315) (lf 565315)) (node (lf 62129722712109) (lf 74770146295816) (lf 62129722712109) (lf 62129722712109)) (node (lf 3277107) (lf 8187576340) (lf 3277107) (lf 3277107)))) (node (node (node (lf 42333143932939) (lf 3309941) (lf 111060741341206) (lf 42333143932939)) (node (lf 131404458746023) (lf 9372080975723843518480) (lf 1071986461069115460) (lf 131404458746023)) (node (lf 114912858300615) (lf 9372063014101892137072) (lf 114912858300615) (lf 114912858300615)) (node (lf 134705544077493) (lf 78074720927756) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 114910844559497) (lf 1080953530968047640) (lf 1062934181702942746) (lf 114910844559497)) (node (lf 135802505322663) (lf 8043600157037493141532) (lf 135802505322663) (lf 135802505322663)) (node (lf 5973401673) (lf 10066599958) (lf 5973401673) (lf 5973401673)) (node (lf 1153060609204125884) (lf 7305586271203111387150) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 102815008792731) (lf 918828892922937388) (lf 130849266532388) (lf 102815008792731)) (node (lf 9298010295745849426076) (lf 7379481348182792060968) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 17114587343) (lf 141303082745906) (lf 17114587343) (lf 17114587343)) (node (lf 3326229) (lf 8707773007988211138574) (lf 3326229) (lf 3326229))) (node (node (lf 303139) (lf 1135009369000796218) (lf 15972810820) (lf 303139)) (node (lf 1687751) (lf 1135006070466068532) (lf 1687751) (lf 1687751)) (node (lf 139104396091565) (lf 9076473698983914684424) (lf 139104396091565) (lf 139104396091565)) (node (lf 3227973) (lf 15838576660) (lf 3227973) (lf 3227973)))) (node (node (node (lf 112710479093893) (lf 3342715) (lf 909809593067536406) (lf 112710479093893)) (node (lf 7583703085) (lf 6715425574329711493144) (lf 9076897073632771997770) (lf 7583703085)) (node (lf 8191291231262545068174) (lf 88519813398536) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 136905775538359) (lf 1107962482066227212) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 1237015) (lf 927831143905607708) (lf 1098962979259219994) (lf 1237015)) (node (lf 3825541145) (lf 981870486714236956) (lf 3825541145) (lf 3825541145)) (node (lf 67626206978075) (lf 141297579933722) (lf 67626206978075) (lf 67626206978075)) (node (lf 1056895) (lf 78068681310222) (lf 1056895) (lf 1056895))) (node (node (lf 33537051025421) (lf 95668451065902) (lf 130853024677926) (lf 33537051025421)) (node (lf 12819292335) (lf 9298239969427482083368) (lf 12819292335) (lf 12819292335)) (node (lf 1810649) (lf 141300801159242) (lf 1810649) (lf 1810649)) (node (lf 3391773) (lf 1107963581846962190) (lf 3391773) (lf 3391773))) (node (node (lf 819750800968704162) (lf 1135019267223158860) (lf 13556990026) (lf 819750800968704162)) (node (lf 118760746303624) (lf 8855337977568157040698) (lf 118760746303624) (lf 118760746303624)) (node (lf 69826438094895) (lf 747672309497905160) (lf 69826438094895) (lf 69826438094895)) (node (lf 3342667) (lf 8187838484) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1122313) (lf 3490145) (lf 693636810550755350) (lf 1122313)) (node (lf 828759099802173576) (lf 1144046257687216240) (lf 130849266237490) (lf 828759099802173576)) (node (lf 59928551710789) (lf 9298077857433082495048) (lf 59928551710789) (lf 59928551710789)) (node (lf 132507192107185) (lf 909801896485994504) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 9961593105863934074890) (lf 783715955024183312) (lf 891797393312612378) (lf 9961593105863934074890)) (node (lf 33538661834789) (lf 6715326497336932417564) (lf 33538661834789) (lf 33538661834789)) (node (lf 14027432137) (lf 88520215789582) (lf 14027432137) (lf 14027432137)) (node (lf 1153058410315055288) (lf 1062926485121695756) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 84628054252200188107210772) (lf 981874339568369694) (lf 15972810788) (lf 84628054252200188107210772)) (node (lf 11585104751533025091610) (lf 810734800117071902) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 8389369933) (lf 1318962) (lf 8389369933) (lf 8389369933)) (node (lf 3416479) (lf 9530015758) (lf 3416479) (lf 3416479))) (node (node (lf 86441664234464075638292494) (lf 1144013269854871604) (lf 9076689888258703278118) (lf 86441664234464075638292494)) (node (lf 2105535) (lf 9298086849239174463532) (lf 2105535) (lf 2105535)) (node (lf 62129453998121) (lf 7305550239107557474312) (lf 62129453998121) (lf 62129453998121)) (node (lf 3326247) (lf 1098962979258581012) (lf 3326247) (lf 3326247)))) (node (node (node (lf 110512261243017) (lf 3211631) (lf 1107967979624366102) (lf 110512261243017)) (node (lf 129754989961356) (lf 7379409277394614468624) (lf 8188133426) (lf 129754989961356)) (node (lf 990906280989769868) (lf 9372026969911710318676) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1675407239156768820) (lf 8707773004689676255240) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 82208726765350394861289480) (lf 774708756306296856) (lf 108861986488346) (lf 82208726765350394861289480)) (node (lf 30239992635415) (lf 8043555121041219354652) (lf 30239992635415) (lf 30239992635415)) (node (lf 12544308438262711230484) (lf 1318932) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 68727732084829) (lf 909805195020632078) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 32437539397643) (lf 92369916182568) (lf 130849266237476) (lf 32437539397643)) (node (lf 8389107757) (lf 8043681222930297585694) (lf 8389107757) (lf 8389107757)) (node (lf 6376087631) (lf 15972810785) (lf 6376087631) (lf 6376087631)) (node (lf 3244303) (lf 1107963581577969678) (lf 3244303) (lf 3244303))) (node (node (lf 8191210140627843104910) (lf 927843788759089210) (lf 13288128562) (lf 8191210140627843104910)) (node (lf 11953868503918762827842) (lf 7527109350565335220276) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 68727060930637) (lf 1062924286098046984) (lf 68727060930637) (lf 68727060930637)) (node (lf 3522871) (lf 891803990382395412) (lf 3522871) (lf 3522871)))) (node (node (node (lf 42334217707533) (lf 3277175) (lf 134150485868566) (lf 42334217707533)) (node (lf 1071961176731410598) (lf 7379400274593406222360) (lf 130850071887940) (lf 1071961176731410598)) (node (lf 114912858267791) (lf 141300800765985) (lf 114912858267791) (lf 114912858267791)) (node (lf 9150688575524852891828) (lf 76968230027276) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 7674638256168252833928) (lf 1144003925751349272) (lf 84669375217690) (lf 7674638256168252833928)) (node (lf 1107989974287311014) (lf 7600896313666168111132) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 5973385241) (lf 88520752922646) (lf 5973385241) (lf 5973385241)) (node (lf 69826975227967) (lf 9002686725987477143566) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 120409073885339) (lf 1080958479508570156) (lf 1071986461069115428) (lf 120409073885339)) (node (lf 4228341791) (lf 9371765736944066543656) (lf 4228341791) (lf 4228341791)) (node (lf 778333) (lf 141300800766020) (lf 778333) (lf 778333)) (node (lf 3326231) (lf 1062927584633618446) (lf 3326231) (lf 3326231))) (node (node (lf 29140078370853) (lf 927851485340483656) (lf 111063962566726) (lf 29140078370853)) (node (lf 57729259987013) (lf 9372080995515052818484) (lf 57729259987013) (lf 57729259987013)) (node (lf 139104127393965) (lf 747672307484622856) (lf 139104127393965) (lf 139104127393965)) (node (lf 3162439) (lf 999444) (lf 3162439) (lf 3162439)))) (node (node (node (lf 918820095555379332) (lf 3441021) (lf 1107967979624628246) (lf 918820095555379332)) (node (lf 11879702701) (lf 7822230218754297856024) (lf 1099009158747635816) (lf 11879702701)) (node (lf 8781650092016033906830) (lf 141296371826696) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1144050661371822262) (lf 8707610877302113878028) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 47832447049751) (lf 981870486714081308) (lf 1071941381897699354) (lf 47832447049751)) (node (lf 12416639145) (lf 9371927859933582409756) (lf 12416639145) (lf 12416639145)) (node (lf 14832853195) (lf 2105380) (lf 14832853195) (lf 14832853195)) (node (lf 2105599) (lf 1062927584633061390) (lf 2105599) (lf 2105599))) (node (node (lf 85837127663781805736230924) (lf 1135002774548742190) (lf 91264028917798) (lf 85837127663781805736230924)) (node (lf 17114325167) (lf 6863008545114027376684) (lf 17114325167) (lf 17114325167)) (node (lf 1777873) (lf 17247977576) (lf 1777873) (lf 1777873)) (node (lf 3359007) (lf 82466727706644) (lf 3359007) (lf 3359007))) (node (node (lf 1384489) (lf 1080977171206242382) (lf 16509747304) (lf 1384489)) (node (lf 50033081294923) (lf 8043699252721969889338) (lf 50033081294923) (lf 50033081294923)) (node (lf 13503584176538449985582) (lf 8707610875103090622472) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3539277) (lf 108859839004692) (lf 3539277) (lf 3539277))))) (node (node (node (node (lf 40134926082057) (lf 3195235) (lf 8781343815899115896854) (lf 40134926082057)) (node (lf 59926672416805) (lf 1144050653250650147) (lf 909835981346619442) (lf 59926672416805)) (node (lf 59929625468997) (lf 9372026963314640552008) (lf 59929625468997) (lf 59929625468997)) (node (lf 9445818464107209818288) (lf 1098953083654127624) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 113811198713999) (lf 900809545336029200) (lf 1071941381091786778) (lf 113811198713999)) (node (lf 64324987412501) (lf 7600770212876601507868) (lf 64324987412501) (lf 64324987412501)) (node (lf 14027399313) (lf 88520215904270) (lf 14027399313) (lf 14027399313)) (node (lf 69827377979451) (lf 1107962482066784268) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 119307280507017) (lf 1116979577060089886) (lf 4563812388) (lf 119307280507017)) (node (lf 104466222637210) (lf 8043600158137004769310) (lf 104466222637210) (lf 104466222637210)) (node (lf 14832853197) (lf 2105412) (lf 14832853197) (lf 14832853197)) (node (lf 3547567) (lf 129751902421006) (lf 3547567) (lf 3547567))) (node (node (lf 87421577519247) (lf 927841589735833654) (lf 909818392381833254) (lf 87421577519247)) (node (lf 2105533) (lf 7379508373079091216430) (lf 2105533) (lf 2105533)) (node (lf 1621361843598065704) (lf 9002650693891923230728) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3391789) (lf 3355738132) (lf 3391789) (lf 3391789)))) (node (node (node (lf 900812294652502148) (lf 3342703) (lf 747680006079299606) (lf 900812294652502148)) (node (lf 61026184060967) (lf 7527046280379342618640) (lf 134148606820402) (lf 61026184060967)) (node (lf 61028197556295) (lf 1135039055815114838) (lf 61028197556295) (lf 61028197556295)) (node (lf 139104664576213) (lf 1071931485487693832) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 82209907429036952849055752) (lf 837759151089598488) (lf 130852219371546) (lf 82209907429036952849055752)) (node (lf 65424633159703) (lf 7379481341585722294300) (lf 65424633159703) (lf 65424633159703)) (node (lf 65426915254343) (lf 10805084180) (lf 65426915254343) (lf 65426915254343)) (node (lf 114852675792889672658419772) (lf 1098956382188765198) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 50031738740763) (lf 1134999476013858856) (lf 108858631045156) (lf 50031738740763)) (node (lf 12685107357) (lf 8855419026968287068190) (lf 12685107357) (lf 12685107357)) (node (lf 8523604055) (lf 16509747233) (lf 8523604055) (lf 8523604055)) (node (lf 3440913) (lf 1098956382189158414) (lf 3440913) (lf 3440913))) (node (node (lf 270365) (lf 102260353294394) (lf 15972810802) (lf 270365)) (node (lf 1630279) (lf 7822320306140008218676) (lf 1630279) (lf 1630279)) (node (lf 13429788193594314408012) (lf 675614713312362504) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3408193) (lf 1071947978161569812) (lf 3408193) (lf 3408193)))) (node (node (node (lf 9887797121270329483274) (lf 3473785) (lf 909809593067388950) (lf 9887797121270329483274)) (node (lf 1071961176664227982) (lf 7379409281792660979736) (lf 909835983359918150) (lf 1071961176664227982)) (node (lf 113813078204559) (lf 725162012505718792) (lf 113813078204559) (lf 113813078204559)) (node (lf 69827109511255) (lf 675616913275142156) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 29139004497941) (lf 756694358065217564) (lf 84670583177242) (lf 29139004497941)) (node (lf 1515577) (lf 8855274910680699322396) (lf 1515577) (lf 1515577)) (node (lf 14564368585) (lf 1157559254720086038) (lf 14564368585) (lf 14564368585)) (node (lf 140204310388959) (lf 6125012664882062114830) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 981871590655615122) (lf 810743601377476654) (lf 130850071887908) (lf 981871590655615122)) (node (lf 8523341879) (lf 9150422822457658785832) (lf 8523341879) (lf 8523341879)) (node (lf 1056857) (lf 141303753916484) (lf 1056857) (lf 1056857)) (node (lf 3473689) (lf 78073513705486) (lf 3473689) (lf 3473689))) (node (node (lf 1315079681447600162) (lf 1135017068199903304) (lf 134153707094086) (lf 1315079681447600162)) (node (lf 57729259970569) (lf 9371864823832450269238) (lf 57729259970569) (lf 57729259970569)) (node (lf 1135039063399170220) (lf 891787497707962376) (lf 1135039063399170220) (lf 1135039063399170220)) (node (lf 3293511) (lf 6979731476) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1171471) (lf 3359103) (lf 8781559988681230073878) (lf 1171471)) (node (lf 11879686313) (lf 9371765728147973521432) (lf 9076897093423981297774) (lf 11879686313)) (node (lf 7583965263) (lf 141296639574028) (lf 7583965263) (lf 7583965263)) (node (lf 2039929) (lf 111060070252556) (lf 2039929) (lf 2039929))) (node (node (lf 87421443301523) (lf 756694358199435294) (lf 91264028819492) (lf 87421443301523)) (node (lf 12416622745) (lf 6862945487022662680606) (lf 12416622745) (lf 12416622745)) (node (lf 14967070875) (lf 17247830052) (lf 14967070875) (lf 14967070875)) (node (lf 3162371) (lf 78073513148430) (lf 3162371) (lf 3162371))) (node (node (lf 990895282853224602) (lf 900818892459933748) (lf 1071947978161668134) (lf 990895282853224602)) (node (lf 516145) (lf 8043618180232095678508) (lf 516145) (lf 516145)) (node (lf 1712289) (lf 630578717038575624) (lf 1712289) (lf 1712289)) (node (lf 3490079) (lf 1098960780235292692) (lf 3490079) (lf 3490079))) (node (node (lf 57727112241189) (lf 1080980469741125716) (lf 135255768875116) (lf 57727112241189)) (node (lf 50033081278475) (lf 981886979388653626) (lf 50033081278475) (lf 50033081278475)) (node (lf 140203773255855) (lf 9127215112) (lf 140203773255855) (lf 140203773255855)) (node (lf 3424597) (lf 134148204068884) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 84122371432581) (lf 3342691) (lf 747680004066017302) (lf 84122371432581)) (node (lf 11068532865974057410572) (lf 5829855753602429288464) (lf 1107994367903711282) (lf 11068532865974057410572)) (node (lf 130306155323595) (lf 9150666036628746534988) (lf 130306155323595) (lf 130306155323595)) (node (lf 2007283) (lf 1071931485487398920) (lf 2007283) (lf 2007283))) (node (node (lf 113261375783055) (lf 89619862044688) (lf 747682203894595610) (lf 113261375783055)) (node (lf 134153036562613) (lf 8855148809891132719132) (lf 134153036562613) (lf 134153036562613)) (node (lf 16309248147) (lf 141296774479886) (lf 16309248147) (lf 16309248147)) (node (lf 69827243499579) (lf 675618010907705358) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 972865490711134344) (lf 783718705078321192) (lf 129749620244516) (lf 972865490711134344)) (node (lf 4094124085) (lf 7600896314765679738910) (lf 4094124085) (lf 4094124085)) (node (lf 16980353237) (lf 13556596769) (lf 16980353237) (lf 16980353237)) (node (lf 3227913) (lf 9530458126) (lf 3227913) (lf 3227913))) (node (node (lf 122606218076303) (lf 1116992774085738550) (lf 1062940779712708646) (lf 122606218076303)) (node (lf 1450145) (lf 7600959373956556062766) (lf 1450145) (lf 1450145)) (node (lf 8255299691) (lf 693629111150739464) (lf 8255299691) (lf 8255299691)) (node (lf 3359023) (lf 6979616788) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1812062219) (lf 3506545) (lf 747680009703178262) (lf 1812062219)) (node (lf 91277957943850287122137102) (lf 900799096083251216) (lf 130849266532420) (lf 91277957943850287122137102)) (node (lf 61028197523471) (lf 9372026973210245202010) (lf 61028197523471) (lf 61028197523471)) (node (lf 136905641205973) (lf 1062924287038291976) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 114908697059465) (lf 918823944382414872) (lf 84666959151130) (lf 114908697059465)) (node (lf 101717107859607) (lf 810733700605444124) (lf 101717107859607) (lf 101717107859607)) (node (lf 12618104422856315822102) (lf 141303619682324) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 139104664527069) (lf 6124994650483552600078) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 10404369013426501156891) (lf 810742501865848876) (lf 1071967769371164708) (lf 10404369013426501156891)) (node (lf 16980091061) (lf 9298239963929923944478) (lf 16980091061) (lf 16980091061)) (node (lf 8523603999) (lf 1056890) (lf 8523603999) (lf 8523603999)) (node (lf 3178773) (lf 8781541969884674048014) (lf 3178773) (lf 3178773))) (node (node (lf 1319069) (lf 1080966172667043898) (lf 13288128580) (lf 1319069)) (node (lf 1468220762757849154) (lf 927840485056823348) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 139104396091621) (lf 675614715459846152) (lf 139104396091621) (lf 139104396091621)) (node (lf 3522881) (lf 557076) (lf 3522881) (lf 3522881)))) (node (node (node (lf 112709673787525) (lf 3219847) (lf 1098960780235522070) (lf 112709673787525)) (node (lf 3288719377) (lf 7379454317788934766616) (lf 1107994367903989830) (lf 3288719377)) (node (lf 122609439662223) (lf 9127075848) (lf 122609439662223) (lf 122609439662223)) (node (lf 1684415537923154006) (lf 693631316616495116) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 1243022086335823893) (lf 837759151358033948) (lf 909811794104107034) (lf 1243022086335823893)) (node (lf 8120639543) (lf 8043681221830785957916) (lf 8120639543) (lf 8120639543)) (node (lf 14564270233) (lf 10335821850) (lf 14564270233) (lf 14564270233)) (node (lf 1153061708849987774) (lf 693632414920163342) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 1286173) (lf 900815593925050414) (lf 108862791794726) (lf 1286173)) (node (lf 12819325111) (lf 9150485872852442087464) (lf 12819325111) (lf 12819325111)) (node (lf 1827033) (lf 141300532723782) (lf 1827033) (lf 1827033)) (node (lf 3195163) (lf 9076870019049658892302) (lf 3195163) (lf 3195163))) (node (node (lf 1324083581899038754) (lf 981896879892283468) (lf 129755928952906) (lf 1324083581899038754)) (node (lf 119310502125705) (lf 9372026953419035902006) (lf 119310502125705) (lf 119310502125705)) (node (lf 62129856929839) (lf 1098953083654012936) (lf 62129856929839) (lf 62129856929839)) (node (lf 3539273) (lf 8187691028) (lf 3539273) (lf 3539273)))) (node (node (node (lf 25840603766799) (lf 3506559) (lf 1062931983619686422) (lf 25840603766799)) (node (lf 16174686377) (lf 8855355973274968883224) (lf 16174686377) (lf 16174686377)) (node (lf 5436448785) (lf 10805673996) (lf 5436448785) (lf 5436448785)) (node (lf 113643749955257345633878072) (lf 134149814779916) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 819742003801809042) (lf 819744752982736926) (lf 1107976775717404708) (lf 819742003801809042)) (node (lf 16711622809) (lf 9371720695450234617886) (lf 16711622809) (lf 16711622809)) (node (lf 1810525) (lf 17247977508) (lf 1810525) (lf 1810525)) (node (lf 3227907) (lf 7453232281387094294542) (lf 3227907) (lf 3227907))) (node (node (lf 17044242358287) (lf 954862087988478004) (lf 909818389160558630) (lf 17044242358287)) (node (lf 466993) (lf 7527172396562072010796) (lf 466993) (lf 466993)) (node (lf 1990885) (lf 7305541231908302716936) (lf 1990885) (lf 1990885)) (node (lf 3260709) (lf 10334978068) (lf 3260709) (lf 3260709))) (node (node (lf 57727112224777) (lf 136350381572182) (lf 15972909166) (lf 57727112224777)) (node (lf 99740291233316286277107722) (lf 9150566947541339553850) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1144046262788145326) (lf 9127657480) (lf 1144046262788145326) (lf 1144046262788145326)) (node (lf 3473751) (lf 130850071887892) (lf 3473751) (lf 3473751)))))))
set_option maxRecDepth 524288 in
private def p38149 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1940358a3b159219cc172829d17551c462d783ad1aa51c3606880088317062c00785750ae20faa25dc6f10dde2f8c19885130dea2f7c242826d03761bcc5f086e5074612ea339c6f10dde2f8c19885130dea2f7c242826d03761bcc5f086e50746189426684bb8cfe2144429870f0e221d9c39b880b02da02cc2ad8127030e01dc99a8b18831715d42b883eb0dde1bd45ef86f317c21c342c68b4f26ae1bc45f186e526ce4dac017802d14ee28ec0dc84d5090a062c5eb850f0b5e4d6402280b70e6e1ce438887130eaa2034088855b17b619cc25d8d70a6b31bbc37a8bdf0de22f8c2d79357191201349ac418b8dde1bd45ef86f317c21c342c68b4f005a28ec0178a7726d64d9c9ab85750ad6062c2195359a69a2b220c5c6ef0dea2f7c24286f317c213540dc86f117c6011405b87350e6e1ce438787110e261d9c3cb87550f762034088818b159201ac5b885b1065e087a0c5c0e70de21bbc5f186e50ac60e8c1c785130662156c0b683850316049c0d68b188e1b4d5c37786f317c21bd45ef86f117c615d42b5936f0b6216bc5b88bd726b21c34219804500ca01ac51d8ac9037609b4289833126ca1cd4387876702da05bc9af84c917b54d6637786f317c215c41d1839d05d64dac9ac470d8dde1bcc5f08bd9099a1bc45f186250dea2f7c9b785af17ae16c45b893570dca0e841cb867f10a61c4439b93710e1a28ec136936504614dc637786f317c22f6426686f117c61894372867f10a61c4439b86f517be4dbc2d78bd70b622dc49ab85750ad64d9c2199365808a019451d81bb26c94dbe9ab8d68a6db4a843e7536b85d20bac5a7802f14ed4da631184b4a6cf09ac1368b4f005a28ea9afc12726ae1bbc3798be10dea2f7c3788be30dca15d42b8856b07460e5c25a81770c462b2433f935f02c2214c2d885af0e222dc45eb87370866019451d826d26cb121405b536384da1214305536186561af29afc3310a2619fc35e935d90a24d6e436886aa6b3049453b470d8aea0e8c1d08065019d074667b8d510e1a07423e5c7810f0720143e5470d8f061c341da53578dde269467d93558b0e4d4e30f85848eb71c5c3ad4027804e002267dc6ef0de62f843788be3073a0e5c1538bab0c4e33ec65f82931a914d461d887c38afa1f0c9a7c85d10294d362b583a3072e05ea9a5c3ab00820ff29a4c6f50de217429a3c31302b94d160cb8156a68715d42b8800b07d54b6e00d87850e37217438d41e38f0e078a3c7c78f25b60ef29a0c0d500114cfe14d81d6a67b1bbc2a38578a6474c849914ab1a67a0c941908ab0a67b2ab41978adaa6770e1433e9339a6321ee299bc48f07c54c5e98b816e97bb158c377931e97a7196c32b8ac917a604c45ee5335871e158c0d7414b82960022999c33d266306fc0bb532f8ab64bdc9868806a65b0cf40df814d02ed21de43b887910d14a060df833706be0e92642c39907124a02641cc83190a0e92995c51d085d186e37a861aa653100c23347b78f6e0e12993c6050bd94c9627e84a2a64707b4103530fa61e0e12990c1cd040d4c7e2fd846c9f770abc7dd531d8e2e204a98dc1e505994c663888852a62f156c3b3886d10114c5643687968feb21b43fa480f8e2a203c2ad53138abe119a3f6c8110fd94c461c292f7261f1ed4986c87910ed1d2642f87488ec321343b0530b861a46b2984c1c1024615c41d25307867609dc1d2411d838204720d4c1bd03514c1624783eaa607344468783a49a0b340c68283a4a6030d7c1884cb3995e32cc1d241238382048a97fc80510c94bd619892f4a5fb1e2497dc84d0e5d1b5637385370da91ec643c87b0a5f31b9c29d86d4a5ef1b9c36a52f58dd2144c1c2816f0f6e4bce4368766a5e30e1441d883d0f754bbe37486ed0b7120e64368838a5db213443047fb90f21fea3f8c8790fe120a642e8828a5d71e1c0ef4817902e15f2974c78b0e9b20cc3a652e78aea15ac004800b08654b96310929ea5c71e9c1dd47d7900a1f5a970d2bf0f09305637985710ad6188c25a84ad18294b7e37f87608e1b1c343e652dd8e1a1e3a96dc70d0fb11d7e0bf814301221d7c396c85f0e591e9e3eb88050f191c163d387050e071c0c00052d98dea1bbc2fc47e3909a1f8a96bc3b50df31f0c37c86f78dee0002961c1c925854b562cc857ca5a71c343c152d1873a0e5c150529980024a640eb473f90ba1cfa967c03b02c20502966c1c925991e1e2be878710be205a966c23b03c54b2e0e482b1256315f4958828aa59315c42b584b4a58f058407252c5a50e1e92961c2b10515206e40d857ca5831e8c95fc85d0ef54af695c92b10af94aee14e864aa5730a54144472590ba1c9295bc3ab0b3a1c0295ad28b0fc54ace2be82892563206c957c8330f4d1bfe42686fea55b02e404f52aba5461002954c397071e0c42953c8050fc91c061ff87e30e024a9637f8000a5474a3c3f152a190ba1f0a94fc6f30dde19b294ec3ab0af94a6e0f186fd8dfa1e1a384c57d103a1c1e384870700014a663bd885d0ded4a5e021821d0826058402c5295877e1f463e886fd8dfa1bee37d8000a527205c948c85f0fa14a269448d1ca51f1c04946c8190af94a2e4268818a51310dc691528790be1e1a942c1c91a094a0e0e481e2850b072c142428783960a1a940c1cd049949fe240826b0b1e182293ec1e50411) (ReplayFast.packedGroup 6 0x1b942ba856b07420e5c35e85a501f103de05480e70dea1bbc2b883a3073a049c07b416b8e1e02a407386ef0dea15ac2b183a3071e05ac09381ad168204b427e8c3e82d71bbc37986f5188e1bc462480a901ce0cc4289857107460e7418a84cd036e0bac06c811310a605aa387c6ef0dea1c3c3b384fb187d1d9e1c7870f09ca03540af815b072e0c4a38cc397071e0c4a387c6ef0dea02a407383a30ae20e7407bc0f7062b048454140f78dde1bd41c785630152039c1d181ad168203ac61c40a98dea1bbc3788c490de6311c19880a90e1e21ac28986e501ee16946b886bc81ef06442ba856b0866268c0c883a1072e03dc18a8c8881ef064437a86ef07420e5c02880f6862b08b45c540f9845a10c45c589a281ef08b45c840a98dde1bd40db81910de6311c2ba857107460e843a980a9150613541758111001e033c522801307d6305a054c57107460e74090885103221bbc37986f5188e1b942ba83a3074230e426480f7148a033c3b3802916d20ba46438cbb0cfa058405440f78dde1bcc37a8c47187203e417480f716d103e637786f5062a2f3461c86ef0dea1b9442886f3188e13242b883a3073a0e5c09280f90e320a9c311867e81f30e7437786f30dea311c2648a0f0dca0e5c00480f90542188c33d40f787460e742b881250dde1bcc37a8c47099220243788c490a2606dc50786e5005e008c60b84830ab614e45a080f700110c5637786f50de6311c18a84c918710c5637786f50de6311c3a9831515060b943788c490c4e214450786e50ae20e8c1ce867b0cfe0494090871901f200223b3c02900562f8a054c8090ee21bc437786f51892144c0db81910de6311c372857507460e8432d818b01f62d0429c855b031e01dc05480cb148903e637786f30dea311c07c8c390cb6062a38cc02500462f8a18ac2e5036e135406b810e83231bc437786f518921bcc62380450f5e2a0c0dc84d505d6269c5e68767194e1d9c5e986ef0dea0c545a087af150606e4507856b07460e5c0bb812702964d5c0048c0710d205341a78719187e1dbc2998190a6af1bc437786f518921bcc62389a7179a189c1958bd3141e1b940a58009180e053461f85050d361ae23b3c6f10dde1bd462486f3188e269c5e6862717a60c545a087af15060bac26a8045141e1b941ce838f01ce03a40c582d10caa19ec428870f0ece4d64578934126ad4d660dc851301ae33ea9abc56b07460e5c0bb4cbd837232f294fc38502221ee43aac8550ea92f662ba83a30742025c0664bd387420e74005821117a52f5614e883897a7002c3d79358862b1ebc37a86ef141e0e841ce838f062a4b9416880fd0012002c9a1821117b10c5618a86ef0dea283c5e9800900162f52653caf10a26035c67d8853021d32363dc838497ab0e841ce821103d52f4e06a856307460e3c06981ac828b15ac1d18397028a05da18ac6ef0dea0c549af8a0f01a6002218ac6ef0dea1bc462486f3188e269c5e6862717aa1ebc37786f526ae283c9af8009134e4d843798c470de215ac1d183a1073a0e5c1c7864d0c3e0824018849d01aa4a7c05c8177062a30e41668c8d17a6329a9b0c5750ae20e841ce820707d62f629afc7af07420e74005820726b34d0c5ec5357999a1bbc37a87af1506158c1d1839d071e01dc0d88b4101d20b340c55339a6720e1299ac6f50dde15d45ee85fea56b06e408980b70e6f1d5442a87368f5f359406992b4857b216c15e87170f5d4ad66b486f50dde283c00447ad90f21eb26b8c39d072e188c31382a1179935a62b883a3073a002c0924d6587460e742b881209aaf0bac33d81131a9321646a3c8110eb1342e68b8d1d079e34a25f0c58f17c133ee198816e984b189c9b04bdb85ca19fa388cbdb0e2235341e98d5097ab3524685839d071e335c1668bd497c71bd43778be30b1630925f1c6f50dde2f8c60b4cf98ab61ce63aa885510151c4e389873899e321e43b74cbd8226214c0b74c6d8cca1e94425c85f109531a60e381cb19e12f7e37986f10b02160c3254bdb8e220f5c5ed4b8b8dea1bc43778b8b17be3122612c59116d12eee5b5858b1775308e6ab840f1ac92f8e2c68b6297c300546374bdf8b662e525c5c6f50dde2e2a5edc3d11ab92f6637a86f30dde311c5418b69182e16445ddc01718dd2e2e2d785b51721268e4d186ef0dea308c3788c27177616c43c98b8a9777268c6a38cf90dde269c5dd829319792f5e1da87cb03a92f56157818a97571c5c39e4b7187421bbc4d186f1184e1bd4611839704622e2c2d88d2c969f4a4c2be48398de61bc430f864a8f2f20e43cb4b19859e0ac40c54ac98f860ed240ac8150af929de01e857d256a0ff251dc6f10dea1f6c2eb49a3934634d437a86f10b0e17424d3c39d072e0a724d1c6f30dde30943788c27073a0e5c3118627054e2eea429c76710da1d4a41dc71310751f6e1d08397044d1e4e1d0839704511c466368c69079e31ba329c857107a1f6a326c6530afe1932339c00b001112ee2ba856b0865074638b8792831733ec311867309561bbc37a8bdf0de62f840c58bd50b1613449ab89a30de22f8c4d385750ad635a42d885af16e22f5c219804500ca01ac51d8ac909760ba417281d08ce71bbc5ec856b0aea4d5c37786f117c61bd45ef818b17aa1c445eb8433008a1bcc5f0858b073a0e5c6b485b116e2)) (q (ReplayFast.packedGroup 6 0x166440d48198b3e1ab496a86a725da2062522c6f50dde29125cfc3a925c64a0a579c6f10dde2bcc5788bfb0d2a2fe25cac84d10612e4694387c4971716bc4d14af38de21bbc5798bf690c31aa494788609707072c95841e3875207240f14b7f81a2065c0834b7187524a525b5c6990d3a052a5b4c02d01392d0e3c381e0963334e41d0838f073a0e5c6828b19260517be36685ee9683065c051482f90be20ba579cc330d2e30d240fc81f0af92bc634f869b02952bbe2f385e501512b7640c929c954b07249754a858102020c5814a838afa4a4c1dd4a4793461bd43788c1b0bc22e0c2d88c1c948b2e7c60985e318211cbe6078b7f0b62303237fc17f0122000437f872e8c87004c132804b256918de31b86430b0928ee13c80ca947317ac2c6866087cf126414080cc87cb0f942b783e6943b0d1436447df890e4ca23eec48f0a2e15e2304c6ed0c111e3e322851f0d8d05ee0df817a8edf0cc435d475999e21d4239ec1370d360a0c8664739899603ac08743db836e0cb4025816e85431ba4285862b0d7905de14a829b1fa504ee00092df027505ae17584d50ab61ce4087414b8e7a2a0c1ed80770de21bbc50e80a9074615ac1cb816b001e02e40048a47054206ec1368485016a2bcc3998177029605140a68879024e302c5a18c430ede0d3c299819282d705ac1ce83970dde1bc42b8856b096a30c43798c4b0eb21bbc37883a3073a15c40928a8502d615ac25a8c31150628741cb8c71197e03640858af319ae1c340bb473d8de21bbc9a68af3054305ac37886ef0ae215ac1ce8397096a30c456e80dd054113463c781e087b705ac1ed8aa519490f6e1ed816b0de21bbc3798c4b015215c42b583a1073a0e5c153873d179e16345b58211005e2b7425a8a8501b630c21edc3db09a11cf60b58d6b19ee1bc4377839d072e2912268c0a90de21bbc60c84810de6312c268873d076e162c1ec87dd102221640b586e5073a0e5c1538aa517b62f3a1edc6f10dde30641d185750742003c0668a47014e0f6a3acc62905430a845e743db8dde1bc41d1839d0ae20494542816b0de6312c054801307b631c451d8c548e7b1bbc378857507420e8c3ac80cd1472291a1edc4d5090a09b40dd858b002602dc1ed873d0f821f7a3acc6f10dde1bcc62580a90aea15c43ac858b07c2306256ec16b0de21bbc1ce8397197e0a9c6558bcf052a32d2286c0d90a1a32f23acc759156715d42b883e0948b32ec153829b179d1d66007816b0de21bbc3798c4b01521b9460c848109a21d645428d6b193e357465d8a3b07b61f74408883f148a182493f826d16d600a45234a458de21bbc2ba85630bb610fc2368c2a947705ac37886ef0ae215ac2568a3a8eb3291407386f10dde1bcc6258c1909a2003c37281b905d604443ac881110b219fc552c16b0de21bbc3798c4b0ae215ac1ce8397054e12d45e786291861291637786f11aca2a1452286f10dde05ac2b8856b073a0e5c1538bcf154a32fc06d8a3a948b1bbc3788d65150a158c1c783a303622d0c5228cc4954b1bc43778563071e0e8c0d88b43053632a4522c6f10dde03ac61d4a3b896a30c24d3c83f0e77204439d483984da1214059416b8de21bbc0b589a7179d05ae0b5828d107105ae37886ef0b0e05ac3c98b9482d71bbc3788a450c8e2f3c0b58a83143a0e8c2b5839714762a949a0817694771bc437786f3189615d42b883a1073a08441f58b6b17c628ea552c16b1506084c03686f10dde2bcc5228647179e1bcc62580a9154a30642c58cf71976073c06b8b6b00522a12552c6f10dde1bcc62580a9005a29145b586470b1a2f3c51dc1cf19ed21ae109807482d71bc437783a30ad60e5c4358a3b02f62e54613816b00a22bca541c6f10dde1bcc62580a907420e749a18d69001630645428211177529161cb839d0de21bcc5524a3981521bc437785750ae20e841ce821107d22dac5f08c1890a3144c67d8a390d7906463ed88510dde15d42b583a307420e5c0bd8a4501a228ec4d1816b0322032c067819715662a0c0044ab38dde064400f810082d71bd4378816b13452a9614e864c95070e741cb829d17bd29161cb856b074605ec3ed88510dea1bc42b183a3071e035451d89a30bae2e2c6448d530822358c27d81570f5e06c251dc5750ad6174c2194a3990e61db6408876c945718742c24851a552214218ac31515de2b7409b8aa4862b0c54596812d180521ae1d083970b0e08c2429cc8719ca058465d48518ece0e5c1d0822701521bc43778c0b16fa16c42e98d2c8f5f115c204477981a61dc630f84a88ecf33846a0830d1a211c5e38b87788e2b32242088d528ba71bd437885870ba508b637a86f11346175c5c5822c8e1f4bc43054315826204ac59e422d8dde0e841cb8c89045a06460c88a2b00a228e20c8c04d009e2aca07ccd091ada0ac46a240a98dea1bbc2b583a3072e0644054817b15e103de0a4809c8153064437786f50aea0e8c1d0839d072e0e3c05480e701ee033c9848a45150603e44d1804d18a6042c63b416b8bae2e2c64440f98aea0644387856b085d03de38781910aea15ac07b842f16e103de0db86f10dde1bd46248513066203dc07c816d03220e841cb8051172208b40c8840b147503e637786f5001e05ac61785710ad64da43b6871510e61bbc37a86f11892144c198870f0322) (q (ReplayFast.packedGroup 6 0x160411383e1146a05145b18b6183d233bc9be8b6096c702e40f48b6118b633a40fc8cf696c32d8463781f718b92d860fa81ff1a112d7e37a86ef0bf528d62b8857507c21bd4378840b0bae169437986ef07420e5c1f6845d0ba216042c38227028a28d405c871125a22d1c5b18b5f16c22d745a585e30c4e35ca51ac0450ae215d41f08077146a1c449bec00b006905161d0839d0422002c05c806f0012051404d4a358dea1bc45ae8b61146a11f4287883908361fa439a537b8bee1b8a9bcc2f30d1d4dde28a84fca6eb326c04c8404a6e709d430b4c9b86da06ba64ccc99193615e29b8c6790b254dbe1b3936b85e20b3a9b4c273019d310e1198c4287fb10dc1fe4cd387920f12668ccd319a20e92395c72b0fcd4d9e9ad87b6a553103c9545365895613942535363855207aa9b0c16100b21c9c952535f810602d282ec0d320b94d5e15b81e0a69f12ac252534d8956128299fc2b71d854cde159828aa65b06b405152f587564bd2995c6790b2d4ca633c862ea63b124430d4e6b8826103c735531b89b6048298bc6030b294c261eb8842a60f17f4140809ea5ff12ac42a52f5a54a35c43f18850a5d7002c01b52b1a56201ba971c3b105ab1f2c0e942d385aa0e2416952df83de2a9296ac3cf07610f361e684b707794ae6037826f25630d0411452a987fe139425384ab076921461e48850a53b0ac46de529583ee3602949c2fb04114a3e05d809ea51720a440a527fa5420ec27e9c3c9078535c637c83b095bb0ff43f18adc9ad718142ca417382ae06fc0b985789acb0acc6724d63863e1efa6aec273049d355e17587be9aa707d40e94d4d856e4a0a688c77707092d3e5a783bc99f70a540eb4ce5852a0a1a66bc2cf198b0bc40804cbf879e0ef265dc0b9006932d61548cab83de07aa654c6790c61329e3838ca58f520a1a64fc197013532260f681e9033a31de17782d098e30a5c1434c5589260332629c80d0f45312e3d582869893122c624485190a20f0a624c27f0c35311e0ff81d298870aa40f64c3f886a0f1a61ec1ef03d130ae12481e8984b08cc61548798466180c2fe486d850e4b040eb485f901e21fa42ec7a10e15215620783b490a310d41fe484da5220ef2422c28b0f561f9a421c40f076120f6303883b101120ce0db93168c87120c321416b837205aa415c1b710a1208e3758d568a1b133c2864811836e4bd239cc1b90e711dbe374876e900b1bac61247c185ea4c1a3d9c2ef26350ed61d383b48cff1bac33f467d8dd619f20b6c1b702d905be0db816e8da31b9c36846d38dce1b4a057c1bb015d02c60dd80b0875f0e9c1d743b3874e0eca1d8c3a7076119ee375867a8d6f1ba435b41d3838e074a1dec3a9077907560e381d4816f06ec05b40b3837602ca305c6ed0c15044e0dc8112821f06e408741118372044235cc6e90d711af637486bc8d6b1ba435a46bb8dd21aea1fec3ab07f90ffe1d583fe87f70eac1fd440187561002303c6ed0c0d1e763e0879c8eef20443bb40018f6600023d5c7b30f551d3e3d9874e8e8f1ecc3a3472b8f661caa391c7b30e451d9640287648e8b20143a24729900a1ca2390c8050e411fce41e87f28fd720f43f547a1907a1e823ccc83d0f311ff642a87fc8fef21543fb47e990da1fa2401c8791005208641988448ec720cc3b1474390661d0a40ec84d10551c9e42687269027217c411471d90be1c72406c85d1085202e42e88208afb20742be455b9026156a404c80d0ab5201e405855a8f7b20242ad47bb900e156a1c2c7bd07091c2e3dd838480031c2c000418f836a063a0c9c1b5032506360da818c816b06ec05a4c3b83964ae2144c1cb051107860e481e083bb07240ee41df8392077a1dfc3a9077d06560da819488df167c23747df8a821f7a3c7c6f10f1d28763788a1c9477070c51d42a186560a8241cc1bb107130e63769362986b071c99f4c3389ae4cda618c48f2655033e0e180ce8193070c06440cd83860332065c1c3019505d60df817482f306fc0bc41b1837a06c20d6c1bd0359186637a86188c2f1bd430b46158dea1852617c6ed24fd04960e08124823f070408f4121838204820f4c1cd03d11a46379869083d707340f541ed839a07b20f3c1cd03cd1b8e37786e28d1f1bcc347468d8de61a32345c6f30d151a263798688835706f40d541af837a06ba370c6ef0dc11b7e37786de8dbb1bbc36e46c98de21b22363c6f10d8d1b1637886c48d871bc436143e783860f9a3dcc51b26591e4610083850f7221543c84c2b8c0610d42fe47bf870a156c98e87be8f6b1ed41c24c27870a1f043df4c1b832e027260cc461078d305e05c8070982703440cb815c9063168c2cd91de88df16648fc44698afa4a2c418425788de1584234425184a20e2c12b4c118b4216646b145ef8b3e17ba3cfc8790f3d302e948877c980f034c16847e58d524bfc3f24c038042026a430c59f0d9a21823e8c00b0e190eee3e883ba8e6320143984bd7838e2f5a5fdc4bd077d1bfe01f86fe87470e8c2ba83a1019a002c06546638cf2198a3ffc7f3107a1ffa5fcc3bb0b362d3a5f1c4fb0811213e419884e83af071c0eb48639066218a5f0c6ad02950a2e0e5828a97bf0ea41dd4bdb87520e9c6a64bd783ae1dee2be934f0ef52f4e0e38bd6979f15ac2b180d509f92f3637a86f1015230f434b8bfc9777) (ReplayFast.packedGroup 6 0x3e63af83a301f205f40a28397071e2bfc18b84bb08061d9c0c586f50de20e841cb8c0517e216d41148b7889770e3c1cb817d15fe0c5c05486f50de215ac3b39331180a2ff456b8695025a339a07cc14501f216040c586f50aea15c42b183a1073a0e3c4118a61168a2cfc0d881ad012a026422b8b2d268212ec00583e304221c445b08b5c967f1bd43788b3f16da13ec59b86951a812db637a86f1167e0e5c1c7831719ce1a5c5934b4587461d7a57fc397071e13ec06a934694c3051407c858103161bbc2ba85710ac60e3c054814b0b5e16c44d18a61036206b422b9341097601a400583e30e222e02530c0a9029616c40c586ef07420e5c1148afe90470e3c1cb8127062e03e42b181ad0ebe1bd41d18767164d1cc639880908ebf05145a284e510462cb421a80f914c201dc6988455266a08cc3b38ccd19c200fc3af4b459046101a596c4fb080d208e0a2857f0806208c06a84a89047051420180f90de21bbc2b18397071e06b418b876714c235046708ccd02fe208a559cbdb0bf634c2530cd31028a117464a485396462c540768a5490472c9459584338d2a2cb20a2c397071e2f8c18b8be30ece05121d1c6051a5105160c581451a5908b66a087db17c234d20a2c14525ca34e46a0818b0dde1b34054814b0b621e4c5be4145a5b234c207cc397071e034c07c8be3078e0c5c11687670b02062c2ba856b073a0e5c202800925ce10cc6b48067008a0a742ba857107c6062c37a86f10dca1624388862317ce2fac0a28bac845b03e45f183c701a608b420285750ae2062c2c092e707c60e3c1cb83170ece0024034871116e508b607c818b0aea15ac2198404828b2b2c53c85b1065e035c41540f981a616042bf84a9001213ec2ba85710ac60e3c6a580f908ae0f140d783eb004a040207cc57f01a6129432386230b0212a437786f30cda002420184fb03161bd41d0839d072e0e3c559831704521d9c0a28209059e040c6b48c4116de2de45b98b450b1e03e20a2c3970742062c114858100122acc2b593310dea15d42b1838f028a2f740d783a3045905161cb83a1031608a42b593310b02002437a8563028a4dd404b822d820e01cc0f28c41168a2ab45bc8b730b1e214a0a2c3970742062c11485810de60e740f48211028a00840078023188208b45b68aad16ea29845bd8b73036e035c26386571045352e069857f2592129267fc22900d9303e2ce8adc981b1bd43788c0d0b62303a67dd2df006932060e6858498d319543684c419a5a33bc10e8c80982b0f241e28d0a981305ec0aa4bed9ace103c6ad4bd580164d025e7c6210b092dae167810695e7062c69645bda51616f251ac40f1a2d285e3898774927307dc0ef418b9272334c0c549399a16062a38cc29b03a9062e0c58d288e034b8c677418ba5ca062a349c1f703a64b840ef462da5ba209a0c5c18b1a81174e1d587008323161c2c2418b8d26174c51a82330dde0e841c78d231a720eac2d1862d1a6a285c1278d31039a4e040548ab303224d0c0048bcf0e322bcc1e384350bde2e545b5858d0cb64a340c581e512712dae37986ef18822bc46044a178aea15c41f085872692102c37786f50bf210d42e98d230b460eac1d0839d072e0e3c2308c9526961f8c98181cb251918b62e98d230b460eac51a86f50dde19e450b86cd1a6217e421a8b6b049232540208c690ba6348c2d183ab0dea1bc4946881b15ba1f8c410840b0802174427286950afe4d343164b6b886a0e841c7824d250a11842be93971a39285e33c85d31a460eac51a86f50de61bbc1d0838f142e206c2be8817109e1f5c40986610b2e0aa40f78b6b0bf210d40f5824d08c22f7c68e4b6b87420e3c0f5824e8fb74e0469846938d262f5469a46939a7219e41d0839d072e0e3c68b8c151965174e9cf8d0b0ba64b646b945d3a73e0e5c1c783130fb615c42ba83e10de21bbc2e98b6b17da1a4c5f545d3886a4e7c68b8d4b1abe2f7c3e792bf25424e542e986f50de2175c1098cfb19fd35ce3ed8d410b3e34c25edc6f50dde0e841c7824f049a11742fc47db9a2e4e7c37a86f11ae6175c2058bdb19de342c3ed4d73a73e2f6c1d08397044e2e8c21a8d1d1a1635ca32fc6790cbd4e860bf8090a73f28d49cc83a1071e094c9cec457078d4e6e3e581d6a7331bd437784550bf14e5e3eb8bde8fb7071c9a845d38dea1bc469a85870ba2109c3ed85d2a72b102c1d8486390c61aa29c9c23b03bd4e4601f8706a71f167c40f538d8f860eca9c5c9331276178c48f4b5f92e217844b440fd81fa06b251acb5f146a34c29c4d35b0f792c6661c89a71071016e0aa805b013528d651a92e527022c640f685750ae20e741c782cf05a207340f480d3078a009c1f54bd58b0e2f529c3c1cb0af94e161578b82a7071e0c1d853819a821b3469c4bd5873a0e5c5ea4d6d9ade1b346b6537f8bba15f29bec77d250e0782968c8130b2d49fe37e81e09ae733bc0e38a829a132f7c522c7230fb128d668485710aea0f845af8563146a11945224d0996be34c25d1c427080928d651a85710aea0f845af8d31148b342c5224ba18fe621f2522c6f50dde29145778ba10bc22e8a674c3b11a2d31be1e78c5a98bb4db45ef4a35946a10d46858d171a3a316e5ef927f0f9d2d8e1e79350946b158c2ba8b5f08da1bd4378857107420e5c20585d70ba2)))) (q (q (ReplayFast.packedGroup 6 0x79a5b3c1c70396440a5b2c5470dc12d8639187cc96bb0f441d84b438a8e4dea57ec10b00392bee2a084a88ccf0bcc9bc86910cce0642579c5490a9618023cac79f0f292bc625683b295df072c6874adb88160ed2559c31302a913461d484d09513122c2fa82750c312a061e7859517be1f5c4124a7f892a18523a7c0f5077e1d3c3ec4a778bf6180462481e894cb000c38e9287003a078408482a9020529862d184eb0801291e1d592aa94874a1c94883bd0cb60782520c1c9055e49fa51bc0b90016158c0378a3586824cc2423c5f9012e17ea40cc2f30d211f7606987db8c4212923e0c2fd0d211d9e98a821e8df3138417f81248c5b07e42cb862d03c11bd626f81028de7138409046f186de17e2377c5170a3a129a2bcc07500de09e406641738e5a30fc04840a9815205ca2b8c0a90fb90e9605487c0874702a4940431b815215e218cc0a907490a9618c838706350a8e152839105450e8637c83b2815315c405492d9086a4e646a08af30b3633bc68e81c70752205c9488d0b17bd0e7621a8408845b102c0c5c435080902a60548621031634b4054861f0459086e10d8b3a872f04b456d438f80721c1a054c18b015234b20a5cb9b173a1a545cc40f98f06211a054c0a90ae203e437a86ef0b0a073455940a99a820e740a58695074602a20a5c5db02961f6c6a0839d15e2166c37a86f30de21bbc1cb838f0cde0aa41898c05138e18145c18d44873b35041d0839d072e0e3c1898a352606072c40c87671a8215c41d184fb1799206635686f1138e206251ac39701f21bcc378839d257634d2509c3b30f9607524f0c58d03a9268e1d38708904724dc49985b112391b9637283b48fc3205c4098d6a8f272b84598812b17dd1dee5448afd02622bea38ac0b9006515c62b88d408e031c4c3b546e5838e1f0a367c2eb09aa19f4323c6091076215a2dcc1c9168515c60c58d2d0ae203e460a8d230b460eac37986f107420e741cb838f1a6a187c3248d170956103c1d793030f064e1a2bac1f903bd15c69728d29182a348c2d183ab0de61bc43568d390cf2284c40b881b102620842cb932903161bcc37883a1072e08a467781cf172515ae30489a7016913460e484bd056e1342218c2af050d086e600812b15d903e607c821b1a4508c601f93a0811f1cb4047421b8462345c2ba80f90ad6062c21684311a5a1bd4377821b0bf617e42b885b9001635a45ec8c650c8e1b942d88a7f0d9e2902372c6ef0dea086c2fc85fb17b215d407c856b031610b437885711502290c367c01307d63032323cc65072e0e840c58229146e299400980110e0116e62dc8581268116e6218818b1a5a33846a0804309d633bc0e392b68863062c51a8d2c846316e41d586f50dde086c2fc8435046235bc2d18cf7190e071c53b4231831603e42ba856b086208c43238d408463062c1cb83a104621bc46208b888c8f168c07c818b0aea15ac21889a30dea1bbc10d85f9086a1a541fd87e1257e062c1cb83a1046203e42ba856b08621bd43798cef18822e145c3858d03a516e61d0839d072e0e3c2dc84131906103c2dcc18b0e29086e07c821b1a45158e0058c16882b071c20a4417a57e075220ac627082d086e0c58d2d043610546aa421b8ac6181410d4563882a354210dc57501f215ac0c5842d104628d410d44178ef6075220acd311046103c2ba80f90ad6062c21683a30437086c1d0839d042203e40c586f50aea158c1c78b851882002c60b846b04a6291c5778ba4843734c457983a30afe1bcc377866d0aea03e437886f504361bcc622814b15e6062c2b5842d1842308c32b8c36843734c457983a3015229841d5857501f215ac0c5842d04362bcc6988c110dea1bcc9728d6d082a0eac0c580f918221b3434a8cfd1846071c20b44159ab62fb460f8b65082a16441d84417a5460fea10dcd3101f2062c37a86f10aea15ac216821b1346105c2f08c20843715d407c856b031610b4698821b087a10d45ae8af30ae2158c1d0839d072e0e3c20784131932320c1e1934307d602e43c98070882f34c4579857501f215ac0c5842d16da086c1d5843516ba30441e183c90aea03e42b5818b085a1bd4674841593c21f0a10dcd31086a2d7457980f90dea1bc46278cf516c2052c2f0853b16ce0f0c1e48d4f1ac21bd4378857501f215ac0c5842d1842105420b86f3188a0ba460881fb0b12086c255864707662f2c3e381cf103a16e210dc6230de21bcc37a8c45141a052c3728c2d0c9a1334146880f0ab6216433d86cf17ae086c6134b6195e634c407c818b0aea15ac2168b6116db17845c54b618316162469880f919ea353c1d385750ad6062c21681c7086a2bcc60886f50de635845b085b516ca307c2c8935096c303e46a78cf516ba062c6988c11074e071c37986f1102a2f5c950828d0c9a12ac7e983b296bb03e46989289072e0e840c5822901f215d42b1846515e61bd4378856b16ba2e3c61485b3085a30725aec3970742062c11480f90aea158c2328af31a6215ac5b085b516b92d861cb83a1031608a407c85750ac611945798d310dea15ac5c685af16bb10b4523446988d217ba5a2c81b167f4abc1434aff8f060eca530c0f91a45208e0c587928f0f163c0e9475f8b1a0b5616a83b28e230f3c54144bb903a16ea18bc1c90f0e4b3207cc18b01f234b20a2c3a90e11) (ReplayFast.packedGroup 6 0x139c0e181b3037e15dc1cf880f10b2186c33d86b10f7e32640968a2504da2b5a64cc1c3037a28b41368b2686f315b41ca86c9072e29542b2838d0dc2176c36f865519320de256cc1bd037e2ca40968ad8872f06f40df83969933070c0df8b39025a0d645128ab5090a17cc56b4b39838606f4516848508f22c9c2f88b1e94ab06f40df81c1149a04b452a437986ee0dd41bc84e909ce06f40d981bf0aee0e7c26a880f10b220fc30d867b0d5a181c593812d15ad0c1e2b2838d02961b842ed86df0caa15b41ca86c9038606f40d98577073e070430d8aeb060e2c9451e8c0114f62ffc5fe86e906620bac26a826d090a32645d5875b184e06140c08aed907205840874307838606f40d983070616217c0958b39167628c46578b3695d7070c0d981bf03822b545768aeb145229445748307061632be37482eb09aa09b42428c271933216c420867b0d5a181a64bcaeb02562ce252cc12b0a262cea42fc1bd037e070452c812b14a1052e2b683950d92070c0de81bf0aee0e7c18a8c8f165628f40a5885f04da326242fc1bf15aa15b41ca86c91802144c19881bd164a14fc1ae86e7036615dc1cf885f184e220497b8655192e326630d8bfc992f06cc0e08a7b038628f42b9839b090a1efc26a868f17fd217e0de8b250a7e0d740e08a7b038628f43738573073606cc17582e317fe2ed464b8bfd090a1a3c62b865517ea4bdc5fb84c510bd325e2bb839f0c35052e2b683950d9206f40df8315191e2cac56a8c0106622c9429f835d038628f43738577073e176c30b8bfd0bc609b4242814b038229ec0e18a3d037a2c940d9839f071a093c1298077192a2f440f28b5500220b9c05a87130e15325607482dd1a220652647c1bd037e1a7c34b821a965706f40df8695072f0e5c59547e58b42010c18684eb14c21b343f24c8798921f645ef4c83902a203414b86310cb62d12635cbeb0635319e1cf8395037e070c67f4c658a364cc251ac51b1469316e6208ba4969f0ea41e78b4e98b3032c97580cc98af0be43208690989f00fc0004c4983920002622c2cb16e931061e28489078d16ae2d5863294770cec14e45ff9476123424c85fe8c3b18740c84c37868609bc1134c2d880e121c2044c2987ae07fc6238595172f204c3be4b4b89161862562c22b128d2af60019344956f152c36f4ab387620fc45ef4aa98b322052372c3a70dc92a4e5ca932694fb000c0374a79843a074a531c1c30382002c0194a5f872a0e341894a5787a22a0a3d3c7a717bd293e0e181bd08ae0272513c6ad095a0a6c319497983ea4b8a1f1ca4f1926289c2b981c3037e0e542bb839f09f6337401d8c7f1a2a295c114842700de2f7400583e312f204a252bc1c3037a06fc03984030139293e513803f09f63372513ca27037a0e340df839501aa2aca51fc1bd038228be0698100944f34840218cdc87f71f8c1fd4a218d5a16f24bccd1b07a23182094c00318fe002c0948caf038606f451781c1144206fc513839b072a0e7c1c68101147e03ac6618c57199e307c0ff8cd0917b1d5464647018a7e0d740c94129995e34546768c7f001631840e081bd12f2295c0df8a4f18fe22f4094807907360e5454983b30f8a1f3438e8747003a038c1348329039e298c0348a7d0a2211fc0b68701016522f6001800b14be07040df8a4f117a2bbc53c80dd074129e61cd8395038229e252fc1c1117a2bbc6338cf314be0c0438387a90dee1c6c00e81ef03ea341c0f582a91a860a4c1424a9381ba29e614e8a6a94bf07040de8a57037e293c0aa8a790256338a4bccc7f0016000c5cb8a9318ce042c6678a5f12f20a4c6a14979838206f407f82a915de0e6c1ca8d43053a25e46534a5f800607040de8a9318fe002c633810b199e03fc0088b970ae615941cd81c3072a15dc2b68a5f1a860a741498b09169601e40f2809b19312a4e0018c7f00162a4c0088c6095272e5c1cd81bd037e0e7c0e08c1f15262aa41038ab703ca03fc56280e919912ade0df81bd15262e5c1cd81c3072a026c55b807f192e0a741498abc972f0e6c0e181bd037e0e7c0e08c590216004466180ff172e2a4c554820703ca026c6168ab6972f07040de8c590216330c07f80110736070c1cf80d718522d2c584820703ca026c5cb8c2d80fe323a614c39b072a0a72611c7050515308695092bf0766036c0ea4c1f81b2035c5094a5f80060e6c0de839f0382341c6338cf3040e32dc0fa8a5f021604046674c1d87ae0f3c6354bcd85ea2f325f0c3d70cf20ecc5f08596982f065c60980d102aa08be28d817a845708ac1c9822e982b10fc1e78bde87fb16841fe4c1184da1214304473785d61354088873701693036177827103ca083a602c2eb0cf52fc62a581b097db15142544beb89ae0f125f3c55d0ad211aa3c7c33f0f1d2f863c1882497bb115c2024bdb88ba10125ecc4ad0766038c3a387cc979b0bb40f54835858a07b230ac48b0c291cc6398883497970bc40f54ba587d60f125c6cb8d174a10f421f9216974b489421c921a973b0dc42a581ae973714643644b9386d61b825c7c3d118b52e367958f23086e3c925c5c5430dbd2d0e1b78b4297130dac36f4b878bf2180413a861a970b14940bd4b818a4205ea5bec3d707612dee2058b5c96f3125430c4b75849207b25b9d21907a2482a5b7c3b316db12b47de41e783de)) (q (ReplayFast.packedGroup 6 0x4141cd81c3037a06cc0df8577073e0e340e089b9164a29ec51e81630702155c58a86eb09aa059c2c387f5062a0d7429f818317fa18642ed818117e62a245cc861d04be01fc3858c950f422b0c11f81d9059d06060d98159037a2c940e18a3d038229ec2ab8b150dd613541c08163037e04140b3858713721fd418a835d03062ff429f85530b4a11e4040816904ca2ddc2e3821b0a26203c43986bc82d31c2c3df871302d202ca0b3c1c114f6155c58a84d50dd60e040b181c3147a06f459281590366059c5fe826d090a060c0c2818106b20d5439b8b9903122b0a0b3c1bd164a05640df8577073e059c1ae8359062a2e640b5c5f30c31059e2ab8b150dd60e042a98163038628f408285a5036606fc2bb839f0c32059c613816b10ea2ddc0258c8b00e6171410d85130d79059e0e08a7b0aae2c5426a86eb0aa6058c0e18a3d037a2c940ac81050b4a06cc0df826504be2ddc5cc81670b9217cc10d8bef062a144c35e847f0a7e4e222abc57307361a4408285871372325a1c0c55302c6070c51e81c114f606f45928159020a16940d981bf07020b7417582e315862c545da8caf062a14fc2ab863d0c82086c5fa8513099e036435e882b10e6012c026880f16ee1e4c24285c917f9155e0e08a7b05d62c5416e8ac30ae620622a9c1c114f615cc311855305ba0bac56188191629154e2b68623038229ec2b9855301b220e22a9c1c3147a1dac5bb826502c6070453d81590366190c2ab855309aa0f6c58a876d199e0e12321c1c3147a1dac5bb804b04ca070453d85730aee190c5f287690aaa334495a4769838628f40e08a7b0ed62ddc02582650c46058c0de8b2502b215cc0d983db197a1da43b680110eaa2d5408787c103022c54375838495db15cc2b684b4907312d45fa476b8c4615cc1cd839502ce086c3488b150c4e20e20b5c1670436144c0e18a3d037a2c9408285a50aca15dc0b58bfd0b922fbc23f804d0ed61c4c3f580b3083601dc03f808107da2e645f985f508d51dae0e18a3d020a059c10d816b17fa17245f7804d038229ec1cd83950ed64d6441cc2a7176905ae37481c3147a070453d81bd164a05642b9839b036605ac3488b1482cf058c0e18a3d038229ec08285c70b9e2ff45f7804d0a22059c3b5816f15da035c5da4167838628f4242826d020a16942b285770e261fac41d88390836181c03b843d07da176c2358bf282c70564082837b06fa0cb40b3832902c60cc45bb8bb51802171c5fe8b37038628f424281c114f615cc95a84cf09aa2fd462b8b14966f070c51e81c114f60e6c1cf800f002208445aa4a8d8d7a11fc9c4470f84da121438747f9837e070c5148ad502b20414132826d155e171c57447f58aca0e3451586de8fd3171459547bd88fe013435ac7bd0fd2106a055c159151a295408286230b4a070c0de81b3037e237c5128a9117fe14cc18a86e70d6a18ec31e8ad11576140426782e301b633042758cb9095e20bc3fc87f518e61d6c3de80ab02251ad60de81bf15220d74299857307360e5c5958505166e1ad2546c1050c4605642d28573073606f40df8131026e234c5ff83150d3e14c41a88a8d15460c9435b8b3790d24c3436886550d1d2a360de81c1037e292431d863d15322a3406d8cc095d306f40df8ae902562cda679c1bd037e2aac0958af8992f28ac65b4bff8aca0e3430e86de962b056458a8bfe843705640de81bf04352f46963873f0ded2c560de81bf192d2b0e0ac81bd037e2f4458a812d158533be406863299d318842544ce788ba1022671c26d0c0d20f613684851079338626a8d568ccb1b34332482f884e101a2f5c82f0bd528862cd8a20967b0bac26a933a886710cc34d8697167910ce2198b2482b306f40df815919b904160de81bf02b2041466e4cd58b3a1c22668c00f07d522f63ad8bab11792c8e2968b2295db0e6c1ca82a68313003c0088c0d16a9060e0c1848504da1efc1c2816502d21cec6a3883902fe043a0c1c26d030505ae13684d505d60cc40b581838312061c0c183850e76351c576416b8662144c242826d09aa0bac3df855b030a06045d5883902c205aa667c1bd164a06fc1ae8355062a32bc5e84ccd9a8e1cec2698bf69987132c59a4853837a06fc1a58351162e32bc18a46b185ce09a400883850d621cec4294cb78ae60e6c3474caf8ae60e6c334868e820b041469e4bf78026120c45ec11310a7058405b4801801e0842358c01104d213a645e8112860f011405b42bb8c822b920a5c7b50f5a0aea082c565037a06fc1c681c102961b7c1838669020a13a4358885f100204ac5738ac701de3322400c1bd0382041458b8b3501da3322358c1bd038215b41ca86c9038606cc0df8577073e2c9451e8c0115aa29ec5fb8bd10dd2144c19884cb0a720b741aa861b17fa09b424287be89d315941c686df0caa1b842b683950d9206f40d981c109ce13a41bc8a55072e1ba4358812d1672214c59184cb0d67201c3fe84be8d631ba40de81c1020a070c0d981bf152228945618ad301d20b741aa84cb097e335440087fb0d661d6c3da87bb015a04421bcc1bd037e1ac2183c14b0ada0e5436481bd037e0c1c1bc86b1826e04c434d8aa286f315941c686df0caa1b840e181bf15b20de43588b39025a2894242847915ae17c456746b194aa1354175856d072a1b241cb86e909d2) (q (ReplayFast.packedGroup 6 0x9941368aaf15d2170c0b18b150d2228ac3474163815e04cc0df81c3145205941348aab04be2ae41bf81bd153a0704528838d09aa058c08880e701d21ecc5634163815e04cc3fc821b037e070c5148265155e04140ac8ad504da2ba42e48ae10a1e11fc1be8383037a2a742d281b30ea61d549ad88070d7614f40b18ae282cf05fc0c38cf9022105960df81c3145209a41914133837a06fc0578a9d038229440e18a2915aa05641cd839f02d206240bf822106f60c7c5608167162a135409983db022104ce08281bf015e05a40c48077037a2a740e18a2900fe2ae40408ae308662b54110831f1582059c58a815906422abc2e38ae9062a04cc0c38165069e16943a88757261a20ec12a860b0b1a33ca110c1bd037e05640578169031201dc54e81c3145201fc55c808115c610cc18a86e70266061c0bf8ad5069e07045288573073606cc1c0843b162a08843da8c8d261a1d5436881110caa133c346863b15c910ee26a82eb253d10ce1cf838d0bee094a1c0c1bf015e070c51481c1070229421edc00f002208445554255837e0e7c1c686d10da619642ed8ac703ca0952099c1bf015e06f454e815902d22b5409988ef11da041457783950ada0f6a0c4c169037e02bc56a8159037a2a7409988ef11da041457783950ada06241edc6c70b0e1fd418a869d0e1106260e081bf015e29440e18a2903120e06008832395560aee007839b073e08420c4c1bf038602bc5148165016a1cec0de8a9d038229440c48b1505761cda0c4c169037e02bc56a81bd153a0d3c0d9822118a20e1418f8188861716fc2c24221838206fc0578a5105c606260b38ac082d305940df80af15aa05640de8a9d02660d3c0e18a29043605a42a7850f0312088418a830b070202d43998323261a31a21c0c1c1037e29440e18a2911de2bbc00983759ae23562191c169031206fc0578ad504360c9437481bd153a0d3c0e08a51020a16942b9839b03661cd439d935b070a1adc17586230d1a2c52185c1bd037e05640b48189015e2a740bf8a3f19b108860df81bd015e2a740e18a290aca0e341108ae3061601fc55c85f70dc10c2e05781bf043605a40de854f15aa0c943748a9d069e070452881b3192a2b1c6578b1505d60e143bb8195057703ac5734221837e02bc10d81690a162b940de81590a1e1e4c2a78ad5064a1ba40b28a9d069e070452881c3145206cc0408c95158e32bc58a82eb0e161c4c3f980b50166003c009804515be30c461983ed076e11020c4c21b037a06fc0578ad511da05640828565071a1a5c35783150dbe18746994169837e02bc56a821b064a1ba40b281bd153a0d3c0e08a51038628a40ac81b302d21a5c18a816315c6020429e8c9519c22b1c6578b1482c715941c681bd037e056410d80af15aa1a5c18a86df0caa1b842ed88ed020a15cc1cd81630c3a1a445754169837e02bc56a83250dd205940de8a9d069e07045288159020a16942b9839b03661aec434887310ea4c3461382dd05d60b8c5638b15158232bc18a853f0da2203c32a84cf05761a320b2c1bf015e2b540de8a9d069e070452881c3145223b40ac81050b4a15cc0d985590aaa11fc24284790f262ba457185c90b8a086c55881630d7621d461382dd05d62b1c3338b1482c705642b281bd037e0e3434b83150be21b82057c159020a169457781c3037a058c42f812b146224440b4818902ca0dd4185834d10a62c5426a8221043629643b7886f10e221d43aa87130646044c45e811102c211e437f80ae864705640b1812b037a070c518885f02d206240b2834d16060d2c1c08b16844305640b1885f025605a40c4816510a62c5426a81bd037e0d4418a834d16060d2c58b81c314620c8c08285a50aca06cc2bb822115d212141ed877b0b9e2cc40268511086620fc39d87ed101e02cc20d843b00ee0fb459985f708d510ce0e181bd146212141cf838d0c16338c2c685db15f210760f2824e87b71214025821f0f361cec05b8381801e00446068af8844306f40e18a31037e17142e38b3100e6013463f4189838606f40ac8163025628c408281bf0dda1ba45748b3b0b8a171c5988073009a31320b4c1c3037a05640b1812b146215941c6825f04da2c0c5748169030717cc3704169838606f40ac8163025628c41368ae9020a06fc132877b0b8e086c2198d3c82cb06f40ac81630256217c66181bd02b2058c095885f020a16940df816505ba0bac1718b17162a2c44657831502ce086c52c8c8f0ede21a498681690a6e2cd20b4c6d10caa32da0b3c3950ada18f43634165838606f40ac8163025628c4191885f0ae606cc2bb870b184e1edc1c287990fd620ec43a92f31a8e333459781670d6205a40c187bf02ca3344089418382b2058c09581bd038628c419181050b4a15dc1cf854f0306181c57486190312086c35d84330be217cc5428b328313070c0de815902c604ac518832310be04142d281bf0b8e17143bd8b31009608841ed8c1f0839060e0de815902c604ac2b281bf071a176c59a85370dc20c520b4c1b302c60c8c3db8167184e21d4385883b0e26070c0de8159025628c408285a50aca06fc1c681690166153c025804d0ef61e4c2e785c904362ba435d8ce3086606062ed86e082cf070c0de815902c604ac5188323020a16940df847f090a1e4c57485c90ef6012c3b3416382b2) (ReplayFast.packedGroup 6 0x6f40df88d3072a15b4282850115462a640c0c6370d8d05a60df81c3037a288c1cf838d02d6181c0b2ca870bb610720b1c1bd037e056409a8315015602bc0568131038204dc52484d50386288c37581050b4a15941c68163108205943bd832104ca059c2aa85050a062a8c54a85c5153e0604303416790ea16940de81b3037e156c35d8133154505960df81c3037a288c0d981650ab611fc2428a950b922a7a0b2c1bd037e059a0b1c0ab02b202bc0568131037a07040df813714920bac0e18a230dd604140d981650ef6058c0b3c5050a062a8c2e78a9482c705640df81bd015e02b409b81b301561bac09881c31446070452482eb02ca1dec09a831509aa04142d28565071a058c55185c7153e060441e41658642099461341638156056405780ad026206f40e081bf026e292417584d50386288c37581050b4a06cc19286bb184e21cc1368265101e2a7c3bd847f0b922a5209ac0ab02b202bc0568131037a07040df813714920bac26a81c314461bac08285a503661a7c2988351026a2a8c28283250d7621cc43a880f184e11fc2428265152a2a7c2e4877a826b02b41a880af0a621a7c0558159026206f40e081bf026e292417581c314461bac08281b3026a140c54a85c50b9e2a7c3bd826d0642309c44086d10cae2a6a09ac10502b202bc0568131026e04cc1a885310d3e02ac0de81c1037e292426a88d502721bac57781b30f764c3440186d309da16843844133837e070c0de8a2308fe121454a85c5153d02b605781bd02b204140998587015a04b44809352815b05640578a5515de070c0de81bf144a2384548813502c6004c056850309ce0dd2056c0af02b206f40df8a9115de070c5128a5502c604d447087070026004408281330b0e237c3fa831506ba14cc31180ab05d6135437585a5036602b40b2885910b6203c613847f090a2b3456b85c90b8a2ac20b2c82505d613543758aef036619fc2ca937f107902b60df81c3144a05640578a5502c6004455381bd15220414099858711be1fd418a835d0a6602ac26a86eb0b4a06cc136826504be02b456b8aad156a1eec40785c70f5a21cc1cb88050309058e0de81bf02b20414099858711be1fd418a80af152214cc0e18a250c4602ac52a82eb09aa1bac2d281b302c6059456b816706fa099455685c90b8e2b34546839682cf06fc0d98a55038628940de8a910a66059456b835d031211fc0b487e91599059613684850311058e0ac80af09ce34f2099c0ab02b202bc52a82eb09aa1bac08281c3036606fc0998533025a28940b18ad704da12140b28aad02ce06242828503072e173c5664167815e0564099812d037e29540e18a2500220aec553416582b202bc0b28133025a06fc2808aed15a105960e181bf015e0564099812d144a058c56b848504da238429981350156295417584d50dd604142d28aef0366086c41e87bb0ab6203c55387ad175605941c2832702ce061455a85df0e11059e0b380b4830b06fc0578159025a238409a80ab14aa0bac577839b073e003c1078c0d0e0e076456187a901d20a2415c4165815605640578a5509aa070c0df8133025a28940b18ad7090a1bac29981b30ab62eac175821b154e09b40c2835906aa02d455a8ac3001e30320b1c1c3037e02bc0ac8133025a289429980ab14aa0bac26a86eb020a15940de81b3071a08840b2855b101e2eac4398163155a099412a8acd0b8a061c1cb8ab10d2a1efc18a83590dc217cc55a4163844206fc2d2839b072a171c1cb880502c509560e181bf144a15cc2bb8265009e02dc007801307d62b2a0c3c2210b4a06fc2e485c515621aec1cb4165815e0564099812d037e070c51280ab14aa0bac3758105037a11fc23c8acd159e1724556816504ca0c541ae818702d108860df85050a060e5c2e28acc84370044134818982ce156c5d580b482d3070c0df8a250b4a06cc2aa847f159a17242e28ab1072e309c43a86ba826702ac0ac80af14aa0bac0828573038606f40df856d145a2a440b48af70022086c0c4847f090a2c7459385c90ef60cb4025850d0265086e0de816915ee02ac0578159020a15941c6821b16721b8210dca55037a070c516801104d206fc548850705d6135437585a5036622f4420855b0a5e2c7c0b58165164d05ae2c68c3882d306f40e18a2d02b204140df8577073e05a464c826504be1dec58085c9163a11fc0b5818882d302bc0de81bf1522141c0e18a2d0156056452a82eb0dd604142d281b302d20c540c3818908fe121423c8b1d164e2c7c2e485c515121dec1cb8b01065a1aec1ad93668313056405781bd037e0c540c385311522141c0558a5509aa1bac08285a503660e542b6880f10e61dbc3638396830f0e542b686c7165505a605781bd037e2a4428380ab02b2295417584d50dd605a40de81bf1522070c5168573036615dc1cf8187164e18640b285db167217cc58f87bb0ab62c043f88bab0eb622f4041844517ee003c1db83e91635061e1cd81b3073e12142ad8801117905a60de8b23015d05962bb839f0be21862055c0af02b215cc1cd81bd015604b40988b290d2202ac0ac80af026204b40de8b29020a161c0de8901192d04ce25a8b20815702bc0ac8573073604cc055869082c70a9c55d4133837a06fc56c8137154102be0ac81050ae60e6c0e181bf015e23b456a8a290266))))) (q (q (q (ReplayFast.packedGroup 6 0x1f863f08b0f01d229c2355cbc1161a03bc7604553884e2e8c36983a70d56154c2828f228d5710d436983cd1e1a0f3c1438f530d561e8a3fcc82f09de13ec27a8ba3084e1eb425a87f900061234038806f044a4cc23fcc3e10636298c5db8c1d19391fd625e8f551e963d7c1e7843707991fb65dc8bc5177e04cc1e78f410cf23d0a3f4c2f102411f8607780ed14a51f06037834100e11efe53780eb16191eb625287ad09511ef61b681b08f77155440a47b384e60332369c6d31d6e0a4c79647ad8a2a12d23cdc21300e11e660ea8795967e1dfa3c9c36f0dc11dee28c86c28e6b055427e4715844a088c18c46b5891a11b2358d2d30f560f2a355d2bf101a07540eb863303de084c35581e91512175a34fc2950795182e95f92a1101a07541d985910c61173e62986328b931e042adc7a9079707540f79363050d05660ac83cb0ab617242e7860b095a3d742cf8f648c173ad42cf8eba8b9f12ac1d3857f0b9e129475b80d31e5a3b3c2d5c2930b55173e0e384ab074e15fc256881b255e12940c484311d51156e2e78ef28797156c35883cb0ab6056434f877b0c151ac60ac8f188c1705642ad869f0c160f2c0ac855b0d3e3c440e386b08c17182c782469f874e16047718ef11dd607242d0857d103e1e0c77681b31b12002c9a08ed503920e9c286455b82b23b942ad8f190d1b167c78f455b8ef616242ad8f108c870f441d9460b9eba3cfc7a88637052a3caa1e5c5a11e250b563c081d4856b145428e840682b33c6c77282d502b215fc2e484ab095a0ad40c484a4856b15fc1d382b50949056678d860b1dca05647888f1d07963be2286c04300010f2e1e283c907661f144098f1503ee4caa16ac68d02b33b94305875102b10ad60e380d51d523abc750843100861c1214cc723104d086e2248421080906260698e9e82b3190c1e5855b0a1a05647a981f7079e0ecc3e288130435056678985a50bb63c540fb83cf0c6e1cd416a818905320ad40ac455b974610d42ad83cc8a1b3d8c7aa87930c6d0f3662e83b287973c6c34f87950aaa0fb40e383a7103615f437288210fae1e0c28683cd076612e41e586d30e2a18cc6518ca10a1e1ad23cacf590f2a166c7b347958e2a1e4e14d8eb88c873c247838f01079e0ecc3e4882119520a6c752450d8fae1e0c286460b8c86182c77287510f2517262e48f068f273c4478986b70ef7071c1d3857d0edf1e0c3b4476b8a2a0c6a3b4ccd307651d4675384ad1e3510c614a84308e1f010c37b460b9e361c3c2d286430bb63be4772860b0ea11d9e0ea86290b2d1d4e0fb829503a91d467898f1503ee0f3c39a863703120b5414c835302b11cd61e7893917220eca387cf1b0c861c3c77c869f095a3abc78b84ad0956071c1d3859d10364abc3ee8ea9052a10c476046af8b3a103c37245ab855e14122d4c7150b520ed43e687c925a620842d581d68b5316b42d481d70d5e18ca38ac1c7074e206c40f86e510424b4c31985b503ad1c3e1d38ee31dd63bbc0e4859d0afa1e0c2e788548de70df440f46d385363a9a34fc1c71e261a7c78b46b78b463c7a358c3a70afa1e0c2ad83b28d5f20843bf469f874e16742078ac88d3b1a742d1859b1e8d1a767a6859d1eb5190e321868d8a9e3c42321cef91e363b9478682950c163c5431bc1f7079e284a305c4ad1d4d182679684ad1d51173e2568ea28b9312b4752455b879e3c522accf310b363ca22abc5f70ce91096212831a8aab3c7c2cd8f168aa73c7c788859b08aa2e8c78b455184ea09322a7c455078d14c6256829b074e206c40f86e50e864b4c205851381ca30d40af886a8a1b0ed411683be82b3096c0ac450783761ef2282c1cb168913b61d38d70887706e421d44e783761c3a220c1bb107910ce0dc8b3c87b7071c95e42658b321f820c3c265030d0ebe0e58c4e872f071c5dd4383838e1c1a1c0c33110550dfe1d38bd282d709b40b5413584c204d21bec3a918910dee005871486f30ea45fd40ad89aa02b2106c48519c5082e106839904150dde26a8c0486eb034c254437380862982196c5130edd0c8e1b387b285770dc455b42b986e22fc2153c2ff0de509561b28b8a8443149c50e421b879e290c2cb41e589ca12a20d9c3d7076506260e483a7079e07843c692870fae1e0c40b8bdf07e20eba0c2c2fb0241060e1c58399059905ae24280b3134e338a0b4c4bd0779059e5ca878882cb1464363416384de09320acc23d0f2a087a09ac5e50c1104ce79e8f51086e3d12082c27106ce079412640af87320e4c14e40ad85d619f2055c565037a06fc1c681050b4a056405780ad026204dc09a831502c602ac2a785510a5e2a5c0998aa3064a1aec438883b0dc206fc0e181bd1446176c2f88ce3153d04ce0de81bf02b204d418a80af015a04dc098810511a60e542b6813282c706f40df8131026e234c1ca856d06f204ce5ff86c6815706f40df8159026a0c5405580af015a04c40e08137149213540e18a230dd604142d2856503660e340b18373069a2a2c0c2813315461aec439880f090a060c54f4133820a02ac3758159015e02b40988137037a07040df8a4909aa058c1b9834b151e0d34545818502ce1e741bb81c3144616940d9839f071a04cc404883b02d22a540c3877b0b8e2a7c41e816b02c9061e027821e82d304cc2d281bd037e17140b48a9e830b) (ReplayFast.packedGroup 6 0x3bbc77683cf07621e0c2be859b1ded1eee3c185550af91ee6149855882370ea4528858716ce046c326cee91e423aac79a80d505263b6c79c8559861a166c959411b880a01ac24681c3086a101c528858716ce000c5338a690ace156426d811b09c2297403a87b9044219322acc587080a10d42ac840700d6070c2468a6907522d9c00187bb042601d40a6885b0f720d1424e85550c9a1a0426e80370afa20540f787d7257e0754149818917f63ae23ddc587080a10d42ac83a916ce1eec7588eb31d760f3c5fc47bb8526075c95f87ba8ab30ea45b38f27079e15645414a698a8213bc18d4a6787523bbc77683cf17f23bda52eca3b0c9a0d0c364406b80062974038806f068201aa531c30d07b5294606a8a5094c3166428245ab8b3216aa52ec003080e05340374a5194a2216252cc40312212956186859b07b5294e3d5886694a3234c50ec0b90006101c50e8a3685ab0e0c16a4a4b87a22bc2524d2d30e31169e2d3859490e721cc2b0855f07c228a605c80031451290e1e88bde947b0f4c68488ec94630f445ec4a2d87a62a0a2aec0030172157404d8549035a28ae1c3838b0ac708a440c455d8172000c2b18487085a159c2ae83e10492090c1bd9293006928a61bd8185830a00d22b1c0b900064ae42b1455d8aba15a42324a258e3a23b225dc4bb0f8d288e1e883cc8bdb17b40b38938943b146c037478787a207d4085878716b9244605c88730a8a0272477c59923a91e1e5b0801c8b771e1c2dd48ed87a607fc57e48e18426029403848d3884e1622289c0030536144a45ec4ad0b120f3c5d18435079921ce05c92ad013a21be1b681ac90d70f3c95f92a11016074c96a85b30b29217e13c822890b301140618f0e80d74cc4035885890b74cc403188598a36101a415c11d0242137c01a481980da01c42929330901f07bc50948098a824dda401c7a3050d20062ce87c28ff3103c6c947ed84f60a0403847bf88a610923d6c06d18aa01d23a8c33b04511aae17c86908ccf1adc78945d781f2289a2e5c3cf074e4e322e1cc0b17bd030e15187510185154e1e7842b80860e9c28687090fb21f34559442588421092162c453078d0afe0f68c7703d108961598ec0826f0f7401940c3818615fc2c48ee5026e053c3d6415986be170a0a7c57f029d04de369857f02b204da102c3df078904de06980d5026e12820acc003078a0f241d987cd25a62fac25a852103ae10ac4354153a5a608cc61e81d4829f2fac25241378fd212741e28bc10d56137c3df8ec0818705642c0857f0b123b94369813701a612a425287ad0a2a206441e857309b6040408182a9058a0afc0d787d10292054c401814f0186200418c414f8b961b1c0398393019904de0ac85891dca15fc2a9814f040a12a4250800301aa04dc11285d7096a10ac29080748baf0894369857f09ae13642eb8671058e4c041c9833704a601d440481e88baf095c5b383a70fd9089611293010622170e1b081ec826f20f40d582570da604dc25a84db0ff104de41e81ab0da610ac29080750cce084c760813703ae1e043bf8745255e3c347538223850e03b407140c3844601cc2eb80c307cd08160a7855302b2162477286d30afe12a4250800301aa206441e8467040a091c2e183110722089419b82d100ea07ac404c40b03de0dfa2e1c83d0356170c25a84d709b613644044247848e07b43fac36b0c01170e215852100ea170c2fe85f9048e1b7a102c2a5103220f423381ab0da602ac10284b509ae136c4158ec1101e3c4409b83b9161203ac53541378da62c3c09b8bc2840b090421585210a3e15e43fa88010db2081418c483d8aba157c25a48198ad215bc25a4801844a0d1a3fac2410c0217e412385c3068e01cc18c83e7040b0b0410281ea8ccf2ec45838bb515762ebc09683ef1db904de09b8ed8829f154c0ac85891dca1b4c5b383a70afe199c0a78257100212743d684d709b21fb63f6881910b21fd47a08ead1e863cfc41e8f3a90b33b3c74f8ed11d9a3b2441ec5a11905206679187f51d85200612b86d3100117063e683b2829f1b4c2c0857f1032127428a87ad0ade157c26b84db08ce09049bb8bd5019a216441e8255029e17e42e085c300e521660d882b910a70db4300483d8da605540b886c710563b0440787e11e22214c5d48b891079214e1dc84bd14263d540ff8d98907b29c45e38ea71792042c34b8d9a90572ecc5d88bad10560ee476348099d82203c3f0882b101220e65d48b0501d6299a404c2d107220bbc998883910122bd45848b130b220ee479e480981d6292c5398a6b1012297241ccbb9161e2f145a68809157d20ae5d98b0701d629a240cc57f094a03543f486ab0ace157c27e47e98a8a06aa355cec117821efc35587e8901316440958ede8ccf154c0ac85891dca1b4c2bf8667093a14543d6856f0ae6157c26d84d908ce19b415c88090ff33b043fc880f977e2c2c0758a6c901315fc33882c1058e0aa42c084fd17aa090418c80cd044a05c4039880388160ed43e68c4b1e19090630782410bf9199e2bf84a501aa199c40147058e0a0a22333c66703562f0476084fd0d561efc2b387e98fd22e9a333c5810afe157c36b86750cce19b2401c25710032ef43fccf131e2210dc78c455382b2162477286d30afe2e8c41784f509f606ac3fc856f08da154c35584db1d82)) (q (ReplayFast.packedGroup 6 0x3dfa388d11100063f2c8278e0505261c422d4ca5901aa034c2d480d5039642247ca8a7b052e1ea414487b9861a44522d4ca6f03960ea43dc803f14f61c0c3c087a90e8616a4547cfa908623db23dcc7b9216529be14a81cb0b921e0c53d8f7f095a0ecc1e790b294b301ac88880d301aa01ac53781cb1f9642e4827916905262962537c0d500d6072c7e58a6f21712a2e0fa8a69a6fa1eea52cc2af14f63292432c12f0ded1c461e8810b16ba1f143e6871d0e8e4b4c00c80df03ae02940af821300d91ad63c692828b5312b414c92d68b4f166438442998816144a08dc4ad053616a2035c11b220a169c2c3806b0816046c88592d52542443c8868b671515046e2d3858700061c4406a80d300d6319c08d8a590d6a471c7df91c50c0a410c6fc81ff07a623b414c85948d6b161c035840b01a62d9c1e792d50f8a1f34950871d10264b4c43286b514d21eec0ff8e0115170ea45544a699f8e35ac0ff8da48d6b4b4c7e487bb03fe380a08dc5a700d6102c06a871116ce046c35a91ad0b4e0354035811b16ce1c442058a950d6b0f3c6378a8b087e42da035c3b7080e101405d806b09ea01dc35a47bb85260752388c3b701aa2a3c3dd80bb238646cc001858718ce296420580d307521c4454683d127052966069857f14b2102422d8a6895430abc54fc1f5152f4df40ea4a7185da0a72534ca69084929be53d8a5c8f8700fc38445a78b0e0edc54b87bb0176117420584090b4e0354069891116ce0ea4882910d222a37442cd87c316b921967de904111da37da2d3c865076e2a5c3dd845d081202ec20585870752035453780d31222169c7e88a712419169e5b383a9079e4b543c1857d1bee07fc2d391b494df0edc54b87bb0176219406a845d0812102c2c380d312222d9c1d48a9f1f7e29bc8e24a9f87524b543e287cd0f061c743d5857d10ce2a7c8298fcf11da382254fc30d0b360a2454dc2931f8d219e85e859b216921961db8a970f7602ec8d98587043611745c386cb0816161c20491c301aa1394069891123e221942cd91e890cb42cc18686a910ca219c3c187ab07620a241e882931b59299e2058a669533029401a4a97952e0354885910516ce0f3c5459088952f035454787b9235a2a567df829316ce42b453d878114ba07540fb915c8f732d9c1e78a8715164b4c96e87ab21563dfc06982932016075414388bd0f712a3e0698b67216629ec8d98a8d8f523f141498a5d050e41241579162951700fc47084ed0fb2062e205818b17bd2a1e1e787d90f9a2a165ef822d25a92a0e45e81f710d61e1253dc3a9272129ce2cd870894e32d9c8d68a6f852647342ac90ac94db07dc0ea4a63a482161c91e4a25944a471252ec2930b9122f60fb88bc945b07b417781e8943b09f452b409182fe0242470c3a9189d22f615781e08f7307bc9b1909c85830b040f640918e5a1d240488c4301e9169e1d887c51026169c97145ab8b3246da298cc5d16b902ee1d487bb080a10d422e849d0b0e14c445e8a5d01aa034c03580a5012e02ec52b87b911c20f4c91f920b247a3f8483485ab23011ee65b38e0b1c3a372c6d487b91c4522f6202845d086a2d9c06a8a1d145914c62c3840508ba10d42988a5d01aa034c03580a5012e22f41e888e0917b101421a83a90e220f3c45e8bde94af07a40f682ef042122f61e783a916ce1f3c94892bf101622f452b886b03aa0a4c6d74a5783de07dc0f48df114de205a45ece151c2635ac0f781f703d23792388cb671c2238d46e68dad0f7238f2298c587080a117421a83a916ce29742988a570e21216e88e81f921e91c461d48b670e22376a24ec7bb080a10d4528849d1bf2216c45e80d300d6029404b88e107a6490245ec40508ba10d41d480d501a601ac052809711c20f4c91f920b219e22f492248e197be1f3c38d92bf0036006447081ef03fe07a47d9810b207122f62cf8a6290b71274898849d1bf2445c15180d522560f947cc908d22660a941e98297061a2eb2298c5310b32167c8aa4531a29e166c8ab449d880a10d442d849d07a22f7c3e7871b257e4a8447085308ecf07fc3b3453187a2101403580a5012e006c0f781ff03d23ecc525919a893b0f9442d840508ba101c1d48b6700d60a8c04b849d117a29b42988e0494db167c70448bd9c2e384445e8da6893b390470a8e371b62127414a83cf095a2eda42dc405086a216c5368bdf079a1f3c38d840500d6029404b801b03de07a4538914903f243f2538c4ad1f2929b66ef8ddb117a3682298c00314da14c40698d9c94df16642cf8e3e94db0a5400185310a0a0aa415781ed1b4529ae14d8a31821628c2516c3a91baa44bc896912b0b3228b252ec0b900d528962cc91c691c3000c0fa8d5311c2006a42dc3d110b30f3c6ed47bb82363c422ddc03300620f240f792e2829b15f494688150f06207495f85bb0761046e42c8b6702360534205885b0f763c847998eab1b1a0a4c0ff80d303aa3b14512877c8f772d9c42c811b029a102c3dd485b94ba3ba22bcc2b318d905360018407080a01ac24680cd0af20e4c0a6885a8c9b0b2c0f5411b94a20ea42c38b6702361932534c4b10941046e528811b08162d9c3ddc7bb14b9299e21a8c6e8f77102c1d4858716ce299c3dd92d494cf0ea42c38b67000616047588f2726823d3c7ab82930ab23b7a52ec3a90b0e) (q (ReplayFast.packedGroup 6 0x1ae4698aa3065a072c1d48a5d0e0e010c0354a95952a471256cd0d30b0e43422c9c6ed0dd6164a142c7810f52075465a828495a32b448ef4ad78b324782555c8d3154616745558acf065a0ea414981cb103e141496982a90f7632ac8ae4aab865a470a551c32d008e4702469c32d1f7d15762ae887290d306dc0dc80de815b02b46a481108fef03bc0a1405781aa015a2d6c0d521bd0cc60698f68865b16b43fb8aab15ae0f3c469832d15460cc2215d10d0b0e4442198c0d515b2161c84c432d879e072c1d484ad052e0ecc3e687c90f061d1c3d588210afa039414382890c66168c198832d069621a43d8842b061d234e55588d315ae0f3c551c1cb0855234e3fb85ad15c22a8c25680d311a52a8e06a80d315452b86570858715ae0f3c3fb8acf01aa42e484e84ad15fe2972570c5ad15c2034c8254ae195562b840218ad7079e1fdc2d681cb0752143456787070fb21e045ef87bb087210dc0f791651e2e30ac8f94ae18b5a2b7e06a90b495af2aac3fb85ad15ae161c570914901aa034c256909315be40a2570cad70b0e2aac3fb85ad23da12b406a80d32166234c56fc043052e072c1d4850d0e0e1bdc42487a90e7e18cc31882870512039407182b3061a02b49ae832c95b3035484a4ad78b5a47a2555c7f70396011c1d48ac9079e2aac2c38ad922820354256829715ae424256ccaab0b0e2b241e787f7008e0a4c8f184ad076618dc3c18a5d22c12b5e1d987cd0e8e1eac00080e5025f04bc1444ad58b0e47b2555c5ad008e477a3fbcfc5079e2aac0e5842b14d512be3fb84ae95a3161c8f14a8d9fea161c7fb45ad83962a342d685a9808616a2541c3a916c51ca63948780900732d43dd45ad95922a340238aab22120a4c06990470b5a00fc7898ad10b3247844018a8322c1200e6158b7503de0aa4435880295a3072c02383a9102a141443582a9055e07bc0f591609593011c8ee4aab808e3f0a546c1cb008e035485990b1075216742078b628b5b0f3c0e58047075213b42d487090b5a4a64539c2931f8516a61d48cd480d7035485640478b52011c0358a7300763982539c0d5008e4222488d12d0b0e44c22d4c5a9008e44122d4c91116ce011c2d4911c92232d9c1d486f70e7e16a406a8047122229cc2c3914921262a347cf4a7396ce16a40238a7322892a362568aaa94e70ea45b385a9008e29cc8a64911808e01ac73045a9875200045434059895a182a029d2290b0e48b2023c05901a6011c48880530b524152029c0590752034c02380d51222403401d81c700021f3482f858720b2014c547905a9223034c023904301a6035402c8047038e0ea44888a87000200ec805491181a6035402c8047038e0ea4809803b0e0e2a32393c0d31cad0166035804701a63952023c047122246b2029c3a92416071c1db8003242242fc7e885870076058490692a50dee087439392bf03a6311c02c805303de382c20580a5080a00d4018848909be0f82556c5490359244602380d5155a24445648589052a071c1d48acd0e0e17248ae4ac99222035402381c7075247247df90ad0b0e0a4c01d8ac923892b3e45e81f715771e1495f87ba955b035402381c7075224445568abb0e0e2b3601d90ac955b3f841498aac9593087494c4aad838e298c10e92990076433a488c0471559015e873858721c5011e02b8911008e16a61d48a85007616a41d481c700022a1c7eb45a9895a2ae2023c91100ae071c1d48295008e16a454385890b92000401d8ac781aa4272023c057052a24440e383a901aa2aec3a287830e0e00ec0238f7e95770a543d485c90862458a023c4ad01ca011c1da491180ae01ac56385a915760a542c485c91cd1015e0e383a91592015c2d48a87000200ec4888a8581aa42aa488c78d117a244406a90b8922301ac2c3891114d703547bf4057959229ac91681c700d60ea42c3922901aa106410e8057218a00ec9b04a6b959247b42c381c700d60ea406a8057052642cc01d8a852531015e2c381c70752000c7c48ff514d600ec20c821d0f024a9427681d30e4e0f241e8805695932b1c55d85a90f1a01ac45e8ac91597161c73f4ac99ca224461498910958f01ac73c4ac39f7a2b0614d91b8957f0a6c9184abb80d639c255cc03b038e0a6c5e84ab7a08203448554ab580760002558cf8f0b0e3e2a557c73f0f452ab60358e7295570a5c9634aa984f6186a553d2c105111d6e3ad8874954740542c3901895330a542e44201985e08040e88840952b161c8e44a8f88324b52542c21d23d129be14a82931f9529ae1d48e5314b300ec383405783de36b454c805692231e042e481d722ca087473448d3852641241e78637076640cc3c18a5c8b1310c496288bc81771cb4046406b80d602ec8d6449d82861d943d4406b80d602ec8e48fbf052e034c82180d5215a0edc151858911a620bc24e84f500ee05fc15291cd03560c3458348658f520a2205dc86501a602ec0358fbd208246e4528910314d637da432cb6701aa02ec03583a91f7a46e485584ad007e29ec96b87030f02102c3a1851322051c4648884088b530f3c3eb8783150902ee03583b70b5202ec528840b01aa034c388886520423e546e882971461219614a81cb0752296453784ad076a1f3495087470f5603944328c3a94df0a546d28b5d0f9a1e0c3d585c9151d29666e4900b1462) (ReplayFast.packedGroup 6 0x47447e087831bf612b40d94a8d808e457c14a81c7074e2a32568c4ad258d2b262d0881e951b1c1c2e445a9895a2b6a2aec10b01c5091e023824680d70a540e383a7008e1574383806b0f5210c22aec03f048f0354857406b838e011c38385c922bd015e03585a900ae01ac2ae82471007010c8d84247848e071c576855d00d646c22aec2470aba01ac394d39d1e1915762ae806b0b5346d42c391b88abb091c0358ac92362091c0e383a700ae00fc035854f0b4e46da123cb0100d7015c03582470aba010c01f85a9159e3a9c9ce8fc28b5347749ce8f148abb091c0e383a70e0e1e3445e855d1e2a4e742d4860995aa47a22d4c1c715da47722aec1c7074e1c1c3c688bd00021f3437d8749254a1d8412382af0afe05fc39380f123d60f141e383c908aa0ecc8ee84ab1592128454684e501b204f2123c047028b3f0456791d080d701ac304806b00ae051412385a9273a306440185870aba2b442d091fa8abb1ca42ae48038aba015c0a2824700d616a460c939d074e200c53bcb1323bd1576035855c8b533c5c2c38f1a80d7015c0a28247024e0e9c07380030b4a16a47d482931df2458c9ce91610086103c2ce8b1b15be378c3c087bb03ae07bc109821d1cd201ac05c8819006229761c881208b5329742d48a7718321ca456bc59d15ad29de52e85a915ce3c4a2d4c3a70a9e2c5c2d44a5d94ba29dc0218fc294ef071c5768fc294bb4e7475348ef83fe1eea394c3a71005091e0e383a7007e05fc37b86fb257e091c2ae87bb03de05cc304d1650b0e45a22aecfc70b0e3f2a123c03f038e0e9c37b92bf0df605fc56482470f7607bc0b9916122c6153c304417382e607a2123cac9007e3f0c0e383a70a9e169c7e4414580ae011c12388ef161a010c1f68127074e039c02385a523a205147888293163637ec2ae8e75043a4a5c39481d691df015c1238043038e0e9c023870711de2c2c52e8b1c91df015c1238043074e0ebc3e687e70afe103c2ce885507fe12ac27284a0848f011c58683a70b4a2bdc09380e7008e051478891cf22be091c4778802848f092422e8a770812091c051854303592c768c6858723152c2e5858fea961b2c348e94af7874e011c0a2915f007e2bbe0e3870714b92ac637e939294c3117c227831a9453117c1e345ad808616742078aee8aa7071c2a943a1881e167402192f480af0e8406a90ab0b5a015c5678ab08b5b011c58e82af038e039c2d285ad07da103c2ce8ac925ea00f453088bd159e1e347508e4d0f064c2451483b094c33e2414983a70a0916b60238b1d038e0e9c2d688bd159e4a1c57b88168b5b011c58e82af074e16b47c4829314c2153c8724b1d9f0a2b3c86c4b1b870607fc3c087ba95bf1e0c953885190a20ec21d0cac701aa0e8456f90b487430e8406a8f7f15ce42aa401c29310052b9e14983a715cd2b260e3859d081e2b221d0cac701aa0e8456fc58721710e8685583a115be42c258bc293162d2b7e7bf854f15be0a4c1d38b1705260e9c401859b21dd2c5e2cc8802893b12741454b15871608a2589c5a123e5268e0e389a296232d9c0004b0f8b4215f2234c59f08d12c362c391d68a0f14442834b0b8b0e3fa2584c60b0ded2c0e01d8e489603011c8d74aff8186391a57cc3a7083200e496b4af78b3a16647c3854f1f1928a66cf83c900d628a2398c5990e624c9a577c1c725e9287601f84ec8ec70e9c96b446188c209246158763143a027a576c40f0b3a4bd23b1c461049230ac04f802d0785050e3b1814282e708cc0b94ac980824bd251bc367049928c6023910691db00fc2d34873a73a3b92393c2af2599182601f87070f1a1c2445e859922cd16a69ce8f188aa70e9c3e143fd861a476a1d0c047215d0a66338836b16c905160238fc080d7159c2b7842d146d014e5b38144808f014c2d4806b008e0ea45b3911b223e161c06a9123222e44748458f97095a0f3c02183a080a716a4029806b008e2c0c14c8587160e2c141fe80d320a90ff657c829b156e010c0e384ad079e18dc1d98a130f8e1f340f787e30e8e4b4c47092c70e4e144c20583fd20ba034c81a8c2b1d850a66069905a80a72bdc51881c70b5201ac1d4855300a60f3c14c85870c1212b41d987cd0a1a2a12304c3cf01ce071c03583b707522bfc06a80430a1a1bdc27687d90f9a1c6c2088bdf076623b47458435087218244398e168533154c02983cf01ce071c03583b70752035486380430a1a1bdc27687d90e3610445ef88ed1d1210d421c8e1310e63ca2029c1c700d60ea402984ad1602010c55c87030dee4b5c7438743257e0a622a9c1c700d62bbc2a98fd6946316a4564804700d62bb409380e7038e0edc1d492230b0e489c9048fd505360f3c2568a3107660f3455c8e0f0f9a10d474288e110e63c9257ac0d3204516a60358af516ce011c88d80d50b52422a583c0d320bd2c1606990589607034c82b4b0181aa431257fc0d521912be60698f6e95ef01ac8d64af580d62bd40e385a915092bd60358047236117b630285ec95df03547c04aed81aa430a575c0d320412ba606a80d3200d0cb6069902480d70cb4882806b065a2aaa573c59d1007072c40f850525a6200a572c0d31ed92b8e0698f7095c3034c8274aab81a6410a469c0d3201d01ae4698aab065a01ac570915d0b12470a570ca63159e2a8e8c185872309)))) (q (q (ReplayFast.packedGroup 6 0x2c9614b8f94956b0e9c55a4b238b36474a590d1db163f168c8e74b1da3b6167c8ea46a38d9a1a8a428c8510b4643ba58dc04100723a1258bc03d1cb52c4e13e80cc9617153c8d84b098b4246da583c5a320a51aa652986a8960b12b46544b018e3a2bf22e0c4ad0b8129661d38a5895ff0a7417c864895ef0bbc1674af58b463f3a56dcadb0bb12bb601b803304fa0822332c59f0cc92bae1ef83c095cf0ac496646fd8dfa4b3256fd16d0b3e459a56acad510c92abe557828695ab072c3834ac7a3ce167c8f04ab1906247e2048c1cb01212a4e18691f890e739742cf8e5e90a316842cf90e08ed3072c56347518b3e414a394c7290b46167c83b4729a0f61684841455984f21d421d0d3390cf50e5e1d0854f072e21cc3b481c7074e16ac40f8c4f0e510e861cb8769038e21cc1d091b08a2740cc159916a872f034c3b4887315260a4c0e383a70a26153c4288ad5255e15641cb91fe90a3144c3b4854f10e62a4c14981c7074e1ac42ac881f0b3247fa289cab101a61da44398a9305262b543d287ab250e21442899161117a477256ac289050e0c3482982af22d92ac63b48a930526071c1d386b115621da44398a9305261ac442881c7074e306456a48518b3a214256ad1e71e260c3401f870490a31f343f3885090e7035485580d301aa21cc5498769038e0e9c56a881f0b3642f256acadf201521ce3b48a93052621cc0e383a70d6203542a790bd271e42da439c0d521561da454980d5074e2b544398ae68edf0acc3b74ae7852642ec85890bd05662b862d1850495bf0a4c3d58287055e427256ac0d30e1d1e563ca87ba958f1ac440f4ab195ae207a549cfbd0ed2000400383a70b0a29ac30f81c71f9e29bc2ac4a8d81aa3e42528c03f02fe29443814143807e05fc0a1870285330a643364a858c920cfc14e4a518e9a03d2332c81b109e1992518c54f1f9122062cd91fe8e2f4bdc0ca8717110123b65b08afc8ed31da42cd85990b3a2d9c06a8001000e161424f83c5078e0f248f3854f080e115c47690ee90a3103c02188508ed3440c1d388730ed11f0e0e487c291db102c50e8f6090e7001c0008bce8f1316748f3476fa0360abc854476996ce207c3d580d5222642243dc933715d5091e157929a8003034c0004057852e44ea000c0570002011c822405780ae3ef43b480d3048d16b60e381f71561091e3b781c700ae00042d6905b0b0e2c1c256878920ae4e741238ec28f131dbc02b80010b5a416c2c38b07053612b458281c7074e010c58445ad80ae00043b781c7074e16b482b939d0a9e3b0c476905c8b5b16b43b7c00100ae2bd23b4c05700022ada3a1cb67189d015e069805700021c3e06a900a8ca70dbc2fb8b648bdb034c06a901680af1d0c00080570bda1da425682930ca6182c1d381cb0e1d1da63b785a500021da23b7c0d30ede0004825476f80ae010c0e58aec80af1d0c02b80010ed212b414b8aeb0ede182c329476f80020a5c3d18289061a034c829476995c2034c2c3904a80af015c3a1c00115c9194e06990488b4f034c81940578b4e072c00083a70a9e17b414986530b32156440f83af00ad194e069904c8bdb000457545a78002144e0699046829b0e9c20c821d029910ae0698f74848f00fc1d386f725421da202bc0d3273a3b4a000c24700ae035428990891f2a10ac25685a700022d9c1d3850d0f9a1da22d3c51300ae3e542159103055e169a289c5130bda0002289c5130bdb2d9c06a805707424222289c0d500ae0e9c28945a7895a31c43b787a88a272d9c8449109220621cc2a7803f221e1c1c3c6872688630abc65343d98e4e08ec2cc8a930f11088e15b8fdc81230abc61140018002015c8794001848e000402b83d91dca015c5b380d5074e144c21884ad2112440c01f83c7052e1c1c37d8703086a1ea404887430445144e02b842a8003000412343d9a73a44220b9c67d0ca60f62000c057000221cc884400180ae0354000803f211100061d38b670002209c37d80570a26169c0bf817303de17b45188cd31ad528c602b910a8bdb015c88745a796ce03542d390968a27153c884443180ae3e52123c057146106ce14b8504825f1664993406b8b3217b202bc12f00d6015c0d980430a2610c20d9c247036604bc0358057150a2944289c4ad074e2ae42894a518e52200a289c4ad0536071c1d380030e0e000437b92d70f021f3439f840b0e320ecc071851303de0f24084810b14a12a16754939d1fa9091e097806b00ae071c1d38c4f007e1f341238431038e0e9c37b873f0e0e1e04001829b095a2ae438c92d70766038c0f781f508160f24084851314a300dc6be4247848e10c60358fbc848f071c1d3812f007e1bdc39f87070f021bec62787cd02fe06cc035805700060a6c25687190766038c0f783c90212042c0b980371bc906ce0358b00825f2a14035c0570c46071c1d3806b036604bc21887a50f524a1c38388bd007e00ec02191dd273a2bfa097c1b300ae01ac14a8623048e00fc01d804315fe4e748b091dd0b923f0c3a284ad0c1603943d1812e848f015c14a81c7074e1c1c37b85c922c601647d441b380ae06cc21887a5250e22f406a90b283672b1c02b806b052a17243c180d51efe12b43b4406b808e01ac21887a5250e22f48e8406b848e01ac14a8623008e2a3401d804322be39d48e785c914a2) (q (ReplayFast.packedGroup 6 0x2a62b98565037a0e542bb838d015602a41884979872a0e345e145bb8ada15dc1f6842f00d2102c676821307360e541cf838d0b7634146308979178b0f5c69345bb842616ea5e1c0d5093e0c4405545bb838607042dd42bd857a19f25e0cb670f9a1f243c187ab104215f414486990c652efe07c8ca8977b0aec0834bbb89b6047a5dcc62724012ede26c84a4976707ac13881ec97371b145cd81c70d912eb626d84a4906b0d8441a4b9987120e1c14e4b6186d2040c0d54b45867e1b1a570c53b0dce09b42f0931090ef040c0d646d18ce21b7a35cc5370d2e1b4443b86b8888b0ee42224adb839a0b32557c8b700112ab613b8226950309e41134901920a002241cc90100111fbe25184a10c42301a33fd35d0cfd144e24c85128f3b0cf414e472b973a18021ffc3ff0e56015206fc0df1a1a32b41e6c29319d5037e1548d0d195a06e40db8aaf01bd099e19e817a81c31cfc07041c7896612e2024c3a903ee071c1e78c6f150220e45ef83cd0f9e4a4428492bf03aa0c9c59c804904ce0fd440b426788fa099c20d87ef0f3a087a41ccc6f0b662a023f0c7e11071203e28a854306351f1e635846c8e0b122c2fa93728c8b145c20184fc8c83026c556809e8b970c7c2e545df893218622e5c2e10f69144e14080ca803b1c6c0fa8c21003912e630f84a6896f0d9c13a831888831374344440d838e172a1fdc5d50ba20d0c28f86c687770f4c1dd437f839a16042ef8bab09ca2ddc25581c522ba1034322837f086a1224243848b0ba245948b18b6122c22154207859d07f61f1a1bfc37f039a43cc8ae81c50ade15845bb84ab1732340c2028425083e102c7349165076a08749cd437f839a177c5bb840d0c820dfc8ae83a71732456c2c191610ce20aa4570916c881b07345cc840d0882457c4f081cd081a11048af8b9912fa45740e2856f0ac22eac6818571092a125c202897b130a22448b0840f082210e421b816a888331040e2440d839a45740e28b99091225dc8b183cf1882457a1bfc1cd22ba07145cc8c4122be0dfc244840d12ee0f3c8b1440d838a0dfc246848916ee0734620915f22ba15bc2558b9921e600145d9916305ee04941e7880f00690dfe0e681c51882457c8ae856f0ac22ddc2558b991756340c8798005081a102c2b8849306fe07bc01a8b44881b07348ad85df16ee45ac0e28c4122be45742558b9921e6001c2c0840522c21abc8b28513097a12e425b90330e0a27844bd897d092a125c2068437130a110444847058956191456d85d9055228ec17b81028a27177c5bb8b990b0226043228513175907ee0fd81d4838b07345d58bb70a820f1c8af83a91732456c0e284f709ea45b484e916100860c343824bb797562ddc28a85df039a340c258831a81ef03dc0374bb5891a0f0a5d9c005039a1224246803316892ec64f38ac50b62278a5a2cb4522c52ebe01e841107fd2eb651d85d89757160c00384a897531a1c270810302022e9e1b482ce973307348ad86ab21e529c63258671067a29c25c8c2a506260d8c0ab4b8b86660a72355c2931f51177e15181cd21e6457435583c90bbe45a48ad82951a06160c003898116ee12ac26b83b30f92208431886770952145418d8543131a19b432b916a96ef160c00384a48a2707348ad8583000e0bb417c82f71336040c338851296c7150c2544b4d806e07bc3cc46ab839a458c0e686ab0786457c8ad90f322d20a541518977079e45725a2c1cd21e6082c6f183d303fe249a4f0c97712fa0ee44c046ab839a45740e683c522be10d48b483cf0d561f3c5ef46ab839a43cc8ad82950b06001c9a7860a8bbf2d340e691630ade43cc8b4915b052a2d8c1e1915f0bbe102c248915d079e4b544bb89d30f9a1aac96989e113a9177e0e68b630786457c2ef916107562d148ad90f3052a16048ae83cf139a273c1f8843717ae459c109860d0ba92d8e0e685df22c20eac5a290f322b60a542c08487091617548ae821303ae2f5c3be87810b424a443c19167089a457c1e78ab28bbf2d140e6915b21e60a542c0841f080a457424584470892112c1d385d522be459c1288213079e257c5eb85df13a52d162b78561039a340c8799165168a45845b08405078610948af8e690456457410e83cf12892d860e6848b088e11248af916722ba18141e789d2968b07348b290f322b60a540e283ab0b3a207c2be92d30f062d14243848b22ba103c1d881d50b1e278a5a2c1cd22ca0f0c5a2915f25aa45725aac21d12892d360e6915b21e645a414a80050912123c24b840522c20eac5a691650b3a2f5c109821d00e239a25a6c48f092a15a42c085d50ba20d0c36348019002210a5a2c1cd08164574202840f22c11bf68e3823b22b907260e480390df92cfe11d91b6967b0a4c75340c3808a030a564c3ab15912c3e1d58b0e96770ea4383450d87561432220c6ed0881139e37684e696730ea4643405b8006016a428c3ed10a1234e06a88d287031ba41c04b37839a2f5209ac47702692cd60058cba966716749544b318f32161e1498fc089f313e420442478b0e32020e5c1cb048d2cbe01f8ef88863072c2184adb850e21b43d482130f062b6a529ca530d4d1ec60e6800883171f5c0c5430f83ee441a163c7b1061d03860db81b901c10916163824503d92cae0da81b901e12ca688f8e631746446a593c5a32361) (ReplayFast.packedGroup 6 0x14542ec898309fe25d40ad8c2289ff0cd427f48f391e60a4c14d922c91e73fdc14a8fd6900b036c089467f85ca2014313867e91e30d0c2e3827b0451185e30b8293157d185e7ec82951ff514a67ef8295200513fe0038b9089e714bc23983ef08850e160e6826f049d0cee2c18581039a19447dc432f98424222146c007051905b6003816d051b160c377421782621a6c0ad90bc82db30e4607833b183e15a400285810a5201d42ec8aff02da251c4a988d91286085c026888d051a16bc4a782811862185a146d1c5082246d48fc91df061a13cc85a42178676303c0b689531872251c2c085d9000a01d42b48e7b0b5e02bc30d894e82db2bfc2c0833b181e17640028c3900ea307c294816d11e2279c4e280511cf630d474141f39ce6103c73b416d95fe160419d8c0f0bb2001461c80750546188c14684ff065e30bc47289ab02da1af473d91f910ea06dc19786e906fe44348da82150612309c0f982ab0f3105b657f8c2f1872239427f8c1f181e0a8c002833b00ea16042ec88f3065e1ba42c186490ad216c44f1816d0ab22264140861a82db26ac7418c3311ca06dc003837f1cc239c410b830d184205b40aa876d05760e1433482ab132930be2da8c1f181e30e4002833b00ea16042ec852915fe47e461e8e7b180e13cc617830d236923ce47989ea987b301446f49eb935627ac34b91f91d06087488a48f38b6a301447988df0d2e47e257fc333181e307c2c1858115fe0a8a61cc583181e307c2c082a30c920be43ce4c359ce639c4207830d1cee13cc72d4c33861239c2618c947009a1064209888d01962f6c8e04c2f98424252611c1312171303e28c8c0e9843396c10e90b4900f00bc9904559809601344a3433b85460cec29185270d7e156219dc33b183e160c2c08afe895f14b426284af100d307e28a8c0e983b003c08845598ab208aa5e9c1cd17a51566002806f0ab201d2607c007038e0a8a605c41908264702603d1df082247124efc9df13561a6c8fc4c0580a239ea09bc005026d30060e68f771f720abc7ed467d9bda38ec1588e1085d30ba42c6867c976b09b405a411d85ee047256bc541078d2b4e1e38c410a820c6a1cdc101020e136c1cd4ab1832e0402548c007008e161253bc157066e0c4a530d28325d203d218bc59f062d17ae30285eb102d297e29383452661293e5278dd31bbe0a5c6d04a4f949e385c14d8da6949f0a541498db2949b38e46ed82951c21202625288090951246e35f86508f1320c43c48ab0901f265c004413787ba2ed409b44b7939a1612036c06d096d1fde036880e8f8f01b43e347bf80da2982212c06d08491dae03687be8e2b01b438a457180da15c23acc06d26790e9603683a4863701b418d431980da0c6231fc0012209053e03683c70a823104252814f0ed515de16581eb0ce20bf431f84d90d2115b655a8e6088ab01b422984550636147c2e885d904f62de22b2c3a7085f0ed41f1d2a110290e7e080839b85e204920dfc5a1148d02861b380a0837b10e49a540ab8b9a1ea499b40a995ae29da036c06d015202aa094c3cf09d901b62b68577025210bc2b2806d037a06fc52f8154838716642be406d838606fc001806c872b166c2be438d874e2c420e0c17f0d9a246a094c395071a0c4c0de81bf02520554055c395071a0c4c687856501560f8c2728759038606f468a8d3d19ba0e9c18681431926293c68d809d167610d45e187a90ec20a2c3fb8978825304a463f8395071a0c4c68780d50eb20e6c0de81bf072a0e7c1c681c11a7a32cc66e830d02c2293454880eb15a502a606a80a897ff4b4c40f40a9837a06fc0544a3f96221f32054c4fb02ad01b6054806c8eb328fc664418d8eb206325fec2950f312fee9438816978b103c5e24bf9875600f42e64bf7807617325fac71b0ded2fce0fa8bf1a5b607820efc3a917de077a331c7d5109e198a5f7c5cd0f191ad62e686b497cb4a4440b4bd9a59e1d845e14bd7808a089a5eac5cd1949213612686008f4b21343d2479585261e525e4cbc918752f4e2fa824e979317343d44a7d897a25e2316c6790c591cd6427881a8e0f2f7c58887d88ae713945234129838606fc53e40a981520e7c1ca8227038606fc037839f072a089c0058d15008a15cc2bb83eb0e6a04a22b2c5650ada13f438340a981523452034c06900112d9e1d384ad17910e3e5b3838e87772d9c1dd480196ce200255acb67156919965b3866494b32d9c52c46f396ce1bca564cb67159129465b38a5095f32d9c57c4b0f96ce2c3a50ecb67143905365b3814c95072d9c5414bd196ce4a6253dcb6714f523865b388e097932d9c96b4b3b96ce2cea286cb670a192d3e5b38b4e94432d9c51045bd96ce16f2384cb670e11291e5b38a46978f2d9c607426596ce0992234cb6708d1174e5b385d290c32d9c4304bc596ce4bd256ecb6715b91bee5b386fa8def2d9c37b4bc396ce4a92381cb670e05207e5b3881e90372d9c40d481596ce20525b8cb67251915f65b3857c902f2d9c40b46ff96ce1bfa4bccb6716e104ee5b3813a82872d9c0a1476387a213b239acbc518c113b65b384ec815302a41cf8395044d1c1e52f80aa8b9b2d9c38345bb96ce1d8a054c0a9072a0e7c11484271a4102a62bb856d07da10b421785cd0b7632041f689790aca06f40df83950ada0e3405483130e69))) (q (ReplayFast.packedGroup 6 0x2cd606b8f6c958307345608b25002e37a47068dab1bae2b3c7124b25924603b44974af792960ee44a64ad595aa266c074890c95ab03ac07688fe9583419483983d71b8123ae47188eb0772239a474c0db01ae23a255fc687000a0bf417f8031006e125c55f83e0915305b4022822702f622bc02888a8957f05b400280370062125c542c9c5063529de0b6831b138a0f824fdc94100c223723fac1cd15ed1cae31482e50cf5154600382a506c229da19ec5510bf10bde5f28bde81ef0eac40b92910de60fcc5ef40af815e160c003800509520bdc244848f092e2e6c01e804100863a0478e80f721750bde057811d22263f348dd8293075605b418d84f7240a42ec186804315a904762c18007157d02be8dd911306fe3f340578b9b007a01040218e811e3a42ec59a81ef14d20aa41578b7f20a102be703811d1e3a01040578ac0823b047470383c523b202bc02190bb032e285419e40af86fe02bc21a82f716710cf61bf811d078a47648898e0703ea065c04d80a516fe0aa45f882f787a2472a00ec3d100390476703911323763f34149837f039a0b4c82882af021625cc08e88b4815f46ec889837f0786476417b85db086e2a147e6829312fa02bc19e8b9112c62c9411d89971e3a076c5a0809f12560bd439580b926411cae85d8fcd02da3a040ba816111cd0cf605781cd1732093a17bc3c323b21fd421c8a85008201dc8fe8b61000e2fec592810305ee0cf464d872a867b46ec8898a9b0756001c7e6829312fa2c4414e87e7067a0ccc4fd840085ef46ec88982f712fa30161498fcc964b2a14889837f000a07341b480fb059e0bbc495803716492fee00381cd02022854083860105e20dac1674a85a3760dfc0e68bfa8feb1fd45424bfb85a641441578996964b07d470347f5964a0f0c8ec91bb06fe07343fa4b259e3a47f45fd824b04662d841e191d901261b7c2fc91cb06fe2a6c1d58005180a444c1bf8603164a102c1d887c523de204c0fb8594964b444c1bf8583000a160425b84111d022c940384c0587a233ec7034bfb8c020aec0514b9b953627725b0c3c323b22d8421b843923fa3c745cd823315e6028a5cdc37f22262e6c49c91ee97372a6c1d58bfa8feb1fd41699051055e2db64cd83b913252d860e68b6d23fa2eac2a289ed12122e4450a8b6097230dfc4b180a304763c725b6cbab039a150c2a2860113da28544848b6185a641440778996964b084c34991ee950b0f0c8ec8a85139d2b061e291d8957f135c2524a9b8b464812542d1cb079e47ba3fac007039a04040838a1505e2028c16787f51ebd285600381cd02024dbc08349fb89ca056a4eec3ab0e1127162c1800715f60f1a377c1cd001e0044377498385e60b3a49fc1cd0415246e0e6820b02da001401482fb022e082418d8277090e01c242fc1cd001e07d4377c20b1241037606e80db11511b060028421080a1afe246806e8ad328544fd86291315149e2c1858105460bdc542412d800e00144dc812d1071146e49989350b16249a27fc27726410a365b081ae842f0ce4189416d842e0a340b684fe8967447c8a882971f4105b6259816c8a3327242f3895a82db160c003816d0a32129a0b6c58302da16043288217051a13fe8818b252221085e146816d0d7e085c292851b12f6101c882840f2211085e0b6828d042e25fc7ca85692209085e293816d0a2a13fc10b45698a4e0a340b685830b0212ac25686512221149e2c180070a32147c25344ff82da148428e85151316160429384ff0bb1149e0b6852111b614744bd828d000a149c49f80750b6a01447324527800a08ac19a89c4851b15a414686c10b4a05b429185190a4e25ec203822b127e08740f94569851a05b42c180070ad21bbc4bd456982da0a344c586c10b4a15a42d785b5130a2aa449f428d90be0a340b685830b022a6c537485f90be0a3414986c10b4a148c293891b1ca1217e146829310be148c28c84071f85217e146829302da160c2c08fc3056a1944537469b8be22d92146c85f051a2afc2918982851b0a3442f869b1307146420391b08d3705b44bd86c10b4a160c2c0898b0b5e16d44c2893f04f608a41a083350d361454328897f235a2db48dc485f8d8216940b6885f051a25ec4c18413127e39c42da85271315260e2d2822b02da160c2c0897b0a4e103c4c585af130a09ec1148341066a1a6c28a865124221ab490a469b92ea236c4c580071306056c098869b2199217e3608ac110be39c448dc5a5043a104c562485f95821b042d285271f7a246c4ee4527800a149c03a806f0686217a4eecac10b021b040b68583000e3ef4328829b2422103c4ee80dd11ca146c2534ac182da160c2c085230a3a3ef43288ac0957f3ef414d816d0b0616048dc8a9b896619424e2c85f00dd1b0636086bf138a12cc53749c58d821afc7de891b853612cc8dc46c18d7e1b0448d8a6f1585246e0b685830b02246a360ca9b23691afe0b68abf0b06001c2c08b91138a194435f86c117352e460b68abf12fe160c00384a709e20a944ba8aff095a3dfc7e7830d1f792bfe8d691cd061a42b255fc16d000a160428e851f0a4214544bd88db042e13fc49f85d900ea301210bc98311b6262c003821712e927162c1800723ea1bbc55f84a70a42271255fd1b902da13c4152920321720c344ba49c582da236c00385810a3e) (q (ReplayFast.packedGroup 6 0x139e4568923000e152407f8ad5125e19746e3447386560bf444582f912420bfc4568307157e160416b83910732122c243893304da113411482270ba2011431d92b501b624b2226c9291266222c002858100e224742ea804f0b66360a195c3eb060e2afc341868705fa0be417982ff05ae0e441cc844d09ce11c4246848909160cac5428473150a2e644498993133a09a4269858f1bb6073c149894117ae4ad2371c2b3055e37d2273c16d000e0c6c2a480ff0dc622d445588c501de139a371c16d0636152456a84e70cfa00445b0889307d2117c066467d839a1b8c6e144e7839a139c33e86e39b6e07dc6dc44e7839a10a4273901f09d307fc81c44e783ea139a226c16d000e07344b988b3089a0c6c2a480ff0fc2260432e903d205e217c6e3444d891a12242458a8512ee13a44c243eb860e2afc341868705fa0be417982ff05ae0e241f586e3091a1224245832b089a2a144bb898509d225ca371c16d0a5f160c0038afb063511361838489078a1132274c58f0cf9113655f838905ae0bfc17982f905fa1a1c341830707d61134195c307090e123423882ff065622fa226c683060e12242468abf05e62a142398c3313250fae0b68923115a248449d81b90eb2151c5a186e3091a1224226848b123e222c493893306a6097c269801310b21bb433e8c3905260a3c274430785fa0c1c1f5892b0a6a24ba1f5c30705f20fac4be853513010fae1c482ff05e60bf43418abf060e0fac343816d0a560c6c297883308e6265a419c3070a6a0bcc17e86830d0e05b4295831b07120bfc55f83eb0a5e11cc4cd452f839a005c00884290d7a14ec2978833092e2d844ec89d1050609544d448339126229c450828304aa225235ec9cf092e226a273c1f90562452a214c85b03ea07fc8b943eb8a56230429d86df119d0c1e55f86830d0e0bf417c82f305fe0e441cc88e3060e22d445988ad1106230423c832b117e139c4578229044e10a41f584730ca3005445d44e785fe0c1c47188c1110611e419588bf05fa22b417c88b305e622d455f86830d0e07340e79305078622ec00a8be517e111ce5fd8b9886570bfc44182fd115a0be445982f3116a2afc311816d000a0b5c1c883990712102c195863b118622a423988af00e2073c0bd80dd1c9d11ce0038005039a08a447885a5118e0c4c557828306960c7c5cc84e703fe216a195c88304d206ec16b839107322334374832b0a1e11cc4578229044e169402286bd10e221d43898c2701660d4c03b8c85116111ce20580050b02084c0e7804f0b6a01c42ec8e64860f238c55f86830d0e073417e82f905e60e441cc8b35060e248c490892b111611e43288227123a0c9c9828929009e20cc31d893708e616d47378e8905623a6a419c92102da24b40bd84cf01b6142446b8c751065194617e83071256238c4458479166a2afc3438651260a24a2328c2fd11160be449082f3124606e455f8687000a0b5c1c883990712102c038822908e618ec478892d062624cc2678509124a1bb413689ea88e7102c2c0889c860f0c1c59a88e3157e1a1c002858105f20bcc16b839107320e24008889311362684982889900e211cc11486510c7622762e8849507d5194644881b90b061604328889d11e2133c284831311462254376826b13d70d2c6b149a191220734113888d039e216c141831311290c1e59a88e3060d23764a389eb13cd0e060fb8dd8860f2afc341868705fa0be417982d707220e641c0863b060e248c490892d17f6036c6d3430797320c1c5fd8c3d1332036c6d681f71b410c1e5cc816d039a25cc448897d185e25fc23c82691bea368c26782b301b2044446d875702f61c4c18343818c4605b40028581039a29dc2478495080a1744114807102f6303c5cc8381185e25ec6f58e6b1bdd0e065fd89951126268446e899d0ab2035c2d78380981f16042e88921126e24a449988d70b5e301c6074bfb987a0ac45fd8de0987b07346e782931b4530be4b989210cfa0ac40fb8de0966b0f0c4718abf0d06073417e82f905e630bc59a8c331246222c00988590cfa30e41498bfb1b4530e670583cf1c192fee14982b11b6919f60e6867c966b07344b98921150a2cd442c8c3517f637b261ac1f71bce0f3c6f44c33839a2a1459a8859052636b4618c1f71b4521666eb88591ba930be55f82fd05f20bcc4c9892712ee2a1461189a905062e665cc8dd298470e441c4831298430c347044c1f9256249c1dc892e950b004400b889691c72afc3438007000a0bf417c82f305fe0e441c48a850786238c45d88b5116622b459a828317370c4c5574b3597e22dcc5cc48e38d0e2afc2c1800705fa0be417982ff07220e645cd8229044e018403288e30c761292471ca85078605b400385810ba2126418d8bab0a8a040c56a88e3166a25dc4f08ac091c70f0c47188eb1581303e06b838097371a1c55f8a8507861a0c17e82f905e60e441c48313173625cc4908977002e37445cc837f03ee2fee1588e3a973307345cc4b9b9736248c493892505062dcc7058e0d079e38425b9cb7307a60f5c9034bf19ba644641e9911c973707345cd8943132226a40e780171ba62f966f082b11b9d2e6e0e68b9b16c2005c1418945039e216a5cdc1cd1ba2073c4a08283173337940fb8e10950b05b424b8a8507d12e4615782b11ef12d8649180171325) (ReplayFast.packedGroup 6 0x10f42d084112695170e1e985c3188d1ff63fe887a97cb0194161867097af07dc1588a968c5b0f5c316436382ae0d8c0ad4bc787ae07fc0ea8b970b2d18b6158862c976b4d3c1d94b9b8b3a103c5414b61886e4e5c5874b438fae1e0c5ef822d07612cd62bf8b2589f612a22bbc57f0aee1f72560c439178d2afe3188abd901a2052542c59b029929de05f809c829f15fc0a784a88e7b0dc439e4a2981f606c2222c475088927ee17d820693d715bc1e2846c93a30e1c1c982529343150423542039722080c7b5499586de1b7a4a0c5d1186e1752478c043007639da471c1f5119f0ac4534489d9f0a404484790d921822b3c8514863809a035c6ba48419822269c342469184fe2de22dfc63b0d210d3e2df861a83270d3c0c9472b81d20b7408844cd899a1caa296c52d0d65201617f84e102450d8e1b181b08edb03ec39ec54b03591c0655e870c8d0f1474247831a888b14d42224685890a2ed2341d10723a6087473a4651a3a2474c30291d485c70b8c402457981a61de42a281008ad708ec78f43eb86660d8418c43e9985a153c22b845309460ad43e343078af24cda0a5c86310350196003858300ca2bec0a542f38cba259a0a5c06502da0bf417982ff029622d41948b61060d0ca626e848906350c1e17c82f3029625cc17f8307000a0bf41f5414b80ca052c183816d05fa0be417f86ef063611c424684890916229c1888a4f11222614194858f12ed0ca613481cd1bda15ac0ed895686232a14328888284070acc7dd4065829605b400381cd05e60bfc39e831100ca080c5cc832906361a1437181030cf90ca6188814b04062e64032873d060e073417c82f305fe157c45483e90cfa0f0c157868313c237a2101c0650e7a052c183816d0b06001417e82f905e60bfc1cc803709ba110418d82030c321b5c33a4203915207341cc83890652093c10188b312fa26144ab85e503b640ec076898084070734194824f04060dfc2c1800703b61c044b485e116c625c2101c20321f64484157902a840707440fb926f052a48aa0e8c1d123410196188873d02960c1c0b68005039a0bf417c82f305fe0e641c488b512e6265c0dc80650d0600c401b84dd08820c6c101899d0652093c4ac85e5234243ec0e8c29522ed019617f82f3116a06e44cb82f912e60c4439e814b060e05b400281cd05fa0b5c1c8839907120744018803709ba110418d8203133a0ca4127895900ca07dc2f2910e86531b5c2fc42038caa265c16b8391073218642ed86d70c02269464280930dce02e447f822706ba250497c832704c64c3a0e8c2f305f225cc188868682df293c4b94135913a4a746e3406592e626744ac826b026a20fc420876d03a2080c0e78941044e019402289fb132a0ca406b851102dd231e4b189ef0bc627ca45fcb8d05061462454c007020522760e686e3056e3862380c99703b6258a188c73d029605b417f800f0dde0c6c1888701110600541f488ba8e031cf40b686ef06360c44007814b150a0fa61e383e88ddf160c0038bb686230e6439e800f019a0c442c1800717da180c2c18007039a0e641c480a3049e2d8c2fc43118abe0e6439e800f019a01dc377814b060e001c00281cd05fa0bcc17f839107121a2421488a90caa2274463801716c2274c1418619117e26a430085db13b20c44049835725f2049c3808900918f01dc003800507220e641c488b5118e0a0c30c88bf155e176c46788e306220d5c97c88ab024e1c0643f87770e01238e2c1800717d922fe0e683990712152c05185f3049d1bbe007873d029605b417c82ff073222cc3778017112225dc06684dd063622a626e8a2907d11cf60a582f905fe22a439e88b30dde005c448849712ed22a617f82f905fa229c34388b305e625cc0a5800702062604076867c8ad707341cc8389190a093c03b85db0ad5229e0028031092e00da39ec8a7092e0bfc17982fd02961cf40038005039a0e441c4842905060c4c44a8011155d229e17f82f305fa052c39e81cd07220e242148283114e005c18989a8914f001c0028b9a913b230400b89ce90eb22c4008888e90b746640ff90fa8e7b22d45b08011092e224a341cde51be60a546e7414b860e1a0c0a5868887d700dc527414b82960be417e8921060e001417982ff09ba00dc1f546838d0a0be417e892105e6248c183816d000e001417f839107121a0c42d8037092e0c6c43a85430a961b1c189893111ee24dc492815d0e7921d6179885f8b0619d242dc14b05f20bf44908687860e293a341c2fd02960be44908307000a0bfc0188a4e88e7222c0028031125622b4491800701fe23dc04e80e90102361a1f5c8ad000e040c5928db71b7a0a546e2414b85fa0bfc45681b905f22484179892305ae0e441c4847307d619543418497092a222c499826d0dda2c94189892505060d2c18f814a8d0722b442d89230786249c5b98283062624921f5c3eb060e1a22239c3eb060e1a2417983eb02da0c6c2c1800716c619d21f5c00f05fa0bfc456800705e613740818b25124e0f1456083d107a641a2195d061205e0a54842430782da001c17e82f305fe1a1c341830707d60cac49188ad08e6216c18d854901fe2b54497865d20a1216e24684891067222c273c013124d11ce17e82ff065622b41f58307157e1a0c343816d05e6139c18d8471091a11cc24484d3124d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7e40ff8ee2995f073477681f51e0132b61bf8b3f1e1932ae1bf82b120a132a680482b12035329e8118ca58b8a3dba650c9710cae25b264ec9c90cae2702163c2c70f69015e02b8293052a3faa02bc0571f3532664c686571311325e32b865b1349286650c865d133d2b4e1e284dd15a532560e6933f1df5324e057907899230abc1bf4c8f878a137c5694c8d991a041a569c16d15a532366628c83839a320a645c0070b064d3a5afc1cd0892112c1284a0f81163c62505c0831e310f8624783e08c2f16cc2da8a0a8967185c2594833839a24cc4e9894f10662612463c8c7121f2d7c2f385e5141d04c6228831a825b04b4098812b121d321e293864e986b07342678c3503fe07d48c04c35839a386c42ccc3510b1320e1af82ce98ff0dc40514c7d862219f263bc07f1ea112be28084ae986305f456a80ef11690f8626e83e08ffb1ff46188f9498eb00ec72a4c7389c20a9c0838545063531b683a907908723b4231ac65d0c6a0b8a635c01718d3216c70d81f71bcd043e6a4810e8b9f173c1444c67874e1c1a354c6a9266d31863348b8898bb114c19483c483170e9c1e78a83031615f2628c3a707a210dc38342018b1e080256ec0b90c811f2e01e841115b91c6652587cb0e311076138836708390eee1d483ba90df0274437809e986307d40ff8fb28eb707fc4794639a05a408c14b8f6885c7197431c42a185c61d6c15048638026218a5fac58517b30734104442d8a4610b22e2c2930536417a14fc33f053d10b62e2842c9067073c26742f985f216fe2c18007176e160c03280070b7e129206bc0d701b225fa239c109106611ca5bdc27f04112af65c88f6e899f216c42c83d707a244da171c4cf05c52ace12e801126bd216e6ea912b03f243da0b4c1690fae1c923fecdad1862368236acd771b0207dc6408d7885ff138417f868e85fb0bf410446c583ea07dc6ff468b84763b0231ec30b10b637c2185c1f503ee38da17cc2f90c420c2a31cc3570da918d63fe84be861718d4185861b07261b1231ac6390b090be617c863d0d1618d42c2463d85f20e442c286350d12159c363434f8dce14dc32e932e85f318e41a783990d150a7e17c863d053d2a5e96a936d197d174e01e85d294930a6c65481f714922122522c747109128fe01e89dc946b0f3c5784a1f9bf637441bf81cd1bfe082c1f281f712f30f3c493486983ee2a5a3a5c5410a8a028a3a0c0030e5b0b2c6284725875215f238fcabd19510fde01d8bd8879b01bc51a8070836f122424b809c81e70f3c5da40f18896101206fc0e11a320f1406f80f101a6038468c8103004a0f1c0708d1901be03c406981070a92313400440f181c2346406f81b9037606d466380f11a020f141e381eb03da00b40178a1f0a9202643de40f181e6324468680e11a3206e40dd81b5055e03c43a5874d25f61e2c3938d2f0a9e0f1c68f843500820232079c0e11a320f1c0708d19183234bc22b8d1f0b4203cc1578d0c81e7344c1d381b9036a03c43a6881a81c3038462f8d1307a232b468683cd0e81038607080f3086a06dc001800701aa034c62e8cdb18fa00fc0218c910e22347a0e5c4f5081106de079843501c2072c66d81b717c6347a0dbc4350396336c0db81bb007a01041fb8c7d192202e44508672836f06dc0dd81b509f6347c01e804118fa324405c86731112052444341cb837206ec0da803b007e010c63e8c911a3e02e433988891106101420485830a8a2eb421240f39a2634941e78bdf0f9e1cfc6568ceb10d20a4c68640e19a2603841e78d2481c30ea451f871f25222f7c5228c5f01be03cc68f80e118fa344c1d48435087210dc6488d2f16ea4ab468082330e4a034c66381cb1a191c96339858317691c7e1d486fa83870f44559840109ca0ecc25584a281e7344c0dc81bb036a070c69780f3198e1c9462f83d100321c7c97d872d086a11740468c908e5b06e468981bb07a2006438e87c516f61012079c1c31a5e038463e821b075206e40da80f30e0612f43a68d3701e218841548a910ce219d45fa84a509b20ad43ac41c3948a317c06f81c3198e038463e83a9037606d45fa843512f21bec38384bd0e5a0f2469b808d0c4232441bd82a70ce12fd65f18c6719b5291668983a9037206ec1e88bf48387344c0708c7d075206e40dd872518be0f4400c8a450e4210d45d181c31a551c960708c7d01a634ec1d4800b001234342c18725164a336a1ffc0d3022e040a079c1b9036a03ca070cd1301c212ac6308cdb01aa128c1ff8d3a98c334341d48c6087ff06dc0dd84e509f6347c20885a307fd03861d480e11959319e69d87251a1931863928d3a97eb2fd400c4725836e06d4186813a80ab1c9402a40e181c21bda62ec03b0012035466d4c578e02304c19b817a98ab13ec2514c5389b60c6a3a0c1b9037621a400c871d0e8131460818c4f8df219c2626c16d078a310437a831a8f6712343d940f38df61d240794a45837206ec00c8a4514850bde1e782f69583103c5604c4b89261752624c56f2625310e0208b3a987b09bc1148ba3044d30e62a28c9a986f000c619c4a9142f129428ac3c71882150428a8beb0635064e0598a17032530be2a084870635309e26c867098230a4c1e54c0f870e0e4c1264b8582ba055c19b8b848f67025c3d94bfb84e2081c1c4824c97e319e4968881690f7) (ReplayFast.packedGroup 6 0x2c3a6a5c0011555352600091ac9a8f0a8c47e8369035135160008fbe953f0ac454f4d438002011c8df4d418002470a69ec0410b9934ee37e8f0e9a7313bc18d4d298a920a323fbc4d70fed03f61b480fc9a47396c738830d1d05061e2d98186903309bc13988189a3307fc0ea4501898a14021f4c0d307d11c1e1d4870695c306ec57046b9864a1ae2400c3ab10012e3612b8b8c99531dbc65446358a6e18d2560c041158127ae26e89ea8edf039c3b74cfb895634a2351c59f0d452ace23c8ab2986f0d74691442d892210b2514c36914511db61b4876c97a709d45e94ab181a22ac2322c5410c8930be3108c368a2f145c6174b3581aa2cd262fc0d3029d1a1e26b868681bf037c62f40e181c23462379c3a90de533e6068810098ef08ac13b92b09627125c0168b12986b0a4c7784b198492028a4fac36d06ce03fa4a9c1cd186a254c26749db92da22c44af8cfb123d241e642829c8ab3276c48380811131013e2458005091a00d40e6804f04a2247c4b4895f0b1e31da027c005090e122c246803502da112c3df804f123a251467c888c809f001401a80710d0627d42ac8933124e222c494844d07a6013c58c45598ab2301c69c49f5800a00d403888d91a7227d42d988a29a7316042c184b719f2226269bcc070ab134d614e864e9a67287c6fc4d318a5a443a697c21d1e2d34b60da81b9115534ae33e893e9a5334a42b48625131134a631585689a4f001401a8cc71a4b02fc20945e792fa179c4ab4d238a7e0652690c52d1c8d347e10e91f2989712646254d1d918e3c6268dc52d23d5345e4ab897d011623ea68ac2b1056640ea47fc8ff132e022c4ac4b8d971a32b44b14d0d93a617944e749d5800a00cc49f451b93aa146a66dcdf90786287a35ec8910d7a336c5c64131813a118c0984d0b839a0274128830b1a16343231ec63d000a00d404d8d0b1a2a247c49985e5125534564ea8c769a270e640924889800a19f40198391150101fe4448909113601fc4b14d0fa5e2181a686ccaf1b15342e4448d098a5a258a664ccc91e090c2e0e6830a98ef32bc6c8463d800a00d40e68c7713aa18f48a34c77813623dc445891f0a3631da600c22b1802174265ec1cd197930061a18a80974f399474482951d312dce2c185810c920a8a056c2af056202b258ac1cd162923a6130826d111d035e47480d711b527d602781f30ab123360e6836d049d214e39e8853035905de02b921d02ee44621bbc2a3118a232445988bb119a230431383b900ae4872087c2eb021e0dda4d2c37109c219a443b499b87a6249a4ccc99712b2179c4d2493784864c1a296c23b06fd1406280852c925b0a042ef44b39242208c25940d791d2035c45948c3839a2e9a314c0511d0110a621484e78622222c27388ac8853293c4c4892119ee25da195c1cd16e610a449342a1915a248449682a1126d037600381030b0619c406e832b119222cc46188b50c5223a4600432b8656267c4b989990c52036c800432b839a03b481e8abd0656035c46d40dd800e040c4ff899b13ea260431480dd1801341e83a832b13c1236646c892891d3037447488c29a0b0734527810b0ff9340e33682d2962b35e494a8d7684f709d413d430b8c7a0c2c87d81f9228d251e1c9824e8e5f0e1c58a40518e5e01444a34d0193b2274c2f1895e992f07341b4936a9433325c50c89fe99ff07341b68d5c992f325c5018659133533661b487f4941307341b68cd893ab33fc504858f13a933fe2c6859113a533f60e6831106160e0421b8de91c4a07dc6eb4381839a38b41c08dea861707346ee830b1be133ee00b8cf699bb163436748e595ee251239bc0110e6d236649985b312390146397805111b1221e4458927124222b40098a4e8e5f221c025872e910f221c02788e499b7224c141889497cb095c4f7899d137a26141418b8c92a70f440fa91888e5f014444c46d583de001401a85810b06156430b872f0daa226230bc61712a515660e68e6f1cca07d46c140518ab2014444647ed839a09f401482068c27160c5f2427b8932122c04f80050922160424a84051882160c3f6827b0c2609fc44f8cc719b633e44a284b7139e33744af4cf9802a287c61a4cf78b2237fa66dc92f123a24ac66d892699eb073413a824e99e7027c15c4ced808a05aa675c04f0b6605aa671cce3125d338600281cd19c1338e4958445124d338617d80330415254e4a785af12a5110e24c844299bb013c04181f31c95227e44f888d1136225c66dc3b90d05220e4d5848f135120ee0038103113e224c445888301da13a2221c48d0826024c2fe420184da076c16d8200882707342468cbd0bf9080600a820081671c4c3f9883b0166110c209820c88a3114404f84990bf9030622882430182027a53bc1cd04e2081c53b824c99b309c4127488999b223e4041888899b3022c040888e99ab01946624cd180ca333e0e68ccd96f6331a664c1f71de1331e0028499092a00d2662c1cd16f51a2e1bf868b2099330e04d848d01451b5600a86d499831604243848b0ba132f6139824c9977160c0038bac996f0f444934aed839a093c1288273013919f600281cd15d913a60e6867d09d232da618cc3115aa22aa274c1f509d132e647c80eb116132de0e6867d203e07e4814475b8eb6293a65acbad063532ce3628dd103f2442a657c1cd195e)) (q (ReplayFast.packedGroup 6 0x46fa354c2a513951a261d583a70d12470234ac0d3020d1a2653083a7238d189620284070892261a1cfc39f020d185611487c1045516de069839a81b30eac1d380d9238115ee18d84d92649008613e849300be008406740d981b2148e1e38a488a3b024c64d44a18d9a1aa2220caff054a26fa1efcfe91fde1ab47f54205921646ba097c4a90946187c41e40d981b2292206dc0950065036620183e911aa114c1d3854f01b2036c2b381c1025e41a20e0c62118ba0a62097c6dd040a0e9c91f8e1b24861b341e284df11a2042c7f040db88062354229854f090e0c6c28e84a30942035431086dd0a450366243812f174a04bc20183e911aa114c2a7848707be03645f583a720d61284310861f078a1b74837844120da1b342bd40d9874e153c06c8e1f17d61284310861f1fc60f1492684412496042c26f8679119503662b3845708a6153c1e289eb0f8e137c25184a101aa188430f81ab0dba070406c882f0d86036c36688f50af719e450d40db874e494486a817f0c4903661d380c901b2036c3668e9283830e9c7c181c11fc9036e1d380d90d9a388405380da81b3036446843df874e115c787412f91aa114c2018487025e08cc2bd83c503da28b434383df0fde128c18d836b01aa148a2bdc12f08ae0e9c2a78d3a825f100c1f488d508ae114c1d3854f08160f1434383df09461284211876b01aa188430f812f241e492c926912f0d763f8c83582b3052e21b2097c6dd03560e9c0978689249104be21a857b025e181430a882d140e25ac41487930b6e1a5450848d588ae114c1d3854f080623541f489eb17d6491425184a101aa188430f90d70356263a46ac76b0806114c243831b0a4a147422b8453074e128c1f480d520e23ce474a8fe721ae06ac46a490b87fa42ba2d7c5af12a1148e1d384070a462bfc15289cb138e1a544dd46258c4a242a46ac17f11a9189648b8625123123560b088d494c30e9c1d4854f237d296e43780cf26d20e2c99649fd83ee233a344c3a70d9a1a2447a906c931f0e9c92a925320e23ce433c817f122d23d61d390d32496494c0e08f36910b0a944ae46898cf21a2450d426787560e9c8e040db8216221206cc9fd01b603644c7826711e929261d383a9237d27762ce89dc8e631f9c3984879861a3f3a42dcc6910b61fac0ff91808cd719ac5c444bb89760ec20fcc57510f207e2426c6df1099261e27a8d388847108c20f831a91fb23f45c34911a61642b247ec9950dbe17f41c5931c91a70e9c1f183b090e312b42b247eb83ea216a0fcc1f90b291ede7238d2f1dc91d9e138927c8d77491c748821d225d1a668a3914b08d2453215ac2b509ae0c6a331c4bd169d01ae366806a8c170adc25e8663197d143e2568a488837202c95f83d703fe1d9c5f044158b46207a1ead357043e1e32192c0010afe0c920fdc1fb1ce10c963c18bb483f707ec739421f875634f20fdc1fb159639ea0fec04108721c1a0fdce611cf20a540fd8ce50f46087c30541fb83f639e473081fd03ee07bc15481eb029e39b20fec1fd095639e473087b707aa0a540ea877f255e30ec41087810f060e9c1da86310c660c9420a86990a1e1aec43887eb08360fd42e647b7852a087c50941fb9cf20f3c0fd83b3043f12ac0fec0010afe12920fdce61052a39e43e6878325a61eac0ea81d703f630ec67281f703fa0c841a5821f262a172463d8c790f6d053e000814e906f01242e1474f821203fa118c23b0e4e4bf411842bd86960b7c15e473587a2319a398c7cd16650d3e263834e8dfb247c004405d915a296c02e80088d6b134c2658b5a81eb109c5ed40878752021c53080f50e9e1d340448702810f0ea437e87d9077e022c04386b48dfb4b741be8085250518fe33c87350cc1155e0f68557078d17ae616840708460c6a22dc45b0635156e580877c85a3168c3844273835615241e3425385f62f2a035c5990bd5011e0f68a2d14ae0e2c168400180020eac03540019a8a3524000855b008e2aac1398d40808f00040238d551a9235148ae803f04a501ae6a1806b0002355c2a791c687b307dc5314273959e4412129caef220906a61498aa70f7501ae6a48d410002011c6aa81a904a6351448880d31a8630fc1399037204a08ec03542738002011c6aa81a904a635144888273007e350c61f85db02fe1bf439842739a86094c61f81a9008e355400088d304e60f646a04253808e3554129803f0ab703546ad42738002035456c42539a8a35046a180470c7e0a4c12986b1106e156c139823303d235640f6455b83522a52139c5db0b4a18140978435078629fc4c3896b179a274414e42539a82350c2ed80471aaa00042e687810f7634640f781eb03d20d9c1198253073209cc00180d501a620ac1e38031086a372c37f8dbe87b30f6406a90a0835318fc06a8d411a9206a46a580010b1245720d4cd451a920a6c3118d4b000242b415180471aaa039c01f817f03521bdc2e692bf0ab506a647e8d4703520db40f64a9580022a52531cd510f7524465318911154608ec0fb8abb1271011e31f80471a91357e5ba8c2b1ab30aa40f78794808f357c6ac8001008e351414991bf22ba30643588ac9238d357e6a48d451a8218fc0008acf155535765ff87ba9ab700048564d599a864e746abc001238135560008f0e9aa30e0c3c04d4f80862772587c3ab0b9a) (q (ReplayFast.packedGroup 6 0x26d40038005038a102461c883907c2160c31a89910cea041c0778caa838b0a944d7812d02da160c0038005088220e45d584fd191e150c4da89c9038a18d44c88675020e03bc32e8c6c838b2eac0b684fd0a86001c15280050882071441c456b839a1a247a4444190522eaa096c2a5000e0014220812d105a190419e86010ad626bc41c8519105226e48ff91e109d642da414c16d0a8a13f219ec007039a09444fa833c8ad704b432084410ad618043a54641800e2e74080456b87c20dfc414830d23ce3c7c2b58640905b04b4003817d020120a68588ed90a5a190621e89628c6b07341288c0f190a01b42fc41c5935e256c3008519141d04b622082a502da001c0028641038a2abc4d78839025a26e427e8543136a272407584cb0c6a256c0458ec08c6b073412886870bb618d44c8412d800e0a943208005107226bc096895b01163c7c76c84eb1e2504b627282a50c8205b40e68c0f0d0e264409683e1000e07346748ca8825b04b499888de8d0f073434347ef8a5a42da3f0c3e120161f061869052838b0714760844102da160c00381cd09520f1c27e82050a861f041288c0f190a176c2fc806d0fc210e482347e1800e00144f6880f13e6230426586348f831804826843f1a110716320844107c205b40e68bab09fa15842a181c50aea060c51b86010d2e1d2c2b5823b0f4f0c3476c474b87c242dc18691fe8d2f32e44b34687830628da320c583000e1fa425445b3943241422bacad5055e30c453a444188121014152816d000a073427a8441063615c424983c3006627542738a1f15fe216c4924523839a1ff46d68dab12f236a2220c583000e100c08e83c3081213d4220847d040a15bc1f08583000e00140e682a3094a278426c82830a3e0b4c0c1866d06d60b34177803718b2139c527451f96da265a23ec11d07860a944d489af0a3e11f41dc89b48a3f160c0038403896212921f0c2a502da160c00385b317560f841198523195a15d420285fd0c0212442a18b9d0636100c5d68441094a12c428f457587c2148c6568bab0b66160c00385410c8a18942528bad0962110414682a30ae9148e2d9816d0b06001c320845b175a2eac0b683e104661d2c2d9864108b6001c2c184a509620a8c3828645054a001434380db012a0f340ba8523135626a4557889512ea218c46f452382da2eac2d9864108b6191400283cd02ea001c2c184a509620a8c2918d2312f6236c02688908d0f2eac0b683e104661d2c2d9864108b6001c2c184a509620a8c26c845d05321b740e6810105a6286429187e120c119060038583175605b41f082330e9612942d9939d054a101404f84030d0e124c4d489af136a0c6c1dc84b108f914561c582810c810f86152851512b62eac2d9816d0b06001c34b83e10a822d7c3b5cbb706350f865d5869715a616cc20283e10a2a0a944d789b517561a5c56989a9077246ba35dc22b12851a5e1528515136a256c5d585b30b06001c4e086970a86194c3c985f3080a0f1c4d789bd094a1a1c4d483b90b16486234bc2a50a2a26d42c1866d193a46ea28ac515175616cc20284f50805145635d8bab237a05b42c180070b02150432284a50a2a25c434b896f0ed6136431d831b0ef6122c1fd476b92ce1aec2c1866d194246ea28ad1bd175616cc2a080070b0605b42528705122214541028b5f063612c4151852323660f3c4bb470992c225941d6895e8d772eac2a185b30b06001c2528403080a1aec382c48905691aee2d98bab0a86100c2028653000e160c2528515040a46f44af8911079e46ca201cbab000e160c2528515040a440c2d984030d0e1c1421184250d7608a4691822b043a2bda382cbab000e160c2528515040a12c4151852313c11aee21184250452348c1158b548d53258c4b383b912bd16d60b6854109f916ce06c91ad237a2c9c8558803071a207a2d7c9af13e61a5c4f845758a4623ec4c088b301d64102291cac32205147e1518007000a25d441c89b5155e03ac653447d85460a94102817712e911563008b8c8883160c0038bad07570a3408043a787a61e9c2ba4267839a4d52114d1b5152642d20e0c70901b30eac1d380d9238104be23589a1025d06060cd831a81b329249ce81c11492153c114851f01b209444e881cd0301036606c8b2d04cd08a606c8b2d0452099e13383a715fe2212114ca49078e08a40e08a4901b2111c1e2814f17d61152114c5230e0a11042d7826f1492153c4e88228838303640e0840488830e9c8e241c181b22cb41d38aff01b216cc27a8a490a9e13bc223898703821b74596939d0986099c06c82a5136625744d689b71396142464d85370dce240c4f583c5036a2a244e184df0882195c45c847d01d61aca2d9c0d9080d16c61b286e08b5f03642d785b30b6216d44f245b381b227a42d98a0c8d230c34144445b8896116a2d7c0d912aa16bc4a441658baa17441a181648d133c4c11d91608753034c0d2839a84cf0e9c1d48267237d19ae24c809e84cf099c34485db01b20e9c3358bdd1a7519ae33586890bb608cc0f48691078919ae133868901b219ac2f18b2d08830e9c220466b8d76292413386890bb608cc06c83a717ba0f1c69d845303da2cb43358aff0d511aee13386890bb608cc1d386bb1a7629241e381ed08a630cc06a8aff054a2e4c4e546bb84ce03641d383a917ba) (ReplayFast.packedGroup 6 0xb4a095c2a50cba26d2078c007054a001441c835d0a7e004c2ed804b00ee0f840e692f710fe1ddc61b80e705a632444c8401380960f84152800701e2004c095828d025a0c0c4c8428d854a04ac14686dd139226d41a48c9d0cba01944618990869304ac14686dd00260a944d7804b0692068c8fe89c90a32178467a89bc869304ac14686dd054a004c4d780f1210206b41b68518851b160c0038bed054a004c1468991025603c41f080070607041c655412b8026012c2c1812b051a19d42a586db15da028a146c04b025a06940a0412b8caa0a9400989af009601dc2c18007000a073408489c90cea19b40968369028203ec557812b0a3a107467a8895124a00c44de80110bc237c46ee81f7108104ae152804b002604244e489b5135e14d403b816d12b6027c28c835b25ee21f43f984451352125c26e831a82131b843c98c7e8027012c0b68583000e004c08482990cea194c2a38b6506e2330c3b54109854a26d4009899104be272432e812b0212012c0b686ef08b602ba12fc5470db904ae1a4835716ca2722084c2a50026270408488b7136a264432d82df0992012c1f0816d000e04ac0838099012a256c44a81bb222602bc12f825708b625d426d852684af1bac14a828f074104ae1528013132203c465583e082130a944c880f107c2001c08481031955004e07882a5136a012c1f08007000a07340958099012a0da40a0895b112a2d9407d825f13922abc373835b00260b3c3fa806505da249401889c1193a25d4008843b051e3782009c2a5136a0014003812b028203ec55784cb009602644ad836916ca272429b8095112a097c2a480f100ee05b42c1865505320ca44d48483002602d439987fb097d04ae025816d0b06001c09582310532019456d810109c208d622d88088463001c0e68cd705a504ae15289b5000e001441c853901e2012c03b8583039a0d241c5836b06ce06544ad8cc30eee21fc11882d3020204ac2544231939226d429c865525ee178c5a589bc81e30a9402583e10b06001c073837f055e26440788141101204b20a0c1cd05a6160c39e83690cda0194166412d81460d9c57640f181ce073415283e106fe0abc4c882d3009605b42c18007094a03c422d84d9053103c60038583095213d4025816d080a21bc249847d063502be05791e4809b03c42258493013d012e1188421009605042a48459009a095c0968ed8809b073402584210282116412885490462013415280eb0d16256a0a0c421009a012c1528583000e00141468d2d1756129427286450e0a08d44da8839135603ac4d4853901b211ec02682a5000a001c55784cb04620f841bf8ec12016332c01f85cd17861ea43b092c30282144435942358842012c0038583094a1c140028441009a0a3411883e1039a1f841028aff08920aa434382d30d2e1954218890107a20f3c11a90891b9207145a64235809a22ac1bf834d009610845d5864504620f840968303061a189469f8f1f09b208d42198914886308c43f083e108620c340bf8f1e886303641bf83e11db2422404281c5086103ae003800501d62aba240c4810b161b3a224cad518622312220c0070842012c0b685830a9e111c3e384a484af07341288231009a1f843a5852d0d2d08c6026804b000e34a408040eb936a03ac41c41ab927e139c03c412d86fe012c21a83e1061a1d2c3f082311e3d01e628d8dfe809b012c00380790a922e7464d81ab14523134026812d04ae122c2fd404d80f22e742c1804b0a9228a433a8c9b009a0f841bf8ed9217616bc15884490fde256203cc0d9009a012c210844106fe3b6485e85af091a112422390b7215e167c11d88f9111e15f403c8b3a8b5f04ac5d544418842013402583e102da160c0e682510ca62d7c2fa84590636137c270866d142a1a1c654899f143226744c9858b21d1109615781070fc10d3e1a789b48843012c0bcc583000e2022096c16d0636119c26f83c482571504220404d80960f84152816d0b06001c5d680810636122c5d584e509fa2d7c224812b137a256c026812d1a623b92096c2931f9e3f2406c859f0bc6052a095c3e102561ee2026c04b08922d7c243848d054a05b444a89ab12ea256c99988df0d8201346908e7c825703641bf83e1061a1d2c78f803f0b5a47c2040c583000e2bea025c3e102da02040258179025a1ee41868bab1052242409588e7266625f41498fce825b05e409690bd21120f841528583000e2ddc0e2897d0f1e2d8c2d741cb839a303c48341c585263dfa0bcc08102f2081402583e1038a3b6421c90b0838b0c348f384391e3d05e64e2812d82da012c27e8baa8097020409683e1080a012c0e584410842107c1158d230452252c10e87b9065d012e204812d009613d4220404b880a02040b681cd08421244249841f091e08ac69183c3040a07146078179113e23ac02588e4838b071411580810bfa24f43a5843f0f6d07161158081046617f43a5843f0bca1edc4a74081825a0a944d781c5080a02044ad86350882108420f84250d7518d615289af038a1024040895b000e00142a185450c0214645078838888305b42c180071969109610983c7080a1084249841f091e227c04187b6810307142048405054a26bc09681cd181e30f44a18441000e0a940028c391072160c2a1836f197a2eb444a8425084602043db4441854a)))) (q (q (ReplayFast.packedGroup 6 0x12c0b6858308b62eac22e811d0c8a2bfc0d3870912be12c426c83cf05460a6434c88f312ad069e009804b08ba1d2c2c180070bc61294025845d02da116c2c184b109b20a8c134829904be26320bcc0930026012c0b681a702f2116c5d5811d0c8a274c4f18aff075a27dc25882a304d226120bcc179034d06b60258583000e4e7440441a78126004c02580a30bfa27bc077874b0212243a049c013009605b42c180f10126069c18d81ad0fc206ec05181a3047e1804368876d04b2138c00983c7040a12c415189e104d3004c1f08a6f04c31ee484442598096069c0b680f1023a0c6a11fc1bb009624b404f4235867e2dca0edc5e7131906ee02580f1034e024c0dd804b03b611740bc41db8096025400981ad0fc205b407881a70636024c2c18007000a0a642528bad023a12c408182a30066336421441ad834e06b421a81da835b0dfc1f082af01ce004c02580a310a61cf40d6874b06d226620edc37f07c20abc073816d0096069c2c18007000a12a427e81db0146050440741db8096039c28a845d169506ee2c181bb0be20a6436e41bb82da0c6c0098583000e07343368bad02021f841698448834f012c0778081014503be025801307c22bcc0d2854b0a921d2c3f0814103b5024e009804b07c20194049874b01de06ec0d381a50a96152456d87e103b732444cc41bb809603c40cac16d0257160c003876a81e3122c33540ef809605b42c1800701461bbc11a409399aa012c0b6800708a2024c051845d08c615ea049c04b08a2004c1f0816d000a2bcc18d84e109ba00dc0498601012a139c059cc211b91024e00389a50575004e02582a502da160c003801301e208fc12c86d70db2024c228831b016626f42f880a3134a1b42059c2a501e2160c11f816d0026096436b804b0126114418d8c271362130c4c8895b06a6195403b83e1000e001430182610bfa11742da89b906fe0abc0ed89250166225404a827d107214cc0ca812b0ee6019417a9319138213344ba40b3854a08fc4c883e10026012c04986030bfa11742c180f102da096436b84510636309c2da837f055e26e437689b10caa06ec24285011369024e1f082a5047e2644009804b048603c412c86d90dae160c368806506320c7405985f3137a1bb4077828d012622540dd8bd9124a0b6c38582ad06fd02ce152804b01de024c44a816d01e2004c12c86d70b0608fc36c86d1000e269418d828d0bee26bc4da85350be626f423b85db00ee1fcc0598445110503be152801304b217dc4d789b50a6a03c436b8583047e1b6436889910bb6012c03b816d000e001441c835501de06543ba87f3088a26a426e81b70635096611f885f01e108fe152823f04b2270211fc0f1054a19a411f89c884b309a40788013054a160c33b866d04b2194c2f8895b04c226f212cc0f10026160c33b866d0db209a402582a5039a09640a082cd01460bbc2f9892504d626f212cc2a5135e03c400985830cee19b436b89b5099209a432a85db009601dc0b6800701ce0b0c17189a904b20a3408081b709be0c6a12cc259039a256c12e820912490a36009804b054a17cc04989bd04da2252134c0f10caa004c2ed82a5000e001413489c90cd226d44e0828d0eda1cf455782c3052217dc2f989af137a11dc367858d0ece2492148c73d01ce132407880130dae19542ed804b00ee0a940b6845106360a444d782e3023a26a2171c535077211143ff84c0852306e439e80e70dd603c432a80130bb6012c152845d0be202542da89bd112a26e424284810a0226a426b89b0851b0a940788269139219a44e089b50992012c00986d90dae05b42c18007051a2b6c080829108a232d2148c0f10caa004c2ed804b054a17dc2f989af013a26f43f68477124a0ba42c68646851b001c1528005107203c413489c90cd2270437589b50caa004c2ed804b00ee0f8416b82f105da0bbc55780eb12ea2494146835912b617dc2f989af137a11dc66e428d8a7206d40ca877319e21d543da82910e7109a607885830d9619b411fc01300960a9411f895b049603c432a85db00ee001c002806515b626d4073853704d2069441c835d0e2d09a63658013009605b42c180070952129427e84d908b610144c384910bf108fe3658013009605b4003823308a2180422e84630af603c42c1866c81e3004c0258583000e03c415d823f0c021174404423f81e2160c003836d047e039c5f681ac847f0a94078804b013226bc049889508f201dc0038005047e325c4618cd9155e019449289c104d21cda11fc2a501e2012c04c89af01260aec4e480130bb601dc0b68007132208fc437828d06361bd44d489b505c62e84222428d854a03c415d89c906ae012c04c89af0126225423c81bb002617e42ed8495092226a420289ab105226e4281834e847f0a9407882bb1392012c2a281a5136a102432e8c9281e30a942c1800701e2272411f8b63132908fe15280f11392001c00288390026012c1f0816d12b6028c04d8cc308ba118c2f887590b6a2e2436f89bd098626e44c88389071609842998c9102570a944c8895b06b2004c2ed804b00ee0f840038005032a1dcc3ba87550f4208fc15581db124a1fb49918c1d155d03c600382a50026012c0b681cd0d9603c4095899105a60a340518cc308c60c6c4da810109c23272146c2a5039a03c40958991142a) (q (ReplayFast.packedGroup 6 0x9661c583930625065611a802d02da160c00380050b020734083835f19060c4c0ca866d07260cdc19a83390eb21a6c660864b090e123403780510412069c36a8ba7124108d6016801302da160c0038489023a1d6418d866d03363234111419586660c4a0b7c16f032a080667d85690c4e27e20cac5830b02193c7e591b9052644420b7c98112ea25fc4ab8c99131a262c67d834d0a161ae209accb306fd00b6016848902da04d4297414183ea371a09ac11d0059044e06c8aa4812f1124828402d805a025c17d80eb9976048206dc2d3054e19b204bc02d1976047c0168cbb02da001401a848d0636088c611812081272864649402d805a03ac0498095891a3382049c0970b0600b407582ef0ce20bd404a80070952004c27d84a501020f140b68467063612c406d809302dd036e6118391002605b4003800501b503ae695802c812f0254016816d000a16040328cd5035a121c2468033264213fc1c985d500e21b240d38e00812b09a4016c3c5002605b42c18007000a16040e68037032a00b416981830096195411184a9094a13ec09a84e7091a025c04a80cf063606b42328d2d02aa05c426184b10cda1b6403080630d8e0a8c1958113059a175441982d713b612cc13584e90ffa03ac085834d117623244598257099d04d60168195028204d403281ad15b60d9c66141358b0600b40e682d3032a001401b866d0ca604d20a0c583005a07341698195000a00dc009819d01320b3403281350cd900b60ca8077000a00dc00981270b0605042468095089213a4456892311ee1ad40168201035a19c2100c92f124e0f14100865b035a24d2100d07d07a641d20d6c16d0b06001c040876a8283139c0ca8005006e004c0b685831076050404d819d033e06b433886750d362d942ed845106361a041518a4f12e624844bb8957040226120d6c4e7000a00dc04981ad124505060ca8005006e160c3298099151219d422480930282370a0cac005006e160c0e6823509ce065412886530d0e17d433a8093028237fa0cac195000a00dc11a84e7078a07346ff825904c2024c4918859132509662738005006e36ea0cac195091607341e2816d0b06001c169804b04460c6c23685f1047f2edc3364195800a00dc11a84e7078a07340ee8dff00ca08fc0ca856f0d1e0964130866915b617ec1b48697143e34ea130c5830cea0ae4224425989ce001401b8c7d1b8225e46df423f80ca160c2af854704461a3c0258674832b001401b8235032a077211ac3c50026001c24680cd07160e4c189822308ce06c427d815c8447004c00385410a9205720eec4e7000a00dc03c41bb881e38d20d6cdff06fe07dc6e841a78b02175430b8bb0831b052425341419326248c2c7899c826b01e4089c0f10be218641c5869a816702cc049c1cd026a024c6f240ef846a0a7206dc0db06f63022074c4e71bfd02ce4c9899f19ee248a049c1cd026a1b8c6dc404f9722088c55e404b98460d7c56d402d86aa03a40c6872a8027004c02787e10096024c0168097013205b42c180071012129422d84db047e0c8c224404f8126012c0168099086a08cc1bf801302da001c02783c9020e040415484df173e1efc102404f8166012c049802d012e0264329823300ee05b42c180070b02041c0808a150cda0d9c2708bd3063604c4243841d070a175402740b38026012c01683c5040a024c04b8099086a08cc1bf8007000a118c083841d006a02cc1d380ee805b012c0dd8141034a02740898013005a0f0c10281a706fe001c08082f10fda06b460f41418126044c1b38013005a0f0c10281a706fe001456d832305e200dc05980ef03ea266a089c37f002600b41e1820507c2044c3f082af0a3d044e0dd804b000e0694083402d8376069c1bf801300960f841e4802d03ea02cc57f811305520abc3f081a5115200ac04e411386fe024c11992830f1a1e0c64583b2805b06ec049804b028200b41918c0d034a2da2016c141012609c412c83c9034e08cc1bf8013009601dc1f088a90fc20abc0ee88b50f0a202c13082d700ca0bd44cf897309aa0a4c13a80b3022600b43ab80ef11261c4c342859484eb0504134c00f127d09860a0809304e22f6212cc2fb100d05060dd837f00260f84003814104b20aa42124259809606ec0a0809d014a096413083c9034e0dfc0098007124609a43f08bf3016600ac08042698b06073407382d315b61b5c032866c82830dfc009804b07c206943f08141055e248a130c1bb0126004c3a58aed19ea152c0bc42598126004c025838b04960dbc3a58b7902f106ee0d380ef06fe07dc1f08093046624e43c292bf0f76004c43c80d901de069c1bf81f7012608cc5528259217a0dfc07781a703ee06ec00986a10b4624c48588405023a15c212cc37f01de069c0fb81bb00260f0c4938205079e2bfa11fc005006202cc08e84e68167004c05983e08377024c02581bb0496090c1bf801307c2001c0e6820905de0bec43b81030aea1f820ddc093009606ec13a88cd0bbe02720ddc093039a08fc5768389071608240258109002606ec3a5423f80960424009874b012628240ddc17906fe069c0d6c1f701dd05e6499893b0bc224aa077c01307c242cc18691f08127004c025809302f2028c2fe80ef0e96042446341a7802609841f041798b06001c40480d9002606b4102843502f2) (ReplayFast.packedGroup 6 0x65c087829085332c8c8ed4291895600b4009816d0b0600142c081cd0d8e0e4c1a18c0f17c617f433e8bf5085a0f9c3d6805109ce35e46bb8d81149e18dc6bf42078166013c06586df0fba16fc059816d009e032c18d82910722081a148c0cb0b06073416686d084f3160c0e6867105e203ec16642258b7e05b4059804f0196089418d4231805a24ac49a8927125e19ec22287f310ad04762df80b3009e032c0b6831b0dbe08c40098583000e16040e6811d175a043c33886c7168a0e4c1c88adb17ea19f40cb8c5910b6221a118c217002605b40038155044b0d14103c6c7021f160c003811d175a12c427140cb8a96150c065404f96ee043c103801302da001c027819b18a6040a027c10f0b7e28642c1866f20a2043c2df8a19005a0f1c3c785830cde05b40e68095063608c426b81ab044a2784027917b21fe0a548d3404f809e0abc91a829b224908c60b684b1063508960e69075231e0abc90f41ab805a0f1c4b9851f1fda487c149913c821f081c05985bf002605b42c18005039a0aa411882ef05e20bb4112866d05a6039c0cd81970636130c26b80370356139c08742318b06073433682ce844b05b42c1858107220bb432786c6840f02cc10b85bf002605b40038155068a1b1c103831b0b06001c3368231020e28641358096840f02cc2df85830cda08c450c80948197004c003815702ba0d1418940b38b7e05b413c80b301960c6c06680928343089464a40cd8026001c2a1836502b9024e0098583039a024c67c8d02819300b40518973133223fc06440af92e225b432c8958812b025405740938b0619c445480950892024a065c16d070e1b1c258816d070e1b1c1c485bf0b06160469a40b382da0e1c36383890b7e004c2c1858103420c6c14883690b7e0dc450c802d016605b41c386c90026160c337819d04f20e2c002803301962e8c05740b382da0e1c1b8801303420c6c1b485bf0332067413c86c707160e2406681cd040e160c337858101660a4626b8d348167139c059427982da0e1c36385bf002609e40d0826b063509e60b683870d8e16fc009800704d60c6c13c828d89ee057213cc38904f24c6c003835f020d09e60b683870d8e160c2c08c8684d7160c2c084db190d06b603f8d1c819330d475a4095805a13e40094081886e1f2a031c02d0026067c04e402d802605b400381cd005a018c0328081012a09ac06481ad04f20c6c14683c5156233e408186c708da303c461866905f217ea13cc29101020254002826b00c606b414f806502da16040e6848b090e123413c85d50066014436186c90c760e4c06b820709ce35d2148c081012a00141358063035a0a7c064816d06861b1c31d80d7051a0c6c2468033127e139c1e28522851b018c0168007039a1a045d441ad84d60324040809500c60194016801302da001c0e681ad051a330418d84d9078a2ac467c810308da0664461866914761c540b180d70bfe19f449f84e70a450a3613580c9010202540318065005a004c00381cd04561cbc13c83c5156233e4081846d02c6230c3348aa90bf509e61358005090e1afa0d6c1ad198209e20d6c1ad00c509e613580050916121c2468071046909d66c18e1d082238ba135c081012a00b40098583000e33e40a484a88103018c0b68081065109a62fd83d707a249744a9938a84c317ec4938d01061504964d380b6812b018c270816d0a5e0494031816d000a0734243848d006a098404a8c7700e209a40bd40958b06001c04a84a484c30014092848d006a121c245858100de098466085d506862ab2130c125000a121c246806f006a122c031816d039a08ac02882610d9209a61c982fc84c308ac0ee423580a207760d38e7a824b1be403140c9805a004c003819b0a82055a04ac4870916018c2c08cc10c760fea031c0c9012a00b40928005046a00dc031801303ba066434d826107fd080667d820112fd09862c1866d19b10776016819599f2004a092c12500c600b40098ab107cd049603180950986157c2b78235005a039c0098583000e00141e280c900662ac467c810308da0aa42f8866d19b2230c27382ed021f37fc6fb8dd1021e07dc1bf410f925e24d4456892112761e5414a8657021d032665d809480c702542c18007175a018c11a812480c7077404a855f005a001c0318b891779018e11a83c5032a02542b7802d0026160c00380050ce20b241308c49197600dc62c8cf901920e4c13c831304d21f7c031815a84d3004c0028407029201d2130c02d04c2004a0eec5830cda0254016801303ba098665d8ab084470c2c71b923f196e49720eec0950abe15bc11a802d03ba045c1e287b3263d07760168235012a06540d5856f000e073462c838b059e040a0d5c56f0732046462c4195846a02540168007039a082c08b867d05de040a04ac235005a004c0b68583012a06640cd831b0916123409280fb078a1b443388a19032a0bec016823502da004c04a819b0636122c2468125090e0f142c180fb0ce206643688a19032a246c0e68261041209dc3144195800a073428d803522964674921925f1c7607d465b4125800a00cc0d54095846a00b40b68007024a308c111831b0916123404a81dd05e2041a092c235002605b40038005032a088c0aa831b091612341308035024a0772130c235005a05b40e6893f041219f41c9891b02f5))) (q (ReplayFast.packedGroup 6 0x25c4828d0d0116332204bc3cf0b1e3c440458912812b0734128802d0786258c4b4895f123e163c049c1330126498c21c925c812710fc21e925680db333c0184063806e00c42b78007073d013e016807f013a0f1c6858c1f1e2100de018856f006e344c01b80fb0b06313c009819701f600dc0e689fb0332093415d806306fe013c03691fd01262cfc69882b11c0607d4491409392e20bcc4ac406d805a0f1c01888c7133214b424a849112e2258c4b386a9080a10f432e9258809f00b41e38031009e231c4cc8491080a11541588f1c809f36547af8ef11e5607d41588922806f004c0cc80fb032e160c0e68115006e19d4027824d00c601b417f8a1880db00b401881cd23fa3334463404f8b0619d4018802d039a09ec2fc8251118e0bfc50c91fc806f00b4018856102da160c0028581039a1b443708cd1088617f4607824d02c609c4693848f00e217540bd86c9046900c6009816d000e00c40368093006e041c08b8180806f00dc018816d0b06001c02782b9196a157c52e8096809f160c0498031054e19c40b68a19009e025418d404f8b06024c01882a70ce2013c0e684db09be09ac2938201021e06ac8d382af246902ce15882af20f1025e0098007019a150c9a340938062160c0e6809301b600b4049803100da004c0b6811701f60c6c27b854c812700c4178806d002605b400381cd06d60b3408b80fb0636150c0ae815704b20e8a036c031002605b40038b7709b60c6c5dd819b073d018e0168013039a066c0cc884c806f00c4009816d000e00dc26f831b033e018c015839f023d00de0098037006205b40038cbb0636067c146404b84b200b41b088cd15d900de01b8c2301d600c201bc037005a00c4009816d0b06001c0cb8b41142a15443368543196900de12c8c2300ee00c4027802d0026049c0b684e1063614ac01b819f19aa028c1b0855115da17cc1f583130bb60c7419a806d0096320c0738655012e1ba406480cb012625dc48289d9124e02cc4a240cb805a004c09389f3121225f449580b3129503260098127121a280c4c0894d125e02ce0da818f06ba0b841318d10812f00b44f889d71402024e26382e280db05b4018800718e500de0168013033e027405183610aa22bb42a1884680632eac00984f702da04ac027802d002605b42c180050b020734049809706d200c416982cd0caa0bbc176864b00da067c18d84c30166080426b8beb006e04741bb87fd09d2042c682898912ee164406440b38b02160c325802d000a3f2c05984d717d600dc08e837709d2042c68289e11c5502ce0098583000e063406b406d839a0b4c2c182b90cd900c604b82a90126013c016801302da160c2c0819b032e0c6c1e380b3058601b432484e301de0f2410080311f96035c0a4840906fe3f2c01680cb22220a4c545897d1b2e38ac21c8e328197487491381fd1e5900c6036804f012e02cc16180ef0402004c049819b0b02160c32483690cda1b840cb802d000a073400791ed019617f45bd80310a260a0418c861b02e2169406b833b054207dc7d140cb800a32f4082803080db024c04b83690026066c2c180b30cda1b84161816d063600b41e3819709ae01b40e585fd0cfa24fc1f384e71a6501b604b80b3058619540b680130126066c18d84c3005a0f1c0cb8369009e160c0028581039a192c1bb80cb181e32f403681050066139c28d8a4f0191032e016809701260f1c02785810b06192c1bb83690026066c059866d0dc205b418d84c3032e039c00285fd019600dc08e83e705ce0c440888a4f0eae25f44ab88910e262aca065c09701660b0c66240c9805a27844be898912ee0bac23a8172816705b4009809303360c6c04b8197009e00b42c180050b020aec66c88c3067a0e6461182ed0c02192c0b784d7006e047430c80af918e0c2a04bc0070206024c027801302da160c2c08bab0292151418d80af0c96025c057816d01262eac2a2831b0026052402782bb0b02160c325802d078e286406e84d706ee043c0d580ed13fe28045dc8980815f05b40498bab0a8a0c6c02782a309622dca04bcc270402035c7e54061868201845404093809e004c2c180070b02024c0ab815d0aa2308c19b879d0626192c1b2835f0cde03fc04b802d0c02028c0e680af195a03240d082b11a2e34c429681d08127004c67c8b77012602cc06585830ce2004c00382550a8605543688387170102ce0098583000e073402582d302aa19b40598b808127013c5bb801319f200b41e38583000e00142c081cd0126012c169818302aa19b4538817106d61fdc151837706320bbc01b811d09d21ff4682810b06fe37444f08e25159e2e6208ec2a3005a0f1c4908c1f02ed024e5bb801319f200b41e3816d0b06001c2248671023a055461182550126286418d90751ef2418481784d705262e2c4f0411d8b0619c4224804f16ee004c67c802d078e16040b880cb0a861fdc3688389053a192c822802d039a147c4f08639194a1714101410f805a0f1c68340cb8b0619c4224801319f216ca059c36b07220b32027c5bf016605b402780cb06361b7c0038217002608940aa82790dc2176c32a84c30b0600141038c2709ae043c0d88adb00ee0e4416b82ef0d8e00dc31181350461043e0b680b3009e032c18d820709ae2fac36f85bf000e085c009822502aa09e408e86e10c26) (q (ReplayFast.packedGroup 6 0x2740ce8925127623341c283510732060c48e8123124633ac19088ad12520b742478ae109ce345470a405d839a082c00880310ac200b40038005026a1bf43c98178809b00dc0168cf3118d00a60e6820b002200c42b0802d0026001c2c084970926101404a8109017a036c6258029118e05e467f804b02aa08840d38d3711b900a62c08031039a082c0088497005a124c2028095017a036c62580ee802300c42b0802d0b020734119801108a203c4084809f017a01344638493017e036c6258029041603b2014c011006208cc016809f017e03c42288561021202ba008c233005a004402785fd0051013e0188005039a125424c8cc700660bec5bd4029802200dc018856f000a00a42478493030a00ca014c011046600c42b0802d02da1604202805d009e00a424b80c50cfa22241c483911846312c37086c9118e037202ec02d080a0044119803700620ae4463805d09360f241ee8f1923aa07f48f0405d846600b401b82b9118e00c42b081b1070e05b42c080c501b6312c36480cc80530044018804f092e00a2027c02d080a00441198031093601fc1e483dd0ad63c445b08f18802303641198037006200b40e6820b00ba01840278063092e123c202801100fe342c2b58ec1125224cc49583f30bca3c145208cac802300c4031848f092e08cc02e804f00c2073410580370ade158401680050b0206c415c8389118e048c18580cb111601c42ea891d00221eda031c23300ba013c03081cd041600dc018856f0ac200b4031849309ce048c4028389036218f2031c02d078608cc02e804f00c207341058037080a022c69d82b904d20982027c061039a082c01b80310ade158424a849909ce048c1c481b1009d01860e6820b006e00c42b7802d0bfa125424c811f09cd01761198031005a01b470185fd092a00b466d4037806200b40098005039a00dc02e849509320f0c0198c1b0416139c03a806300f20184493888b1256020c6c783cf1b19018603c803100ba126401b8005092a00cc01680131836124420281cd00c2082c273807500c637f430683c310b621644e78897139a020c3fc40798062017424c8037092a07340028033041603a203ac061005a004c018805d0932306c01b85f30679018e018805d093200dc24a81cd000a00cc030820b09ce18340168491080a0f0c458891f12c2257c635838110b206ea030c02d0062017424884050026126460d8037000a125401983c3039a0944030806309ce01b44b18cfd123d01b62968d8a80c7018401680130062017424c8c1b0922101424a83c3039a09445c68063006e0014019827f26420bbc17a8c231332076c14188bf135d0186018805d0932125401b8005006624fc01680130062017424c8c1b039a09442488405006e001424a80330786139c6ca8e291c62035c21c889a80bb00dc018856f08e200b40098007039a01b40318079092e124c1e1840501f62d0446380750426018406d80c504160c2c1118261012a017446b8929126624ac49d851b09a606e428886ed0a760d6c032868f0caa4cba03ac02d00da018c07d88c700f200c424980050b02073462580eb00ea0314110820b0616208c8f940fb80f201b401b802d000e07341288cff025a03fa075c581006201e4625803700da00b4249840501d6229c077c30b01db24a446c8c071cf903ae2c0803100f2312c0368063005a124c202816d039a09f4104839118461b2406ec8dd1cfa069c60340db8062124c2c08c0080f301b40318037005a004c0e68c1b04a2231c065807881af00b40088963123e21d471484391c6100460168083118224ac0088e0281970734128802d000e0014065803304160c2c273888b12561bf40418d9481970734128802d000e0014065820b0616222c4958a0b0df9032e0168031091e10141e48471000a073400788a7026e032c1d2827718ee08242d2839118460bbc1138be50d7a011413681250c0d01e6016806d039a004c60d825100c6231c01b8031000a160403c893f0066123c03885d51cfa014411080cd834e47ca065c1cd07120e2c104406380621584370837100c501e603681cd005a004c60d8251006e00c42b080050b0201e427380c9091e01c42ea87b700fe066437088c71cfa347c0538d31111d01e601b8031114e01b40168013183601e40cc806280f3073412880310ac200b437088c71c0501b601b8031005a004c0b68007000a16040e685f90bfa08cc1b783c700c601b40cb8443080a303c1268163093609c403885d50792229c36481a700f2040a064c8af111a004448e4079855201e46c587b7195e247203cc1cd00f2496c89c918b0d061a4a03cc37f173e10e48ef406d805a00c42b085f90bfa00dc0098007000a07342478493183600cc5fd84e70206318403c4063832a00de018802d000a00dc031811500da123c2488493006a03242fc85fd06de29da064c03100da124c01b802d013a0734128807f09220322036c03700c60454036802d0062073401481b70056025c128807f0193347401b80310ac2001c36e86e10592041a04bc02d0026001c00281cd0bf217f4607836f0626058c0ae815500e208ba014c02d080a00c424d80bf0052022c2fc85fd06de349a045c02d039a025469d808b13de273c495858f1a363c52045c095005a0f0c0498097124e23dc1e7808b1e21025e0e6802d0786) (ReplayFast.packedGroup 6 0x52e06c814a82e3036418b416f800a1c020b6c0d917a901a6002806882d703641ca416381b22f220aac0d91781054e06c8bf6829303641c7414381b2050a0a3c0d9270904ee06c81c8826f0364332409181b2024209ac0d90b5904ce06c8a50825b03643e1412b81b206ca092c0d90e85048e06c8bd08243036455c411f81b20eba08ec0d91441044606c85bc821f00143e8410b81b20992084c0d908d1041e06c8860820b00149a040ff81b20e0a013c005004d03ee002870c81e3036437d40ef81b21bda076c0d9178503ae06c870281d3036440f40dd81b2206a06dc0d91029035e06c8b70819b03642be40cb81b2205a064c0d91621031e06c86fe818b036409d4009800a0022060c0d9170502f606c92ca80ff03645ff807e816f00142c240ad89aa02b203ac5a300e9022e04590ba816b0f3c07b8a828163103c0de40af8b461674875409d87a2200204bc0d90b99022e045909c812703641ed408ba1624224049808b012b168c85e4093856242aa045c0d92156071428240838822174c9b286e480ff436486e8753218101e61ba80d3142d01de0fb806480eb0ac4032407183ea0192037c0d903d208cc61f846880db07bc0f481eb04660aa451c406581b216e2031c0d9083210ba030c0050c4215dc2c2405d81b20f8c525405181b21da2027c0d903ea3572026c0d90a09012e9958b9703a900de06c8abe806b03645f792cc8067187c0698a170ef100c606c859f08d2054c40f402d8c4230ca003c4ab09ca001a014c0d905a1005625887da802700143394011800a1872003c0d30945001600a8031000e123c0028493006600dc2b78184800f005401b8031005a05b400281cd009e004400980070b4a00a449b804b00e2069c3648391041220ac45340298026001c2d2802d009e00442fe85f906de05b400281cd181e058c3648071034d004e016804f002217f42fc836f002a34940184007805a013c00885fd0bf20dbc2ed8405005200c40098583000e00142c081cd09360f2401a821304de058c0258077013a250438a806100de01940a4804d00a2129c255805d0506018c44d88a3114a22841f7920924421d7c5944063802600b40e6804f002217f42fc836f006a058c04e80050b0209bc025894100de05242ed802900ee018400a800f006211c4058816b0e6627bc50287f109e501762c0804f006a00b400885fd04de012c2e88583002607342fc836f02c60274002894100de052400384a70f1e01dc2ed8029130a05ac4484051805a013c00885fd0b0200d4137804b128217e41b7871500a207340b180770bb600a44ce816b1125014600a803700620bc419188a6809b00b402780110bfa17e41b78581006a09bc02585d1042e07340b180770bb600a44de816b112900d60278029000a160403885d51cf500460278029002a00c4016816d000a16040e6801104a202fc04e836d119a0e141c980710baa1b240ee4011809e00a400a800f002200dc018856f08e200b44b48051111e027c47480b70e7620fc01a804d0196181c09085a50732012a026c01112d223a4447802d12c600a4018856108e2004c09388c7009a16c447c807f12b614f40c94035809e00b40088961080a00a4002858100e2175401a4051805a00444b1804f12d2101401480150062160424b80c5017e036c62583c31cfa39ec3028092809f013c00a403583e639ea014c015006e00c42b0802d000a07340278029091e124c019803505f608241c58271013e17f40d886e1035900a60318045002a0044018802d0b02073401489611282014406380bf00b90146022822b005a004c028822113ce01b404e81470292277a036cac50022258401b80310ac200b43de85590f6d018e0228015002200dc0188561005a16040e6840b080a018c06d822b093617444a083dd0686027c2fe8b8d044e0e2c0c181b10dc2256403f88c7209a0abc78240638b02102c2ea8029005a1014603405d84a21bc41264029808a005401b80310ac2004c0b680070b4a08ac0d386c904420ce41c3805102aa02fc0d84015806200b402e8491080a018c00a8c0b0062017424881cd041604d44944015800a00c402e8499092200a4308860d009601c40e6820b092a160c2c0806d113224a425b8015162901b603180050062017424c849100521844306804b00e200b420281f280c70014018805d0932124401486110c1a012c038802d080a073410584950786018a02ec93f00b901864f1816b1131017601680290bf217f41b780310b02017422184970926104c1e18405017a036c4a08061034e018e09a89271252247413a8c070d060f4474740618026001c110821702a9017601880370ade047c01680290bf217f41b78037006215840e6805d0f7a1a1c0b18061026a22b4239848f0899018601685fd006e00c42b087bd09ce123c04b405d826a00c401480c100ee00b42fe85db08e224cc445826d00ba02d4399873b0fe220fc30385a500c2123c67140618096113202ec88b126600c42c084e7091e24a467580c90096169467689408097001430a4029802200c401681cd041600a424a849909220f0c202804b12c6223c48f895f013e005442c8092809700c424c802d002607341288cf5033a0272014c1cd0416004401b80310ade15840168013000e0014014805d06161bf4445892b12660944025879300ee))))) (q (q (q (ReplayFast.packedGroup 6 0xf1c21a91091e260f2412e91c1018e025c50e82330f02102c0f481ef16261e6c0e9425d807e3c4a099c133047b199c0e04133826646c40f8c2b323c907562ce91c4839f0c34060419b861a13ac24e418f83360eca0bcc25d069a0c7c17082e6829f168c8e640798b42168c8ff4075871a0362014c0751e1a00a403a861f02f20d0203ac1d50052073c772814f006601e40fb807525a64b743dd88bd1d3d01e6019861f0c46063c76580e9029e07641f682af03821434038804d007a01e414980d51b0a004c72241cf83aa3b9401481d50066187c0bc83ed0d3a176c0a780d7019620743a492871d820abc59581e12506030402681f1069a08f40e7879f0b964bbc65141d58052053c30f803302f2010419e83490381063e2ce8609016d01d656480e90b463d82014c199029e01d40148f2f1e4e3cc47738f2d03ee168c6698172805301d40a780410052063c893832b222d063e0c783c5079207dc0ea85a3247248dc025829b0a5107561e283c901b6001c4059213265648420c7d22f0656482a014c041031e00a4893418f831e07dc0dc85a320c60f5491c418f808200a49174075829e063c03a8ef51de63bdc15885a3068901d60a783c507920d3c0fb8075052a07543be92bf1026036c99585a31ecd01d60a78f6500ea3d8a1a7c14f1eaa3d5c1a78f52831f063c0dc83518b4644520c7c04106a20a540dc85a306aa063c43482b120090d56126927486a301040dc85a324e649ec0c7852917ad0d3e15882950b4601321a4c59d0b4641fa1a2c12b1d450d0e0fb910286830d040dc433d8082070410f859d0b461e3419e88bd24d90d062ce85a324650cfe28680d8867b27748aa433b807a0104723433589be0eaa13cc1bb1d3d081e1598132829f053c10383351e1901b606b8b950d9a01b413c43398d9a061219acf1f0b460bdc772432b8b46001a194c2fd0381091e2d191f0840f053c103821f0c3e0fb406682470f11081e10381b905fb168c8de4207843e1ea43c080410382168c901820707964452103c295052e3e9a0a7c199029e081c2d19186840f053c0dc8efc829f053c0dac5a322d9053e0a781b518be036c0dc8ee3040e3c1c30f80b6840f01647524007819a4a9c3c183c5078e0f2421a83b3000e10020dac1b50b3a081c0dc8ebe840f06d42ce82fd03723c220dac329040e0cac0da83338c3e05e2103d19f040e3c0a194d03f040e3afa17ec329019a0acc10f804d05fa3b8a0dac1b506510cae8d582071e110ca677d820722f906d6159832922023c2c0da91a886530acc2d180d9019a1eac10f8ee319ca3c1a150c65b054218ba191c43506e50c760ec87ea80b30a6c02c43178726206216fc3e9078d07ee0218b16836f16940fd40ad85be02b20d6c29702d9053e0a7803322c63c548f691b300820774885414fa2c6053c13383ed1e2a470c3c481ad23d1053e0a78005036e46ca188c30d108a0dca0dbcf15221641248f781b723d903e635680f886170a6c25680e48607168c2d091a485fb0a4c75242fb8b460be627584a085ef06ec753412f878e310409742f583ba421a0e3c0d5038d04de1598136838f13c40e342f385521d3a177c41102510bb671d80131d2d07e63c6882503f10bae01e8e7885d3233c7e142d385a637da173c85d04790b8e537804c85bb058c933405580aa03ba16bc03d059906060b7852103010b561fc83f5171d0b4e0098e7085a329cc54f42cd81921f9c2088baf26ca16ea15dcdbb0026395215cc0391ced0a9e02080391d190a8640680da837f10dc0df429f80862c3a14ec0c90f9a4d3c32142919d9a3cac5678f50851b3a7c7658ed10a1e3b3a140c39b094909fe26c866c84f72b9c8f240b18b3a02c208dd1c102363f0a13cccd3265509de2d089a284eb010c01f8b0284e303ec033816e84df42bc136c54f216d08b6116870684d7441c134c54f221d09961e88b4284c3004c6e84259905e109c1e642559bee07d438c424d856205b211ac03b007e391a118c5990299042e1eb810a845f00340044135807e04d201ac03f00690486256812084570ac414a816c844f0f4c5b0422587f20fd46374083810618da111c2b300fd08860fb88cf1efd085e0959098841308ec2f741a18342290a103c5a30371080e537805084030acc06041fd852a01320f9c1bd2171077614a80ff0b91076e04b87a8834f06ec5354095834e42c404a908903a342ac0dd8f7e839b10e40e5ca4709ca33a20e4c3cf13461c1c1f884ec837b03a496980dd255e1a7a0ddc29300a106e602081c0836b0a540da41b7852a0acc0dac04102d906ce21b8a7c8363310c39241ad80822f120d5c2b302d903e642a80f90c65069e03c909c83434a4406540af8fc603b2045c09710c9020e25587dc80ff0a4c0264079a15a42c403f80af0116422403c81a10106034c44e8b9b2165020e31090af013a020a03cc621216202bc87190c7016a032c86d928700f222f480a41a1872e00b20cdd2a101b5020e041819a833f0324398419b9b92004c72d407f811642240cc90b1012a1884002817900fe42cc1e7832501990666310802d032b000405b40d981b210520c9c0d90e3d064606c82f680d70364035418f81b20f620c6c0d905a9061606c863e800b00145e7418381b20fda0c0c00518ad05ee06c8a5482f300140c840ab81b202aa0b9c0d917e1) (ReplayFast.packedGroup 6 0xa40168035007e025c3d4854f19ca30cc30f9268806b00fc04b87810a9e0aa4159919503d607bc3dd8ff0806300d4786815500f600d40188189208101ee01a91b70062055401a800301ce02348de859f01d201be09290aa806b00d478c803500de00a4134913e80df00d4018800300de04bc0c4904c80df00d4018806f00f6000c07391ff01220212046c4fb165a2f8c6168453018d01ee01a806f006201ec00180e7185e49e48d1827321da13ec59681410c3e0f1c93b845315320d8c04b806700723a7203dc031006a01bc073807b0156000c042c3c7088e114c077826c80f700d48ff406f806a00a48f04035806a3b9401a8031000601bc097807b185e000c0c48c331d8a187c146407b80f602140c48ebe810b167c0c4827880f70624769406f806a01bc157868d167a0132037c06f006a00c4617807b1e123d9c2cf8c2f034d01ee1598f1f0b3e01340608295061a000c1e283c718663104229861f056a3154770406f806a00c461780291e960acc7a6859f009a0a4c7574035806200d4037808d03124082037c06f03e24452037c003011a30bc88a91130b3e039c0e090f30d9a01bc1e283c718822c4c21a845304be042415a808500f6128c51984fb0fd102360149108806b00c4001808d006a04bc61780c5031205c4158859f019a000c07f801302923962062c18920a500d60468031042e0abc09d81d9185e07c401a8e8309f6002c0624217811a00c40ec8c2f00520972046c031011a055410b81892065085e0188155011a062410b859f03763db210bc03102aa062404690528313000c62083c5078e114c16f84fb066a261a0aac031000604ba046c031185e02348b582b322da167c355804c81df13ec59680c786c614943e384a2811b00c406380ef0119050659a8c8081df167c00180511866187c537408d985e481407780e70006023401c8e83217a13ec59682c500ce0d8a077c03f0119031e0188029018e167c00181bd1866187c8f140c78052479a03fc1bb1f8500c603f91b700fe3c3403f8031237a167c06380ef001204b455b40ef84ea002400080d501de001486540ef8b3e04b2063d1bd00120354077909e80ff00c403f83b7018e09ac77291150b3e43cc00481f1025a2ba2055c03f061a02aa063c03100fe031c00480d302823c141488eb48283034c06a814103120554215808b0bd9055606a815483133edc04590a6828346948778141210505561db826f012300fc1868090828300fc0789287117a49c2063c0310012000406a80d3018e3c7c2cf814101d21eac0aa81891d7a064e149869082ab167c3d381468283167c75f8ed7061a08040028f08818f002406980d5006205042cf8155018e07c4096900a818f167c06980d5018e3dac8048293061a0a240bad2af01b9031e06a8001000a031a0aac15503e22b8c045900e82ab42840458fac828303540008005006903fe2cf823b02e2044c1588140818f031c01f876f02e24272063c59f134500d685e920522da0ac401a40c5a40a45b470482b103ea019409d846f105e3a0a018c0c5220646dc0048001018e3cc41e38c81086a188430f8f2f0da600c2063c0ff01aa42ac01f80c681ff03540009215219a3f7c09287cd19020f1430f83c915e248da063c59f134646b2062c0c71dca031c78c80c7018a0024069818902ea3b4a063c07f076e031c13580c7018a002400080d306620cb4818859f1902188430f902f205a18e425681932051031e06281550012031c21585ed052600fc18680ff050905560628009018e167c0dd8ae4818f034c06a8001203a00fc640861f05e9031606280c71dee3ba400480011d4632041e2861f07923bcc0a1c29715e204d62568154818f031478c80090002031c0628009026a167c06a8143034f06ec75c41438b3e0acc0dd80c1061a3a8209ac0011e723aec1498c81078a187c1e486b10b823d92062c07f026a069c134910500120004063839701aa00042cf80c521363dec1598c810c3e085a062c03f02fe0c340a180ab018a13947d2915302c220bc73341a780fe04d40d380090002031c06a83b704de09ce01f830d012e0a1405582931ff9022e149803f061a022a0d3c07f026a002400080c704e6167c0d34273807e0c3404b82850156301209ac009222a0354000813521de3ffc01f82930356031c93c4135800247341cb80c701aa000409a8a8d21e243ac14981ab00a2320424f8039105e21ca09ac03f240a023607592af1aca07042378267240501fe014808d00120354069809500fe45c49128f25223604d4910407f80fe409c76487290aa6419a03fc2731dfe3d347758f491d5e0abc2cf807e84e709cc89f90f903e2450a139c03f01e203ac94392af04f60c340488273051109ee8cb872724c909d615b817084e70a4c7d8425d958e03a496e916104f647820f8c2af02e105d62cf81ba8267025c3d481ab266e0a4c1868ff281df167c09280e881db0c34100408d80524424004800104ba0234063c621190102360698029208e00a478991b101aa025413a80d304e60a9409983c5078e31041e4843517ce097c23589a102ea14ac18a86e702fe470409280c701de025c07680f1072e13b43e68233257e1ea497d8749076607a40f8808d098a07bc5958ce508fe141c3dd84af15390a6e54c91e284bb00240698029208e041404a8029078a)) (q (ReplayFast.packedGroup 6 0x52a0b8d115019e05c488941818c3e100a0b8d105038200ec73080131ba23e5402e8107222213943b8416f89f605ae609816f066e20d4189406d87a201b20aac181094d008e011810282a713ec0cb8b851659050e27d8142829718843a0414384e22cb202dc43508162e3a00cc1970136016c052830100320bcc14541418926145c60d413b83ca291a053c6210e59023e053808f01e104ce01e8e60825f10fc1044125a22a42240a9816a81d700ec07540ff8b364432067d1150b3e443a00ac21b19d200544c340b3a6d2306a050c45b08461012036cb43019900c63ca8fce805b07fc1eb8c4716fa006c2ca81870f2e0832015c03d134500a60dd8e50804f031c0e04025977e0ed2003c029273a04cc003802900da034c0168025018a04bc858802900da034c0168027004a001c60c812f22c246c456391e5056200c405e4027825e00a403680d3005a0094062802a800f0fb4050800703b2033c0138094814300a403680d3005a306400381d9018a004c050802710a203fa013c02900da30640508043004d028600381d90166033c05041158086066a067c02900da034c016819701f62ac45bf82f1059e0e2c1b3835f0146026c02d844f019d02861f68095005230646a785a30b42493a015c61f0ef212944049377078206942bc8695022a00ac05082ce816746b4014806d01a600b400381d9016603160cb80fb15622dfc08a801f059e0d9c04d40b3805201b460c80d3005a001c03c8aff017a472a003c125028200a403680d3005a0fb40a1813b18320314003917b1bca45e487a80db083645ca003c1250282050c014806d07da04ec60c80c5000e010c04a8b7f055202ca0a1c02900da306406981250282004c1f680c501da001a0a0c3ed004a04ca013c079000d009603683c5078e034c0148009004e00940f48099020104ee03680d30052187c3bc84a515ae4ddc0cb839a826701b40698029078e0f1462d845f0ace2fac26f8ab1264904968ae8029183201e404840ff83f6001a036c19900d903b601e8e68818f00f473940c5860646442cf919680630c3401840b3828645a2036c029183201b2046c24723b901d61a8910880db0234820808d236e023403a806d236646ec15b834303c21e143c592dd1016213c0a091b90cf24dc407485dd0cc101d604690ab235a04bc8d8880300ea46f2036c08d00da456a046c08d209a023482880b3011a03140a082b1209e031c0958f6c818b0234036903281670234828806d206604bc158900b208e16843e080c0811b01b4046916723d602cc8fd8589221d02ce0a0812f01890236059806d011a45ac8f792010b12444a046c08d016603fc063c13300510236036808d22d642ec902859f02750236059806d056602340a580c701da049485990b9067242f2076c02908ae11bc20287af1746107c27a898715d6296a063c0c723ce03b4858414b856616840a5829f0d9a42cc0c290b8811b02348b6414b8566168405e806501ba032c02682e10e9a4a1c18f8b2b1a9a08e411b829f19be0b1a0a1c12b1f5102ce0a080b28267031c22b8be2816704bc063806d026645848ee80b300ca07dc884413b855e073a099cd4f012901b6014939d00521184099806d236d04ce0368133005211848f091fd209a0acc03c814123f604ac7e4413380521184036904d0052118403680c5a3c242dc8ff91fd00f203b2036c133018a402c8289053209203542cf80dd0196213c409806d0276413a099c143026604bc06380d5237a46cc8dd80dd0196213c409806d027646e20a1c12f018e050c0779112828704cc09780c701fe050606a813b8c3e30ca099c0c500524e7404a40c5825e0314063904720824144829830d0d9a13ac0a5412fa73a00a2092c2b30402037418692af0213480c6388fce81ff0acc074804d0f5629bc7ca8c712221031606380c5222646ec077c1bb1f99031606280ef2362200c13b910281df031c07787b9222a0be488440ef840206ec43c40c78bb6168456340c5824e2bfc8e691ad05f64702048d1051f7e06ec8d6408d8b3e458c8b5833922d10216366830680f700e472d4035807239a2019c30d01dd00c6934812b1fe500a60148031161600a4018854f1e2600c42a78029006a01ec8139129078a00cc1e491432282050c7ce407b8062021406a802d0052153c8f28031011a021406a802d006600a4048854f01aa4584062803900f6004c73b408d806200d4014808c8123021406a802d006200a42a78035011a00cc0488039001239dc8e091e523c6477400582950cf22f1c6fe40918052023401980290a9e07748f1408d8a9e411a042c0350062153c0148095007e0214186808d0122034c1e28033005a0f2416e80c701de464c61d87a90f062bc47d840ef83b64b0a063d23b045645fa062d16123c608ac8f24091812e1ea414482931ee50236018854f012a021418680350a9e00a48e09047078a00cc1e491e3052a0a143c18af11f85021601880290a9e479a01ac0310a9e00a401a9109005230bc2a791e505663f0c1498795035600e473b800b1bfa07fc8ee407b85a237f201ac105005200c42a791090062153c04a8035012200fc2a78029033204cc9354035805200c42a78095007e01ec18680970f520a2c14482a9006a0a4c31085571f6101ee01f80310a9e00a403d800102660014935407b8062) (q (ReplayFast.packedGroup 6 0x284370823e808f0064010804700f2035404a911516ea0aa408a40798062011c03c801302660d443108e61059a441203cc0190062011c1a88249058230ac03c9105010a44341088241086a054a042c019008e30ac0f7840f1ba20f445ae88ed1f2901e60188c452041011e0518018806300c400391af010a0fb402380d5012a00c40218078808f00c400391af010a0fb40488047012a010c0188328812300c404280910026081c03c4091806202148db8df7044e46ca03cc3ed03b6014a018c091010a0fb4003807901aa034c04a8031164247647e08223208900c604c824916ea30ac15f82a903de0da458c8435062200c204cc04301b202643d480a903263f3206cd1ff240a06cc829409980862cea03cc079185607bc5ba82a9012202141f68047012a0264133879515ea0b8a04cc7890f2a21e40604079810a01e4048800702ba02140488079019a1f5c0dd8fc9086e3efc0408a431ca2004c6d24091810a0fb40cc8b750552011c04a87b905161eac06c9114808f30ac1248105008e07946014085812202148d88091010a02645ba8267055230ac0f7910917fa478a04cc007012202140a88156804b12b401240858132021401081bf2375021604c80850236008414a80d301aa000400380b7093e20bc20484350d6206f43ec8b1d02722a641bc87451f9a472c85d8ad11d0104e63a8904c8133021408d8099027200840e7800701b6033439f91af235a42ac1328df7002606767388fbd02c20c2a09cc11b010a026414a8021000e04e40ce8295004201442cf91c7216e1a443d4874504ca380c0098e7d15a23f2209cc2950042001c0288b1d052a473485e86b10fb204e45d18013086a290c7044139a39a3a0c0908fce810b04e404281d0837f001c06981cf037d074600080b70c3e46e2042c1390236008400080b70c3e0654042413982720ccc8dc41cf839e46da0dfd1af208246b433191b2827304e408d41a7a40a167c8fe4139813200841998139032b480c2cf91fa827303a43d592032172064c7e54099828613ec04c411b80420662048c091027246c408d8c2b03de2dd4154809117fa024409c91088237024409c800702ae046c8ef41398042042c0d38195236a001c06b92ed019a03548de91af237646dc85586ad0d9a2cec35181390d490656003818701aa0a5408580e90f5606520d3c1a7236a00840d3810b01ae032c976884b237a46ec8db86ad0d9a1a8c35281bf215604e40e041bfa37646f401091b70d9a001c8d78143208212f432f91b2834f00840038187052a00840858050832b06ec7e786911efd024604891e3000e00840ca91b9021606ec7e54195803244ea0abc019226903be3c48007239e04dc6fe4091812200848d880ef012200843c4802100fd03be04880a3a212008605180208153064c186933715c9024604881990c3e03bc0ca80a9000e01fc90b814b244103be0cc8091000e042c07780d302ae46bc8dd91b30cc641020abc10b010903be085861f000e03bc8da91af236e46cc118813705a5042e23781a681df03bc592800703a2055c09b91d523a2042c8e9415781d21eac96981bb037e0c3414582a903d607b40f7823303a608240098156841337fc700806b1c05021607780d5000e07440dd81bf15ca3f040428fc8812328940484207807a39c2100c0192231079612481e483ff074c3ad81d683e33f1c7e482311f8907a61e8822d0ec507960cb8c8883bb12ac3214115861a0a2c08a87a902fa4a9c1918b1882a3070c03f40fd966246ba051c24916ea339c22e80a302a22bcc07e402180421ec20edc2fd2361073e2cf91bc839b0bac8ee41c380f22b1a085c1ff0215011e615824914ae011c13e8c9e837f3f3c0dd91bc835742cc8558f7f11de37220d3c88123e5055e7e3821d1ca102660ab80990811008622e824900422f6a0cecb1d00a105760dd8fc08133067404c82be82b3167c85e4021813e00840f4415782ba055c19b8159062506962ed81988337034c67440a781a6029a0ccc0190313001c88341878032441a059c0b316810616069800882e3035400987dd032e16da09dc041027505be06a84fb19d105ae25e8206810b0c34042416785860c62047c039011d006600c910f222a034c810910301aa42241868085222618845484085897a021200cc019221d052e1e780ae80471f643f387cd038500660678019222a008c881413787a202ba011d10500461884097c0af079e442a062cf9502564442057d34f031d008e8109113097a04da00cd115019e440c011910900323b9402080af21e604bc0e69112815f442421b9115015e025403087e5222502be7728041086e4414062810f1cc202bc43d40c58082052a00cc023221210dc0679105003233a427280cb037e4a44021803d14860254730810f1ba100660b39109086e440c88a91130fca025406280fb2206445488280191ba1059e0b380612225059e8848437222a440c3f28095220a03ec21b9103222a00646e880131cc205ac01e8572803310dc1e88c51148600f43e787d30faa398438d8b95255e17bc11980188047033c88280231dca10fc0a9c191221504be5738167025d052e39a8dd08047445488180cf220a008c879814321120c340b887dd09561bcc0c7803b07a2098473041438286054a011c009222a440c0b79089061a05c4165864d0046) (ReplayFast.packedGroup 6 0x23e6a78f1280ff3c3c020c023002e01040478b37019201fc0ed91b108721f2c0c88e8681932f8c596843508160362047c041004601fc0648115011d032603f8041002e048c0648a872365023e0ed89a280ff46b4020c07f002e099c047821f0f521e04020869f239207248f6408f80fe099c011808f01de005a047c08f004601fc00b826714de1ac42e48b3b14f600e45438e79166e42ca047c0230236005a03fc07f002e023c01140b1a35a02c48d8408f82122cdc0918b3b011e1c92084c08f0211048e01f90aa822b00fc0918b1a80ff008c03f8115024e1e244d14127807e010401c8095166e39da08ac127022a0702093c03f054e048e59b809480ff008c00b8123007e00e403f90b5166e39ea03fc03f00fe2cdc0098a910c3e219c0f9407f807201fc06a84fb1d061dc42cd82028247005c0918b3b0f521e046088fc68247005c011811b167603243c087a90f9a0f2c1498a6f0c3e2a447e28013151e394208dc11b007e00e48568b371ce5046e59d87810f520f2c1498fbe822b07548e04109838200e473840ef81de2cdc15c8b3b053503be04a8a7b0535026611a8ed880ff08d403d402380463c34077801700fe10e40208023013103be01191ac80ff005c011807f1bee46b405491b081b346b463791b2811f46f42cd91b48047023c06c802300fe005c6c580ef07a2042430f80d5015d04261f682670d3903be79c85a3019a1e0c3eb81c11e1e0f4452183f307610366011807f01b2023a072c43902750366020861f01aa087c3c087a904ce30447df819f1f8d023e011807f002e023c30f80d50116099c8e08dfd106204da047c61f23ce022e59a80b680fb48142cd91f680b73a0c2cf8e7c8037006c03e8bde8047008c02d8f1b1e261adc0de4023802e023c03f8023052a010409383b70362087c091818d02da168c3d480e104c60b6c61d83210696022a011c017011e01fc21c804101aa032470280232391023e02d8017011e37f48e091e71f860a5409a8a4a8147175c525408f80b6478a045cd3f058d016e03f801700b613ec047882f1b163c3c2aa808b0f061c92047c0d5045d022e1e880a30761016e27d805b052a022c047882f0152382470086ad0b362f8c0b784351c0e1c9402687d705420efa047c08f01530f445f18b2d086a102c298408f852a0edc0ec8e0901c235ec6318039024606340b68b3b0192085410c82db0f5230ec54383090f21022e02d84fb011620bc8e6808f2389022e14a8df9073a022a02dc4fb23923814204805b1659028e2058b2c8117022c739408f8b3606f2045c039011e05b40c682330552079a03fc07f215601fc0458f0c81331cd46fb408b802e01fc6fb808b235a187c01f80a8811701fc6fb8017235a46e41e888e10f9a2dba03fc07f1db201fc0458f1f0122099c2aa409181d21eac0c98ea68117005c03f8d8b1e360a547878f1f0d221ea43c18a4b1d4d01fe00b8099012a024408f87cd0fce028c045807f1c120f44421826723f1028e01f91c1087237e41dd91c28117479c0458fc28123005c04c80910129026604c8017014642b46e483d10c3e02dc19287810355028e04c8dc9002e42b485c82950d621f345258f7e8133005c01f80990146024430f80a995220a72051c01714f61e048e188ef1f7d02666fc811f150e37fa048ca7b0f521e0453783ca810b0fc4633407f88720dca00bc0170311014627d8770802f001c8d780071e22001c00b8b210372473a00bc0071f82005c133800723b60a4c5918050802f001c03f8085002e109c59690ae802f476c00b8b37215d005e8eb90af237e13ec06a8295002e0c040ad91d31f82057c2568a27148a039200bc017095a3f0200bc2951876173c3d483df0d5a1d143c181a915e2038c00b8e26810b001c1fe803f02c6475a040ca53187501fe00391d100fe46fc73a8fc105261ac44248a8523a6099c8eb8059160a1e8c8ec819302de42ba03fc00723b501e65828a4515a1011e00391ae804f00c43108a91004e00c4310806100fe011c6158021208207bc0ed91b100f239c40098df71f7a46b41e8871915fa46e438e8011094a1f1497f91b480f300c401380212362188401e82cd2359011e018802700f2011c5848621010a39c2023c02700f22c2401e8031004e011a03cc081004e01e48da80310c4239c42d58085a35a004c09b8df68103009c03c91b5010201fa03cc031048a01e48d84081843a46dc2d591ad083246cc30283cf0975011e02391b680ff009c8814047886e072a014c40b152d009e01886211522009c61581ef16ea0aa40108031008e00a400987990f2a0a540408e5114de004403f40818c4247048ee91e3079e00443c480ae805300a401880470102168c04240818062011c0138c2b03de2dd415480210c4247043cc829523c60044077407f807a025c0b68781052629e47e340298052004c0138c2b03de2dd415480210062011c8f38e83007a025c3c087a914f2042400891f8805300c40238061004e414c61581ef1c1247341e880991f9d009e0488047006202a40e1807f0026188401380a3010200a2054c0910026011c018824500f2042c0dd8fbf03e23942051c2d71cf902460188091008e0fb40e180848123011c04881508133156c3dd4091808e00c41228079021600c4042c62103763efc09b8da480f3188467484ef09ea)))) (q (q (ReplayFast.packedGroup 6 0x15401480050bb618840b780070092476c14c826f0b360044586804b14b2025c73a803f01ea030a025c3ed0f0229b414a8108809307dc00083cf00fe0c9496992dd104a074c49c8595184a0122014c10b026600a419981948053001c58e80cf039e162414a80830271008e003800b00aa008c08580cf163a04cc0d383cf03ee0ccc0ca804b052a073a011c007001601540148041053204d403e83cf03ee1344011812f011e0322014c5db000e002c06f80550b4a00a46e88dfb01d637fa014c0070016037c02a80bb005203c48d9904923a247bc8f880871e2a03d46738e7909ca13ec7e290b3061a060a078c5a50bb60fb400380f1208a04242c4833323ad03c62ed80eb879e07dc5438b4325a64b744128a6d03a624e40f085930b2a0b64024832704b60d4c23b8d0e8053001c01991072216444c8108bdb097a00a205dc5db000e04ac05d80eb0066442c7308bdb018a0f3c205815d211103ae00385db01a604ac05d80c917c62cb40d880c500a210d4205842318de0ffc8d98e791e2a47b47e282a9007206b2064c0c9216642ec11090aa819304ac06491b323de47c409d8e788193001c2ed812b017607dc064815f007639444fe8e7081930f3c0ef8b3906fa08cc21a8827262e17f205dc3ed220e47448ec810913fa054a052cfc90b3e3f3a005c0d9028201548e68df9004a441400580d502de13ec02891ad2396339c41791c9052a049c126400b9f7e42b4075800b01ea2e8c213882f02560f34787843520860294064817f017603c2075d105215a39cc07592af032646b20b0c0d3030104f608581298042005a02ac12900aa005c0108007004e2c72099d1eb0b3e47c2094c0550252001c2d08017004e441c8ea91af1abe3f02094c0550203001c01391ce80ab2b7c6f181330a9e457c02a8ef9020200042d380d5000a456c84e816b22d504062a7915f00aa3be48ae810108162cb484e8a7b0f522384094861f22d245b48ad8691052e3ea2094c07f22c50406009854f22be015477c915d006a04a48b14055a2ba2f6c673845d081613ec27a8fa9213a45b42cd916501ea39a40b0805501a6040202ad09d007621bc05280548203339c27d909d01ea39a401d8fa902c213d405084e517b6102c2a7915f022e04040be813d0eba4a8496a9162826745848b1800722be378c8ae80ed0016041484e8043039243ca076d16101da001c8af915d22c60bbc73440f7829e03dc0e083ed008604cc0d4809481ef44146e883d101ee234a060c0cb250e030402681792505053e2d191f1029e0fb403a80070b46476c11281c883670c1414782888363116427c41ab8172002c082801301a606ac5158adc83570c5c12783870ac506460c883f3150506a606a80128333090c947418d83ea0f445324131802a339c22e8bdb01ea086c27a88fc8143028427785ea817f071c30f80be81ff004c30f8197050102fe07f819709ee100c18d80bf026105b63ee819b075216dc0cb937682d31174388412b81a6004a056c0112395017600891ee80370f4c3eb8721003500de14b84ad01b604ac01b818f00ba1cfc1e780ad01c5058e40190aa82bf42ec01d8e8082bb00ec276415b8d5a166c67780da82b309fc25a4157959a39ca0aac621050103ce741803b217902ce22e8bdb19ce03cc05940c7818e47020a9ca311f8105467e785a31f85050e27d8ce68283053c8e0413b94b20c343d492c2826b47a42cd91f0821304248d7412f9c12166c70041279ce600e4787412380761bca08dc8f103f642c208ac33b05723c4a084d1b10a9e46da07fc0d102a90266007831c80f701ec04c40f38ade0502076c0ed22c10316068814280f700fc03d4027804e005a018c031002d02de1728256806700cc77240af852e1a42019c007220e441405780330c4202dc54880752206442c59a80f3211102be88280330c422a440974033a20a00cc889408f97c6299c5964033815e03fc8818075018a187c0194087856212f40434033a222442c019860b0c5a42245748dd1165a004c205808e818b0424019d115007e00ca057c0ff2206444c15880af0c3e0312084c08b211102be882910b079e05a4057902081ff005c87940f3823e01fa057c0d3015d03be00391be81b3471c2cf91cc819300fc85640ab82b242da03ccb07208d00be54d91e48047414c2cd904a802f005c0119102802f008c7728023005e01d400b9105221210e40a9402f804600bc596840b01aa13ec3b8910500f22cdc047d1111cc23e5401c8b6680f3005c011802f165a102c5f18435220a2e3c6e8402f802e008c01790890c42047c548808f220900be0119089002e008c88282a514f6047c3dc87a90fb20a2c1548bb303d601e4069810304a60bfc108802f2226442c1e783bd0cb62fa203cc7b9015601e488940aba29a40c48ac83cf097a1e9499b408fa21601fe3e680f280f302ac810404181fe4452012d1c50b364732011c0411e1a008c020802500f22cdc789833b047901e604a8667011d009600b8041004a188478780c9002202dc0618b35036e3c6c14a86b10b921f343a28ea7146a2b4476f40258082005c03f80c904ce009454886d3093e1ac420387cd1e3616a475340258046010403f80c904ce004c03c8b2d0da6102c78e8f151e360094753407980823b6478e8e471e2a3c6c14a80791d4d0326020855505ed) (q (ReplayFast.packedGroup 6 0x3eac0bd8f92804b00940298a2721e9009685080af22dd000600080248263000409840ff800203fa05fc001017d04f6000815481cb0004072401580020052075c00101d504ee00082ec8273000415d41378002067a09ac0010fb501a60008068822300045d64103800212e2009c00100250406000810281cf000425240e18002128a06ac001094d00260008008819b000408040b98f06036a04cc00701c1000e8f280432175000608880d5215646f4000833f2361000600380990222440c7de91ad235e035485581d90002039c00180cd007e016c7868e71003a37dc0b480b904b206aa088c0070222061c019813519ce127c5489106826b044404c8007026704a4883411181320004157812301320004088812d1f9d044604c8001055e0354026c1c50099026604c8189004e43cc04cc0990222009c071c00701c63f02088c007022102668ad80d501324272097c61f22d102668b680991f5104b618680ce8257105c02d40d3855e048a000c0d3000104a607b9108821301540848096824f0ac4052412385260132090c2b1009900063878001000b001c82240018002009c2d34001a082023c3d5905300020c349618121000a40ba090c19315c9026604c8192823f047c047411385660292088c027235d00be01e802e821b023c3d5916d032643ca085c0351675002e0058a3e8183002c060410980160642015c00b005500de0058036816b002c05a410180160b5a078c00b10e10206005808080db002c03640e580160392075c00b026d01de005807681d3002c0c740e3801606ea031c00b00c5013e005804e80e3002c03840df8016174a06ec00b175d036e005872481b3002c0b940d780161592068c00b0819033e0058146819b002c09640cb80160532064c00b1505030e0058110809b002c02640938016024a05ec00b01b902ee00580d68167002c35340ab801617a2054c00b0179029e00581a0814b002c0fe4099801605d2048c00b095a103414a8a4b0f9a1f243a387ab104215740718289050e18c408682bc811f002c0744053895a014a046c00b0de5021e00582e280cb002c03240858016044a041c361128e0c4a03fc00b03c501f600589a280f3002c0dc40758016234a039c00b0195016e00580da80ab002c0664053852e056a028c00b0315012e786800b0066024478f403f8016048a017c00b00a500a60058b4e804b002c0a540118382002e008800b07da001c5904023800e457a008c00b0022009c017400b800e0094011800a804b04040054023804e04a458e400b804600a4003802522be002c01281e922b900be012915c804700948b0802515be00fc84e8023006a050c77c4023805e008a01fc025004600ec59780f51cd100a68b08025804a054401f80251f8202947df8029007e038401280230b4a176c0758fc4807f00942a780a480533e54012c025019e009403a8033034a008c00580f519ce2f6c1358e61081644143b1803b09f64222012c029001607d40128a690f76238c157877f255e414c8288079032605bc8054029800e46bc014800b03ea46b438c91b880530ccc0114025805201440258025007e4582012c025005201448588fc32382002c8f38055000e2c7a02ad10923ce00743d18193236101462d1800700a2476c008c01105aa002a008c011001501460148140809700a40e1404980c200c2014c0230016003c024802901ea012a014c0230016003c0698029084e08ba014c0250092034c20284590756002c0078023009218940698bad0afe101c30f816507ce009400480290b8e297c039800c8053101402480230c4a034c5d6857f080e187c0b2860f004a00a457f82a509c2136c08c84c3086a153c2ec821300a2005c8ae405180461694005800f03b202648df820f00660a8c5a98b5116ae2d642e18b490a1219fa014c04900a22f6c00b804900a22f6c01180290066189420380d3080a1164005854f004a003c1d58bad023215fc310861f00aa05941c3860307ce3194039821303fe30a43c0877f236623cc13292af040a0a22014c051080e01242a784e5004a00a48578e751f8208140c14029809201445ed802500f600a202ac1af16d501460058023001e109c025c00d030901260128023001603640038b1d07a20124205842707621f340558ab500b501260058007163a034c06c8405086a288c25584a50c3e065425680a480831f744c184e2805f109c59640258016003c024804b008201d40128141001607d40a7805109561f74174802e80a3002c0038b2107a207d40a78a731425012e05380308083010402580d880830124068800b0a9e010401f803300aa01445f184fb02de10d453784a3153e12ac8ec8a23239501562a7915f22ba02a4005404b8016001c0548b1c8093073c0ed83ed0bb6042400580a923590106011800b001e03d4059403f802e3114018402983d2002a012c1b522c1008e01187890216153c14c4023826a009401180290082002c41b843507a6042c3c4826503f100a68b6859b22c9008e09e878880230f4404287628017015400580070022070c03a8b21011a076c011802f000a1884024402380ea27f40a84011800e002c02a802302de18840148005000200440198041220e442c84480f50ada01fa008c023001600446ff8135000a1694304816f216600040098e7902423f12008c00b0046) (ReplayFast.packedGroup 6 0x1c8ea8003003a001c02a80bb011e2e5496e91db0ca24744788800f22be0c3c9c9400f800e3c4400e91d3000a01848ec86cd00d602ac044809680070064016800f004e457400191ac805b470c007c007005e00b48f5802722c6006401882511e2a08ec00780131bfd003e00781f507a20f941058b46806300bc00c8035236500b6017802d1cf100be01780191736009c018804180a24582018c1f710d6016a017c01d0032009c0179165003a000c8da402f803a47a2016c0210186007485a80db17f2035c8ef4021804210640618045005a13940188027015e010427d802e808304a48b040318832037a017c01d065e047485e402d804200bc05780c12211008601084ab00c5008620c802101720ec2010c0c301b64a9c01690b9006203548dc911100a60082018c4e509f603748f1402d879e030c08184e501ba477427d90b2805300748da81372361008620c80c9004e458a00ec01d0042011c003915f0052441a015c00702823f02014c00723a207dc2c3812a80430074003803100c2010200ec027005600a40998033000a007467380a102c20082015d103005300a401591ad005a187c31091b9237646cc0fb83cf01b100b601491ad000246ca014c02b000a00a4016806d00ba2bfc04980a9015a4722036c61f0c42472409391ca80bb022c8e191c100ee03941548b7f1e1d00b6002807d005a0c34029800101d642cc6ff80d7021e0732029c61f00a60ac40a080a51f95014e310861f240200dc7e6402d812602a4016861f0c424802016c00100ba47b2014d1cd0052187c3109203024e4812014c00123e1000e001809903ee01dc042808f00b60ab469d92d310160f3c068802914da074c2cb84c504b6014a015c02722b6457402a87d7005600748b38ef9182a458a015d16d017a4abc0d9805b101601543c1808f25a61c8c2d285db0056378c016916280570154015801300da042c77c406d97b6102c06491628057004c0154065a2ba0136003803100c2009c020c04d235d008600480a1008201b407a8bdb004202dc20591030552011c032916f019245ca036c4e5014201040628075000e08048de8047237246ec85591b701b6041c3a28aff00da37dc009819c80eb13bc27a80a10c421f74088810105921b840ac406580ee46ca020c06517b6102c01080f5001202dc15480c500aa023c3c187ab00ae0a2c1438aff00da4b541da8075149a12ac1e481170082068c5174057800e015a032c0c5000e007402bc205011e1eac02b8288803b007400c4035804e000c01a9166803b009c0019167006a4572001c065000a006400180c5003a0ac400880a500ee03148ee91ed01fe0baa00ed1ef23ca02d48e54003811a019400c809100060064032808301220114047805b25a600740fb80510f763efa00ecff92486007409d4091856201dc0a08fc48107004408d815702be05040288fc480cb02440538019003e00143ee84ab017e066c272803f008a004c09e86c502fa015405d808500ca04ac3b292ed047208dc1558293050604fc40880b31f9d00fe01f80f30021007e002806102e204140cb8b7f156204f4164801f0136020c1278393182d02fe85980d12159029e053800500c21f7425580bf22c5029e002806122b9024604880a6817f0f3c07440a7800a01848b34091803247ac0fb808f25a61eec7e4403f811e1eac01f81931ca100d601a802b22c210dc00980a71bc500ae8b0802b1cd100d600280351df2031484e810d1f5100d60488de3002600d403e4091887e029a002c005004e0132038c015002d01360c480e3000b001405f82af009a06240038090809b02fc04680bf00e2001402680d315fe033a069c2af09f60304066c1231f7d013603880d7009903060198ce70031013605f8071000a0abc06080cd009a03ca066c0c100260332060c0c12229033615781231f9e04b40368dc8809b04b402640c1825a422205fc071004645740289162814313d4050407180e2001c8af8007220e0514002409182463f02038c091017e01c40098de2817f03b4048c071000a024409482af0246004c6d24091800a02440a380cd025102461578087025101c6002814b00e2005c30f8091055e03dc0fa8a6903c21e343c180e703ba3efa048d167086e3ea400c8a3d22c501c6002813300e245a40898fa901224572038c2af00e204a2002c0bf208e00140608dbb00da410a060c0bf208e4084821807d01ae402c0098c74817f410c002802720660fb4099802b0271003607d80ff017e003200bc017026603048ae91ad2086034c7df40c18296005c09980cd000e0534060915f208a3f041498aa1002637ea060c14d0bb6187c060810922c5030602280c1055e04e67b6804f0271030604c81231962019407280c0829b001c8d7915b016a46ca07ec007235e103c00987871bed033630f80fd029a0334738414d829a0334734414d819a39440698e5481fb001c8ae91bf018e023200bc007002e2dd46158027055207bc07e9106829746c40a3d109208e001c8e7802722c20abc0918fc280870234075811b0086004c6fe4133800e04cc87940e1800e474c046916481af2cb427d840b01ae12ac07041418562048a061ca5901b502de1ff800c815f016c95f821d0832018c0eb862b0185014e15880b6804b45a405e92af104200947da90a5015e45d2012c0251efa))) (q (ReplayFast.packedGroup 5 0x1f742558003000e00340058af91cea3f04149800f23ae005435791ce801f001400b87dd0956066c272800723b6003400586ad01f2020400791ce802f007c000400d803a001c8e98009003a3c5c00e91b5003a003400b91c50c3e001408f801101d642d401c8e01021e39ea00bc01d23e9003600e807923be46d4000801d00160a540498121045205bc8fb400180ca00b4006804d00b6458c026800b00020164097400d809a00340038fae801b00740269165009a3ecc02680091df22b04020400b806600260048025001a398400580230249002e004800d1cc2002c884400d802e00340468026801b006400680250012000c079811b17b6102c04787ab0052087401d811d217100a67388d23187639fa00cc0090046003400b8027004a023406380211cee39fc2078b9b01e2394a006c02700320014012800900060034014802b215900a600b8003004e0064002800d001200fa00cc0090031009e00391bf000e002473a802501964742012c009003a39ec00391d3009a471406190b50046477c01e80e08047050c0014017809a0024011804d004d002600b8025009a00248b08013003a45946f1809d22b9005e0268023001300940148013000e005c311802f001205dc09091d88013004c0148025002e188c017804d001204cc53791cb153e37e2004c017002600940178073000a002401b804d026606346d2402f803a46c402391b51bee02748d64017802e00c401791ac8063009400b812901dd00be00b802f05620332017c0292395005e0098025002e00a40018007005e011c018800d012a001c1fe80a923b100c67f5913b24c2238c71540178006001400b91b8805f0094014801300060024017861f001a010c04a402f805e04a40398087031a0ac4721402d809a008a012c00319ce086c4c384f508ba13ec5ed800900be21bc04f824b0466019c00e819900d2004c09884ef0d860a9415183470632046408082a9004a00bc03f8056804b000c67384fb02620074026802522d900a60018029002a0a8c014800319ce13ec00e82a50c4213bc00a821b026a056436c8987184e1dec27a845d17b60024034819900be019c437834702cd00a60168028805f011c88191b91f7a09548d6402d800600740b8807100260134016916922da008c87991651f52378c051915c805b001400e9041220646c48d691b501fa3ef2014c01302da18840028163005246b2015c0211cb5009e00e916522ba00847344019803a46d48d680211ce1003e27d82048007003c0018046801f00140248003000e457c00780030032007e00391d90056441a00cc08f0f56001c00f82050512161c0c3400f8006) (q (ReplayFast.packedGroup 2 0x44009807a8003002c000800f1b4a0a4c362812a801f001c0008003001607d40088055009e006c7e2400780160004004801d00963c3476c8005000e1edc0878ea7009e362a003c00b001a00040018009011e4b4c786800500963b646a98d8b021e391c0108f0e800700240038f11008e001c8df8005002e) (ReplayFast.packedGroup 1 0x8f00aa00040018007235a035c0374003800e000c00680bb00aa1f8c0588001800e052400480050002002c08780111ce6035c08a400b8012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38149 : (runProg 6 (evenMask 217) (s38149,get4 s38149 0) p38149).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z641 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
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
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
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
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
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
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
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
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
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
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [28, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [28, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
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
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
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
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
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
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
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
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 20] [63] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 18] [15] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [63] 0 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 53] [15] 0 0 (by decide))
  have Z6151 := (m.poolC false [6, 53] [63] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 20] [63] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6247 := (m.poolC false [10, 20] [63] 0 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6303 := (m.poolC false [12, 20] [63] 0 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6473 := (m.poolC false [20, 53] [15] 0 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6491 := (m.poolC false [20, 60] [63] 0 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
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
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h50 h51 h57 h67 h69 h74 h82 h85 h89 h98 h105 h107 h115 h116 h117 h125
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u41 := (R u105 Z2083 105)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u97 := (R u113 (R u105 (R u65 Z1705 65) 105) 113)
  have good : Claims4 f s38149 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),Z3724,(R Z7290 u74 74),(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9)⟩,⟨Z1014,(R Z4686 u107 107),(R (R Z7685 u21 21) u85 85),Z1014⟩,⟨Z1897,Z5745,Z1897,Z1897⟩,⟨(R (R Z2839 u115 115) u117 117),(R (R Z6824 u21 21) u85 85),(R (R Z2839 u115 115) u117 117),(R (R Z2839 u115 115) u117 117)⟩⟩,⟨⟨Z309,Z3886,Z7393,Z309⟩,⟨(R u96 Z1247 96),Z5027,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2047 48),(R (R Z6056 u21 21) u85 85),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3081,(R (R Z6980 u21 21) u85 85),Z3081,Z3081⟩⟩,⟨⟨(R (R Z560 u67 67) u107 107),Z4210,(R (R Z7500 u82 82) u125 125),(R (R Z560 u67 67) u107 107)⟩,⟨Z1466,Z5224,Z1466,Z1466⟩,⟨(R u48 Z2349 48),(R (R Z6401 u21 21) u85 85),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3322,(R Z7101 u116 116),Z3322,Z3322⟩⟩,⟨⟨Z736,(R Z4446 u107 107),(R (R Z7591 u98 98) u116 116),Z736⟩,⟨(R u32 Z1638 32),Z5472,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u113 Z2510 113),(R Z6725 u116 116),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3495,(R (R Z7191 u74 74) u89 89),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z179,Z3793,(R (R (R Z7308 u21 21) u82 82) u85 85),Z179⟩,⟨Z1121,Z4741,(R (R Z7706 u89 89) u116 116),Z1121⟩,⟨Z1954,Z5812,Z1954,Z1954⟩,⟨(R u113 (R u105 Z2933 105) 113),(R Z6846 u98 98),(R u113 (R u105 Z2933 105) 113),(R u113 (R u105 Z2933 105) 113)⟩⟩,⟨⟨(R Z351 u67 67),Z4030,(R Z7413 u98 98),(R Z351 u67 67)⟩,⟨(R (R Z1356 u74 74) u89 89),Z5070,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R (R u105 (R Z2130 u97 97) 105) u107 107),Z6149,(R (R u105 (R Z2130 u97 97) 105) u107 107),(R (R u105 (R Z2130 u97 97) 105) u107 107)⟩,⟨Z3125,(R Z7038 u74 74),Z3125,Z3125⟩⟩,⟨⟨(R Z614 u74 74),Z4262,(R (R Z7518 u82 82) u89 89),(R Z614 u74 74)⟩,⟨(R u32 Z1521 32),Z5261,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2387 112),(R (R Z6462 u21 21) u85 85),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3357,(R (R Z7118 u89 89) u98 98),Z3357,Z3357⟩⟩,⟨⟨Z766,Z4506,Z7627,Z766⟩,⟨(R u96 Z1656 96),Z5547,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u49 Z2693 49),(R (R Z6750 u74 74) u82 82),(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3540,(R (R Z7210 u74 74) u82 82),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3832,(R (R (R Z7332 u21 21) u85 85) u89 89),(R u1 Z207 1)⟩,⟨Z1181,Z4872,(R (R Z7756 u98 98) u116 116),Z1181⟩,⟨Z1999,Z5867,Z1999,Z1999⟩,⟨Z2988,Z6878,Z2988,Z2988⟩⟩,⟨⟨Z389,Z4090,(R Z7435 u89 89),Z389⟩,⟨Z1395,Z5122,Z1395,Z1395⟩,⟨Z2214,(R (R Z6230 u74 74) u125 125),Z2214,Z2214⟩,⟨Z3203,(R (R Z7056 u21 21) u85 85),Z3203,Z3203⟩⟩,⟨⟨(R Z643 u9 9),Z4322,(R Z7543 u82 82),(R Z643 u9 9)⟩,⟨(R u96 Z1559 96),Z5309,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2429 112),(R (R (R Z6492 u21 21) u85 85) u125 125),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3413,Z7142,Z3413,Z3413⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4542,(R (R (R Z7644 u21 21) u85 85) u98 98),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R (R Z1812 u97 97) u107 107) u115 115),(R Z5632 u107 107),(R (R (R Z1812 u97 97) u107 107) u115 115),(R (R (R Z1812 u97 97) u107 107) u115 115)⟩,⟨Z2772,Z6770,Z2772,Z2772⟩,⟨Z3620,(R (R (R Z7229 u21 21) u74 74) u85 85),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z287,Z3869,(R Z7351 u89 89),Z287⟩,⟨(R u32 Z1210 32),Z4955,Z7794,(R u32 Z1210 32)⟩,⟨Z2022,(R (R Z5982 u21 21) u85 85),Z2022,Z2022⟩,⟨(R (R Z3021 u51 51) u57 57),(R (R (R Z6947 u21 21) u82 82) u85 85),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z4147,(R Z7467 u125 125),(R (R Z481 u2 2) u9 9)⟩,⟨(R u32 Z1424 32),Z5160,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u112 Z2287 112),(R (R Z6304 u21 21) u85 85),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R Z3261 u125 125),Z7079,(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨Z676,Z4386,(R (R Z7570 u21 21) u85 85),Z676⟩,⟨(R u96 Z1600 96),Z5380,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2474 112),(R Z6608 u116 116),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3445,(R Z7169 u125 125),Z3445,Z3445⟩⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z4605,(R (R Z7663 u21 21) u85 85),(R (R Z960 u3 3) u51 51)⟩,⟨(R (R Z1865 u98 98) u116 116),Z5706,(R (R Z1865 u98 98) u116 116),(R (R Z1865 u98 98) u116 116)⟩,⟨Z2795,(R Z6804 u82 82),Z2795,Z2795⟩,⟨Z3661,(R (R (R Z7251 u74 74) u98 98) u116 116),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3759,Z7294,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨(R (R Z1037 u82 82) u116 116),Z4710,(R (R Z7689 u89 89) u98 98),(R (R Z1037 u82 82) u116 116)⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),Z5751,(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,⟨Z2865,(R (R (R Z6828 u21 21) u85 85) u125 125),Z2865,Z2865⟩⟩,⟨⟨Z316,Z3982,(R (R (R Z7399 u21 21) u82 82) u85 85),Z316⟩,⟨(R (R Z1279 u9 9) u57 57),Z5058,(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨(R u112 Z2061 112),Z6084,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z3099 u116 116),(R Z6987 u89 89),(R Z3099 u116 116),(R Z3099 u116 116)⟩⟩,⟨⟨Z565,Z4222,(R (R (R Z7504 u21 21) u82 82) u85 85),Z565⟩,⟨Z1479,Z5237,Z1479,Z1479⟩,⟨(R u48 Z2359 48),(R Z6428 u116 116),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3326,Z7105,Z3326,Z3326⟩⟩,⟨⟨Z740,Z4458,(R Z7599 u116 116),Z740⟩,⟨(R u96 Z1644 96),Z5479,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R (R (R Z2574 u82 82) u98 98) u116 116),(R Z6734 u82 82),(R (R (R Z2574 u82 82) u98 98) u116 116),(R (R (R Z2574 u82 82) u98 98) u116 116)⟩,⟨Z3501,(R (R Z7196 u74 74) u116 116),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z184,Z3810,(R (R Z7314 u82 82) u116 116),Z184⟩,⟨(R (R Z1143 u82 82) u85 85),Z4763,(R (R Z7718 u89 89) u116 116),(R (R Z1143 u82 82) u85 85)⟩,⟨Z1966,Z5833,Z1966,Z1966⟩,⟨Z2962,Z6852,Z2962,Z2962⟩⟩,⟨⟨Z357,Z4050,Z7421,Z357⟩,⟨Z1360,Z5078,Z1360,Z1360⟩,⟨(R (R u105 (R Z2135 u97 97) 105) u107 107),(R Z6172 u74 74),(R (R u105 (R Z2135 u97 97) 105) u107 107),(R (R u105 (R Z2135 u97 97) 105) u107 107)⟩,⟨(R Z3131 u57 57),(R (R Z7042 u74 74) u89 89),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨Z620,Z4278,(R (R Z7523 u82 82) u98 98),Z620⟩,⟨(R u32 Z1531 32),Z5265,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2399,(R (R (R Z6472 u21 21) u85 85) u116 116),Z2399,Z2399⟩,⟨Z3378,(R Z7123 u89 89),Z3378,Z3378⟩⟩,⟨⟨Z771,Z4514,(R Z7631 u125 125),Z771⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5592 u107 107),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2742,(R (R Z6754 u74 74) u98 98),Z2742,Z2742⟩,⟨Z3560,(R (R (R Z7215 u21 21) u74 74) u85 85),Z3560,Z3560⟩⟩⟩,⟨⟨⟨Z257,Z3849,(R (R (R Z7337 u21 21) u85 85) u116 116),Z257⟩,⟨Z1193,Z4904,(R Z7761 u98 98),Z1193⟩,⟨Z2006,Z5871,Z2006,Z2006⟩,⟨Z2993,Z6893,Z2993,Z2993⟩⟩,⟨⟨Z401,Z4110,(R Z7441 u89 89),Z401⟩,⟨Z1405,Z5137,Z1405,Z1405⟩,⟨(R u48 Z2248 48),(R (R Z6246 u21 21) u85 85),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R Z3208 u125 125),Z7060,(R Z3208 u125 125),(R Z3208 u125 125)⟩⟩,⟨⟨Z648,Z4335,(R (R Z7554 u82 82) u116 116),Z648⟩,⟨Z1572,Z5341,Z1572,Z1572⟩,⟨(R u112 Z2436 112),(R Z6524 u89 89),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3424,Z7148,Z3424,Z3424⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4550,(R (R (R Z7649 u21 21) u85 85) u98 98),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1818,(R Z5642 u107 107),Z1818,Z1818⟩,⟨Z2776,(R (R Z6781 u21 21) u85 85),Z2776,Z2776⟩,⟨Z3637,(R (R (R Z7234 u21 21) u74 74) u85 85),Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z292,Z3873,(R (R Z7356 u98 98) u116 116),Z292⟩,⟨(R u32 Z1218 32),Z4980,(R Z7816 u125 125),(R u32 Z1218 32)⟩,⟨Z2026,(R Z5992 u98 98),Z2026,Z2026⟩,⟨Z3032,(R (R Z6959 u21 21) u85 85),Z3032,Z3032⟩⟩,⟨⟨Z518,Z4162,(R Z7477 u116 116),Z518⟩,⟨(R u32 Z1431 32),Z5183,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2311,(R Z6352 u82 82),Z2311,Z2311⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7085 u82 82) u98 98),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z680,Z4406,(R (R Z7575 u21 21) u85 85),Z680⟩,⟨(R u96 Z1604 96),Z5414,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2478 112),(R Z6656 u116 116),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3454,(R (R Z7174 u74 74) u82 82),Z3454,Z3454⟩⟩,⟨⟨(R (R Z985 u67 67) u115 115),Z4615,(R (R (R Z7673 u21 21) u85 85) u116 116),(R (R Z985 u67 67) u115 115)⟩,⟨(R Z1869 u116 116),Z5714,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R Z2808 u51 51),Z6809,(R Z2808 u51 51),(R Z2808 u51 51)⟩,⟨Z3672,(R Z7260 u74 74),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3763,Z7298,Z158⟩,⟨(R (R Z1041 u82 82) u116 116),Z4719,(R (R Z7694 u89 89) u98 98),(R (R Z1041 u82 82) u116 116)⟩,⟨Z1931,Z5764,Z1931,Z1931⟩,⟨Z2876,(R (R Z6833 u89 89) u116 116),Z2876,Z2876⟩⟩,⟨⟨(R Z326 u3 3),Z3998,(R Z7403 u82 82),(R Z326 u3 3)⟩,⟨Z1313,Z5062,Z1313,Z1313⟩,⟨(R u112 Z2070 112),(R (R Z6121 u21 21) u85 85),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R Z3104 u116 116),(R Z6997 u98 98),(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨Z590,Z4235,(R (R (R Z7509 u21 21) u82 82) u85 85),Z590⟩,⟨(R (R Z1513 u85 85) u89 89),Z5242,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u48 Z2363 48),(R (R (R Z6452 u21 21) u85 85) u89 89),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3333,(R (R Z7109 u21 21) u85 85),Z3333,Z3333⟩⟩,⟨⟨Z747,Z4470,Z7608,Z747⟩,⟨(R u96 Z1648 96),Z5505,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2648,(R Z6742 u116 116),Z2648,Z2648⟩,⟨Z3510,(R (R Z7201 u74 74) u125 125),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3821,(R (R Z7319 u82 82) u125 125),(R Z188 u67 67)⟩,⟨(R Z1147 u82 82),Z4779,(R Z7724 u89 89),(R Z1147 u82 82)⟩,⟨Z1974,Z5852,Z1974,Z1974⟩,⟨(R (R Z2970 u50 50) u57 57),Z6859,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z375,Z4066,(R (R Z7426 u21 21) u85 85),Z375⟩,⟨Z1375,Z5100,Z1375,Z1375⟩,⟨(R u105 Z2165 105),(R (R (R Z6187 u21 21) u74 74) u85 85),(R u105 Z2165 105),(R u105 Z2165 105)⟩,⟨Z3165,(R (R Z7047 u74 74) u116 116),Z3165,Z3165⟩⟩,⟨⟨Z628,Z4294,(R (R Z7528 u82 82) u98 98),Z628⟩,⟨(R u32 Z1535 32),Z5280,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2404 48),(R (R Z6480 u21 21) u85 85),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3388,(R (R Z7127 u89 89) u125 125),Z3388,Z3388⟩⟩,⟨⟨Z775,Z4526,(R (R (R Z7635 u21 21) u85 85) u89 89),Z775⟩,⟨(R (R Z1735 u2 2) u50 50),Z5600,(R (R Z1735 u2 2) u50 50),(R (R Z1735 u2 2) u50 50)⟩,⟨Z2749,(R Z6760 u74 74),Z2749,Z2749⟩,⟨Z3589,(R Z7219 u74 74),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z267,Z3859,(R (R Z7341 u21 21) u85 85),Z267⟩,⟨(R Z1197 u85 85),Z4916,(R Z7766 u98 98),(R Z1197 u85 85)⟩,⟨Z2013,(R Z5951 u125 125),Z2013,Z2013⟩,⟨Z2997,(R (R (R Z6905 u21 21) u74 74) u85 85),Z2997,Z2997⟩⟩,⟨⟨(R u65 Z443 65),Z4119,(R Z7448 u98 98),(R u65 Z443 65)⟩,⟨(R Z1409 u89 89),Z5141,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨(R u48 Z2259 48),(R Z6270 u116 116),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3234,Z7066,Z3234,Z3234⟩⟩,⟨⟨Z657,Z4355,(R Z7558 u82 82),Z657⟩,⟨(R u32 Z1576 32),Z5364,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2458 48),(R (R Z6548 u98 98) u116 116),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3432,(R Z7159 u116 116),Z3432,Z3432⟩⟩,⟨⟨(R Z904 u2 2),Z4570,(R (R (R Z7654 u21 21) u85 85) u116 116),(R Z904 u2 2)⟩,⟨Z1822,Z5658,Z1822,Z1822⟩,⟨(R Z2781 u117 117),(R (R (R Z6794 u21 21) u82 82) u85 85),(R Z2781 u117 117),(R Z2781 u117 117)⟩,⟨Z3644,(R (R (R Z7238 u74 74) u89 89) u98 98),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3877,(R (R Z7361 u98 98) u125 125),(R Z296 u69 69)⟩,⟨(R u96 Z1232 96),(R Z4985 u107 107),(R (R Z7839 u116 116) u125 125),(R u96 Z1232 96)⟩,⟨Z2030,Z6020,Z2030,Z2030⟩,⟨(R (R Z3049 u107 107) u115 115),(R (R (R Z6971 u21 21) u85 85) u89 89),(R (R Z3049 u107 107) u115 115),(R (R Z3049 u107 107) u115 115)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4182,(R Z7488 u125 125),(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1445 96),Z5189,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u105 Z2328 105),(R (R Z6360 u82 82) u89 89),(R u105 Z2328 105),(R u105 Z2328 105)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7091 u82 82),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z705,Z4418,(R Z7580 u89 89),Z705⟩,⟨(R u96 Z1608 96),Z5453,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2482 112),Z6684,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3462,(R (R Z7178 u74 74) u98 98),Z3462,Z3462⟩⟩,⟨⟨Z990,Z4642,(R (R (R (R Z7677 u21 21) u85 85) u116 116) u125 125),Z990⟩,⟨Z1874,Z5721,Z1874,Z1874⟩,⟨Z2821,Z6814,Z2821,Z2821⟩,⟨Z3680,(R Z7270 u74 74),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3769,Z7304,(R (R Z163 u2 2) u3 3)⟩,⟨Z1112,Z4726,(R (R Z7699 u89 89) u116 116),Z1112⟩,⟨Z1943,Z5788,Z1943,Z1943⟩,⟨(R Z2891 u116 116),(R Z6837 u89 89),(R Z2891 u116 116),(R Z2891 u116 116)⟩⟩,⟨⟨Z346,Z4014,(R Z7408 u82 82),Z346⟩,⟨Z1325,Z5066,Z1325,Z1325⟩,⟨(R u112 Z2076 112),(R Z6130 u98 98),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3114,Z7028,Z3114,Z3114⟩⟩,⟨⟨Z601,Z4247,(R (R Z7513 u82 82) u89 89),Z601⟩,⟨(R (R (R Z1517 u85 85) u89 89) u125 125),Z5257,(R (R (R Z1517 u85 85) u89 89) u125 125),(R (R (R Z1517 u85 85) u89 89) u125 125)⟩,⟨(R u112 Z2377 112),(R (R Z6457 u21 21) u85 85),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3341,(R (R Z7114 u21 21) u85 85),Z3341,Z3341⟩⟩,⟨⟨Z762,Z4486,(R Z7619 u116 116),Z762⟩,⟨(R u96 Z1652 96),Z5537,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u49 Z2682 49),Z6746,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3531,(R (R (R Z7205 u74 74) u82 82) u98 98),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3827,(R Z7326 u116 116),(R u1 Z195 1)⟩,⟨Z1166,Z4812,(R (R Z7732 u89 89) u125 125),Z1166⟩,⟨Z1990,(R Z5859 u107 107),Z1990,Z1990⟩,⟨Z2983,(R Z6871 u116 116),Z2983,Z2983⟩⟩,⟨⟨Z380,Z4079,(R (R Z7431 u21 21) u85 85),Z380⟩,⟨Z1381,Z5110,Z1381,Z1381⟩,⟨Z2206,(R Z6202 u74 74),Z2206,Z2206⟩,⟨Z3181,(R Z7051 u74 74),Z3181,Z3181⟩⟩,⟨⟨Z638,Z4309,(R Z7534 u82 82),Z638⟩,⟨(R u96 Z1549 96),Z5304,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2408 48),(R (R Z6488 u21 21) u85 85),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3395,(R (R Z7136 u98 98) u125 125),Z3395,Z3395⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4534,(R (R (R Z7640 u21 21) u85 85) u89 89),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1770,(R Z5611 u107 107),Z1770,Z1770⟩,⟨(R Z2756 u50 50),Z6766,(R Z2756 u50 50),(R Z2756 u50 50)⟩,⟨Z3616,(R Z7224 u74 74),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3863,(R (R Z7347 u89 89) u116 116),(R Z272 u2 2)⟩,⟨Z1201,Z4932,Z7774,Z1201⟩,⟨Z2017,(R Z5974 u82 82),Z2017,Z2017⟩,⟨Z3006,Z6930,Z3006,Z3006⟩⟩,⟨⟨Z472,Z4130,(R Z7455 u116 116),Z472⟩,⟨(R u32 Z1414 32),Z5145,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u112 Z2280 112),(R Z6290 u125 125),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3255,(R (R Z7070 u21 21) u85 85),Z3255,Z3255⟩⟩,⟨⟨(R Z668 u69 69),Z4374,(R (R Z7566 u82 82) u125 125),(R Z668 u69 69)⟩,⟨(R u32 Z1580 32),Z5371,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2468 48),(R (R Z6566 u98 98) u125 125),(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3437,Z7165,Z3437,Z3437⟩⟩,⟨⟨Z936,Z4586,(R (R Z7658 u21 21) u85 85),Z936⟩,⟨Z1843,Z5692,Z1843,Z1843⟩,⟨(R Z2785 u117 117),(R Z6798 u82 82),(R Z2785 u117 117),(R Z2785 u117 117)⟩,⟨Z3651,(R (R Z7243 u74 74) u89 89),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z302,Z3881,Z7375,Z302⟩,⟨(R u96 Z1241 96),Z5002,(R Z7851 u125 125),(R u96 Z1241 96)⟩,⟨(R u48 Z2039 48),Z6049,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3054,(R (R (R Z6976 u21 21) u85 85) u116 116),Z3054,Z3054⟩⟩,⟨⟨Z541,Z4198,(R Z7493 u82 82),Z541⟩,⟨(R u96 Z1452 96),Z5203,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2336,(R Z6384 u82 82),Z2336,Z2336⟩,⟨Z3318,(R (R Z7095 u21 21) u85 85),Z3318,Z3318⟩⟩,⟨⟨Z721,Z4431,(R Z7585 u89 89),Z721⟩,⟨(R u32 Z1631 32),Z5460,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u112 Z2487 112),Z6718,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3467,(R Z7186 u74 74),Z3467,Z3467⟩⟩,⟨⟨Z999,Z4662,(R (R (R Z7681 u21 21) u85 85) u125 125),Z999⟩,⟨Z1887,(R Z5741 u107 107),Z1887,Z1887⟩,⟨(R (R Z2834 u115 115) u117 117),(R (R (R Z6819 u21 21) u85 85) u98 98),(R (R Z2834 u115 115) u117 117),(R (R Z2834 u115 115) u117 117)⟩,⟨Z3715,(R (R Z7281 u74 74) u116 116),Z3715,Z3715⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3733,(R (R Z7291 u74 74) u125 125),(R u65 Z21 65)⟩,⟨Z1015,(R Z4690 u107 107),(R (R (R Z7686 u21 21) u85 85) u125 125),Z1015⟩,⟨Z1899,Z5746,Z1899,Z1899⟩,⟨Z2840,(R (R Z6825 u21 21) u85 85),Z2840,Z2840⟩⟩,⟨⟨Z310,Z3974,(R Z7394 u125 125),Z310⟩,⟨Z1255,Z5053,Z1255,Z1255⟩,⟨(R u48 Z2048 48),(R Z6062 u98 98),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3082,(R (R (R Z6981 u21 21) u85 85) u125 125),Z3082,Z3082⟩⟩,⟨⟨(R (R Z562 u67 67) u107 107),Z4211,(R (R (R (R Z7501 u21 21) u82 82) u85 85) u89 89),(R (R Z562 u67 67) u107 107)⟩,⟨Z1472,Z5230,Z1472,Z1472⟩,⟨(R u48 Z2350 48),(R (R Z6402 u21 21) u85 85),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3323,Z7102,Z3323,Z3323⟩⟩,⟨⟨Z737,Z4450,(R Z7592 u98 98),Z737⟩,⟨(R u32 Z1640 32),Z5473,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u113 Z2519 113),Z6726,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3496,(R (R Z7192 u74 74) u98 98),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z181,Z3794,(R (R Z7309 u82 82) u89 89),Z181⟩,⟨Z1137,Z4751,(R Z7707 u89 89),Z1137⟩,⟨Z1958,Z5813,Z1958,Z1958⟩,⟨Z2946,(R (R Z6847 u98 98) u125 125),Z2946,Z2946⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z4034,Z7414,(R (R Z352 u67 67) u69 69)⟩,⟨(R (R (R Z1357 u74 74) u82 82) u89 89),Z5071,(R (R (R Z1357 u74 74) u82 82) u89 89),(R (R (R Z1357 u74 74) u82 82) u89 89)⟩,⟨(R (R u105 (R Z2131 u97 97) 105) u107 107),Z6151,(R (R u105 (R Z2131 u97 97) 105) u107 107),(R (R u105 (R Z2131 u97 97) 105) u107 107)⟩,⟨(R Z3126 u57 57),(R (R Z7039 u74 74) u82 82),(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩,⟨⟨Z616,Z4266,(R (R Z7519 u82 82) u89 89),Z616⟩,⟨(R u32 Z1522 32),(R Z5262 u107 107),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2388 112),(R (R Z6464 u21 21) u85 85),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3359,(R Z7119 u89 89),Z3359,Z3359⟩⟩,⟨⟨Z767,Z4509,Z7628,Z767⟩,⟨(R u96 Z1657 96),Z5550,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u49 Z2698 49),(R Z6751 u74 74),(R u49 Z2698 49),(R u49 Z2698 49)⟩,⟨Z3553,(R (R Z7212 u74 74) u82 82),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3842,(R (R (R Z7333 u21 21) u85 85) u98 98),(R u1 Z212 1)⟩,⟨Z1184,Z4874,(R (R Z7757 u98 98) u116 116),Z1184⟩,⟨Z2001,Z5868,Z2001,Z2001⟩,⟨Z2989,Z6881,Z2989,Z2989⟩⟩,⟨⟨Z391,Z4094,(R Z7436 u89 89),Z391⟩,⟨Z1396,Z5127,Z1396,Z1396⟩,⟨Z2242,(R Z6238 u82 82),Z2242,Z2242⟩,⟨(R Z3205 u125 125),(R Z7057 u89 89),(R Z3205 u125 125),(R Z3205 u125 125)⟩⟩,⟨⟨(R Z644 u9 9),Z4326,(R (R Z7545 u82 82) u125 125),(R Z644 u9 9)⟩,⟨(R u96 Z1560 96),Z5312,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2430 112),(R (R Z6494 u89 89) u98 98),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3417,Z7143,Z3417,Z3417⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4543,(R (R (R (R Z7646 u21 21) u85 85) u98 98) u116 116),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),(R Z5638 u107 107),(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨Z2773,(R Z6773 u116 116),Z2773,Z2773⟩,⟨Z3632,(R (R (R Z7230 u21 21) u74 74) u85 85),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z288,Z3870,(R (R Z7352 u89 89) u125 125),Z288⟩,⟨(R u32 Z1212 32),Z4956,(R Z7804 u116 116),(R u32 Z1212 32)⟩,⟨Z2023,(R (R Z5983 u21 21) u85 85),Z2023,Z2023⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R Z6948 u82 82) u89 89),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4150,(R Z7474 u116 116),(R (R Z483 u2 2) u9 9)⟩,⟨(R u32 Z1425 32),Z5167,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R Z2292 u107 107),(R Z6310 u98 98),(R Z2292 u107 107),(R Z2292 u107 107)⟩,⟨Z3262,(R Z7082 u82 82),Z3262,Z3262⟩⟩,⟨⟨Z677,Z4390,(R (R (R Z7572 u21 21) u85 85) u116 116),Z677⟩,⟨(R u96 Z1601 96),Z5381,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2475 112),Z6612,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3446,Z7170,Z3446,Z3446⟩⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z4606,(R (R Z7664 u21 21) u85 85),(R (R Z962 u3 3) u51 51)⟩,⟨(R Z1866 u98 98),Z5707,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨Z2796,(R (R Z6806 u21 21) u85 85),Z2796,Z2796⟩,⟨Z3665,(R (R Z7253 u74 74) u98 98),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3760,(R (R Z7295 u21 21) u85 85),(R u65 Z62 65)⟩,⟨(R (R Z1038 u82 82) u116 116),Z4714,(R (R (R Z7691 u89 89) u98 98) u116 116),(R (R Z1038 u82 82) u116 116)⟩,⟨Z1924,Z5752,Z1924,Z1924⟩,⟨Z2866,(R (R Z6829 u89 89) u98 98),Z2866,Z2866⟩⟩,⟨⟨Z320,Z3986,(R (R Z7400 u82 82) u89 89),Z320⟩,⟨(R (R Z1280 u9 9) u57 57),Z5059,(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨(R u112 Z2064 112),Z6090,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R Z3100 u116 116),(R Z6989 u89 89),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z567,Z4227,(R (R (R (R Z7506 u21 21) u82 82) u85 85) u116 116),Z567⟩,⟨Z1482,Z5239,Z1482,Z1482⟩,⟨(R u48 Z2360 48),Z6440,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3327,(R Z7106 u125 125),Z3327,Z3327⟩⟩,⟨⟨Z743,Z4462,Z7600,Z743⟩,⟨(R u96 Z1645 96),Z5480,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2645,(R (R Z6736 u21 21) u85 85),Z2645,Z2645⟩,⟨Z3503,(R Z7197 u74 74),Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z185,Z3813,(R Z7316 u82 82),Z185⟩,⟨(R (R Z1144 u82 82) u85 85),Z4767,(R (R Z7719 u89 89) u116 116),(R (R Z1144 u82 82) u85 85)⟩,⟨Z1970,Z5837,Z1970,Z1970⟩,⟨Z2965,Z6853,Z2965,Z2965⟩⟩,⟨⟨Z366,Z4054,(R (R (R Z7423 u21 21) u85 85) u89 89),Z366⟩,⟨Z1362,Z5083,Z1362,Z1362⟩,⟨Z2136,(R (R Z6180 u74 74) u82 82),Z2136,Z2136⟩,⟨Z3158,(R (R Z7043 u74 74) u98 98),Z3158,Z3158⟩⟩,⟨⟨Z621,Z4282,(R (R (R Z7525 u82 82) u98 98) u116 116),Z621⟩,⟨(R u32 Z1532 32),Z5266,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2401,(R (R Z6473 u21 21) u85 85),Z2401,Z2401⟩,⟨Z3380,(R Z7124 u89 89),Z3380,Z3380⟩⟩,⟨⟨Z772,Z4518,(R Z7632 u125 125),Z772⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5597,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2743,(R Z6755 u74 74),Z2743,Z2743⟩,⟨Z3561,(R (R Z7216 u74 74) u89 89),Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z261,Z3852,(R (R Z7338 u21 21) u85 85),Z261⟩,⟨Z1194,Z4908,(R Z7763 u98 98),Z1194⟩,⟨Z2007,Z5872,Z2007,Z2007⟩,⟨Z2994,Z6896,Z2994,Z2994⟩⟩,⟨⟨Z403,Z4111,(R Z7442 u89 89),Z403⟩,⟨Z1406,Z5138,Z1406,Z1406⟩,⟨(R u48 Z2249 48),(R (R Z6247 u21 21) u85 85),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3211,(R Z7062 u116 116),Z3211,Z3211⟩⟩,⟨⟨Z650,Z4338,(R (R Z7555 u82 82) u116 116),Z650⟩,⟨(R u32 Z1573 32),Z5342,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2437 112),(R (R Z6532 u89 89) u125 125),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3425,Z7150,Z3425,Z3425⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4551,(R (R (R Z7650 u21 21) u85 85) u98 98),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1819,Z5648,Z1819,Z1819⟩,⟨Z2778,(R Z6783 u98 98),Z2778,Z2778⟩,⟨Z3639,(R (R (R Z7235 u21 21) u74 74) u85 85),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z293,Z3874,(R Z7358 u98 98),Z293⟩,⟨(R u32 Z1219 32),Z4981,(R Z7817 u125 125),(R u32 Z1219 32)⟩,⟨Z2027,Z5994,Z2027,Z2027⟩,⟨Z3038,(R Z6961 u98 98),Z3038,Z3038⟩⟩,⟨⟨Z519,(R Z4166 u107 107),(R Z7482 u125 125),Z519⟩,⟨(R u32 Z1432 32),Z5184,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2315,(R (R (R Z6353 u21 21) u82 82) u85 85),Z2315,Z2315⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7087 u82 82),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z694,Z4407,(R (R Z7576 u21 21) u85 85),Z694⟩,⟨(R u96 Z1605 96),Z5417,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2479 112),(R Z6664 u116 116),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3455,(R Z7175 u74 74),Z3455,Z3455⟩⟩,⟨⟨(R (R Z986 u67 67) u115 115),Z4618,(R (R (R Z7674 u21 21) u85 85) u116 116),(R (R Z986 u67 67) u115 115)⟩,⟨(R (R Z1870 u98 98) u116 116),Z5715,(R (R Z1870 u98 98) u116 116),(R (R Z1870 u98 98) u116 116)⟩,⟨(R Z2809 u51 51),Z6810,(R Z2809 u51 51),(R Z2809 u51 51)⟩,⟨Z3675,(R Z7262 u74 74),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3764,(R Z7301 u116 116),Z159⟩,⟨Z1095,Z4721,(R (R Z7695 u89 89) u98 98),Z1095⟩,⟨Z1934,Z5767,Z1934,Z1934⟩,⟨Z2882,(R Z6834 u89 89),Z2882,Z2882⟩⟩,⟨⟨Z334,Z4002,(R (R Z7405 u82 82) u116 116),Z334⟩,⟨Z1315,Z5063,Z1315,Z1315⟩,⟨(R u112 Z2071 112),(R (R Z6122 u21 21) u85 85),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3107,(R Z6999 u98 98),Z3107,Z3107⟩⟩,⟨⟨Z591,Z4238,(R (R (R Z7510 u21 21) u82 82) u85 85),Z591⟩,⟨(R (R (R Z1514 u85 85) u89 89) u125 125),Z5244,(R (R (R Z1514 u85 85) u89 89) u125 125),(R (R (R Z1514 u85 85) u89 89) u125 125)⟩,⟨(R u48 Z2364 48),(R (R (R Z6453 u21 21) u85 85) u98 98),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3335,(R (R Z7110 u21 21) u85 85),Z3335,Z3335⟩⟩,⟨⟨Z748,Z4474,Z7609,Z748⟩,⟨(R u96 Z1649 96),Z5506,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R (R Z2650 u50 50) u51 51),Z6743,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3515,(R (R Z7202 u74 74) u82 82),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3823,(R (R Z7320 u21 21) u85 85),(R Z189 u67 67)⟩,⟨Z1148,Z4783,(R (R Z7726 u89 89) u125 125),Z1148⟩,⟨(R Z1976 u98 98),(R Z5855 u107 107),(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨(R (R Z2971 u50 50) u57 57),Z6860,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z377,Z4070,(R (R (R Z7428 u21 21) u85 85) u116 116),Z377⟩,⟨Z1376,Z5101,Z1376,Z1376⟩,⟨(R u105 Z2168 105),(R (R (R Z6188 u21 21) u74 74) u85 85),(R u105 Z2168 105),(R u105 Z2168 105)⟩,⟨Z3167,(R Z7048 u74 74),Z3167,Z3167⟩⟩,⟨⟨Z632,Z4298,(R (R (R Z7530 u82 82) u98 98) u125 125),Z632⟩,⟨(R u96 Z1546 96),Z5287,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2405 48),(R (R Z6482 u21 21) u85 85),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3392,(R (R Z7131 u98 98) u116 116),Z3392,Z3392⟩⟩,⟨⟨Z777,Z4527,(R (R (R (R Z7637 u21 21) u85 85) u89 89) u116 116),Z777⟩,⟨(R (R Z1736 u2 2) u50 50),(R Z5602 u107 107),(R (R Z1736 u2 2) u50 50),(R (R Z1736 u2 2) u50 50)⟩,⟨Z2750,(R Z6761 u74 74),Z2750,Z2750⟩,⟨Z3613,(R (R Z7221 u74 74) u116 116),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R Z268 u2 2),Z3860,(R (R (R Z7342 u21 21) u85 85) u125 125),(R Z268 u2 2)⟩,⟨(R Z1198 u85 85),Z4924,(R (R Z7767 u98 98) u125 125),(R Z1198 u85 85)⟩,⟨Z2014,Z5956,Z2014,Z2014⟩,⟨Z2998,(R (R Z6911 u74 74) u116 116),Z2998,Z2998⟩⟩,⟨⟨(R u105 (R u65 Z447 65) 105),Z4122,(R Z7450 u98 98),(R u105 (R u65 Z447 65) 105)⟩,⟨(R Z1410 u89 89),(R Z5142 u107 107),(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨(R u48 Z2260 48),(R Z6272 u116 116),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3235,(R Z7067 u125 125),Z3235,Z3235⟩⟩,⟨⟨Z660,Z4362,(R Z7559 u82 82),Z660⟩,⟨(R u32 Z1577 32),Z5366,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2461 48),(R Z6552 u98 98),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3433,(R Z7160 u116 116),Z3433,Z3433⟩⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z4574,(R (R Z7655 u21 21) u85 85),(R (R Z906 u2 2) u50 50)⟩,⟨Z1828,Z5662,Z1828,Z1828⟩,⟨(R Z2782 u117 117),(R (R Z6795 u82 82) u89 89),(R Z2782 u117 117),(R Z2782 u117 117)⟩,⟨Z3645,(R (R Z7239 u74 74) u89 89),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R Z297 u69 69),Z3878,(R Z7364 u116 116),(R Z297 u69 69)⟩,⟨(R u96 Z1235 96),Z4988,(R (R Z7841 u116 116) u125 125),(R u96 Z1235 96)⟩,⟨(R u48 Z2032 48),(R Z6034 u74 74),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R (R Z3050 u107 107) u115 115),(R (R (R Z6972 u21 21) u85 85) u98 98),(R (R Z3050 u107 107) u115 115),(R (R Z3050 u107 107) u115 115)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4186,(R (R (R Z7489 u21 21) u82 82) u85 85),(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1446 96),Z5192,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2330,(R (R Z6362 u82 82) u98 98),Z2330,Z2330⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7092 u82 82),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z706,Z4422,(R (R Z7582 u89 89) u116 116),Z706⟩,⟨(R u32 Z1627 32),Z5454,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2483 112),Z6692,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3463,(R Z7180 u74 74),Z3463,Z3463⟩⟩,⟨⟨Z991,Z4646,(R (R Z7678 u21 21) u85 85),Z991⟩,⟨Z1875,Z5727,Z1875,Z1875⟩,⟨Z2822,Z6815,Z2822,Z2822⟩,⟨Z3684,(R (R Z7271 u74 74) u125 125),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3771,Z7305,(R (R Z164 u2 2) u3 3)⟩,⟨Z1113,Z4727,(R Z7701 u89 89),Z1113⟩,⟨Z1948,Z5792,Z1948,Z1948⟩,⟨(R Z2892 u116 116),(R (R Z6842 u98 98) u116 116),(R Z2892 u116 116),(R Z2892 u116 116)⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z4018,(R Z7409 u82 82),(R (R Z347 u67 67) u69 69)⟩,⟨Z1327,(R Z5067 u107 107),Z1327,Z1327⟩,⟨Z2079,(R Z6132 u98 98),Z2079,Z2079⟩,⟨Z3115,Z7029,Z3115,Z3115⟩⟩,⟨⟨Z611,Z4251,(R (R Z7514 u82 82) u89 89),Z611⟩,⟨(R (R (R Z1518 u85 85) u89 89) u125 125),Z5258,(R (R (R Z1518 u85 85) u89 89) u125 125),(R (R (R Z1518 u85 85) u89 89) u125 125)⟩,⟨(R u112 Z2378 112),(R (R Z6458 u21 21) u85 85),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3351,(R (R Z7115 u21 21) u85 85),Z3351,Z3351⟩⟩,⟨⟨Z763,(R Z4490 u107 107),(R Z7620 u116 116),Z763⟩,⟨(R u96 Z1653 96),Z5540,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u49 Z2686 49),(R Z6747 u125 125),(R u49 Z2686 49),(R u49 Z2686 49)⟩,⟨Z3533,(R (R Z7206 u74 74) u82 82),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3829,Z7328,(R u1 Z199 1)⟩,⟨Z1167,Z4848,(R Z7745 u98 98),Z1167⟩,⟨Z1992,(R Z5862 u107 107),Z1992,Z1992⟩,⟨Z2984,(R Z6872 u116 116),Z2984,Z2984⟩⟩,⟨⟨Z382,Z4082,(R (R Z7432 u21 21) u85 85),Z382⟩,⟨Z1383,Z5116,Z1383,Z1383⟩,⟨Z2208,(R (R Z6212 u74 74) u116 116),Z2208,Z2208⟩,⟨Z3182,(R (R Z7052 u74 74) u125 125),Z3182,Z3182⟩⟩,⟨⟨(R Z639 u9 9),Z4310,(R Z7536 u82 82),(R Z639 u9 9)⟩,⟨(R u96 Z1556 96),Z5305,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2409 48),(R (R (R Z6489 u21 21) u85 85) u125 125),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3397,Z7137,Z3397,Z3397⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4535,(R (R (R Z7641 u21 21) u85 85) u89 89),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1788 u3 3) u51 51),Z5624,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R Z2757 u50 50),(R (R Z6767 u21 21) u85 85),(R Z2757 u50 50),(R Z2757 u50 50)⟩,⟨Z3617,(R Z7225 u74 74),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z284,Z3864,(R Z7348 u89 89),Z284⟩,⟨(R u32 Z1203 32),Z4937,(R Z7782 u116 116),(R u32 Z1203 32)⟩,⟨Z2018,(R Z5976 u82 82),Z2018,Z2018⟩,⟨Z3009,(R (R Z6934 u21 21) u85 85),Z3009,Z3009⟩⟩,⟨⟨Z475,Z4138,Z7456,Z475⟩,⟨(R u32 Z1418 32),Z5146,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u112 Z2281 112),(R (R Z6301 u21 21) u85 85),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3256,(R Z7072 u98 98),Z3256,Z3256⟩⟩,⟨⟨(R Z669 u69 69),Z4378,(R (R (R Z7567 u21 21) u85 85) u89 89),(R Z669 u69 69)⟩,⟨(R u32 Z1581 32),(R Z5376 u107 107),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2471 48),(R (R Z6568 u98 98) u125 125),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3439,(R Z7166 u125 125),Z3439,Z3439⟩⟩,⟨⟨Z941,Z4590,(R (R (R Z7659 u21 21) u85 85) u125 125),Z941⟩,⟨Z1844,(R Z5697 u107 107),Z1844,Z1844⟩,⟨Z2787,(R (R Z6800 u82 82) u116 116),Z2787,Z2787⟩,⟨Z3656,(R (R Z7245 u74 74) u89 89),Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z303,Z3883,(R Z7376 u125 125),Z303⟩,⟨(R u96 Z1242 96),Z5007,(R Z7852 u125 125),(R u96 Z1242 96)⟩,⟨(R u48 Z2041 48),Z6051,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3075,(R (R Z6977 u21 21) u85 85),Z3075,Z3075⟩⟩,⟨⟨Z544,Z4202,(R Z7497 u82 82),Z544⟩,⟨(R u96 Z1456 96),Z5211,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u105 Z2339 105),(R Z6392 u82 82),(R u105 Z2339 105),(R u105 Z2339 105)⟩,⟨Z3319,(R Z7096 u89 89),Z3319,Z3319⟩⟩,⟨⟨(R Z723 u74 74),Z4434,(R Z7586 u89 89),(R Z723 u74 74)⟩,⟨(R u32 Z1632 32),Z5461,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u49 Z2500 49),(R (R Z6719 u21 21) u85 85),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3488,(R (R Z7188 u74 74) u82 82),Z3488,Z3488⟩⟩,⟨⟨Z1002,Z4666,(R (R Z7682 u21 21) u85 85),Z1002⟩,⟨Z1892,(R Z5742 u107 107),Z1892,Z1892⟩,⟨(R (R Z2835 u115 115) u117 117),(R (R Z6820 u21 21) u85 85),(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩,⟨Z3716,(R Z7284 u74 74),Z3716,Z3716⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3756,(R (R Z7292 u74 74) u125 125),(R u65 Z22 65)⟩,⟨Z1023,Z4694,(R (R (R Z7687 u21 21) u85 85) u125 125),Z1023⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),Z5748,(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,⟨Z2841,(R (R Z6826 u21 21) u85 85),Z2841,Z2841⟩⟩,⟨⟨Z314,Z3975,Z7395,Z314⟩,⟨(R Z1275 u9 9),Z5056,(R Z1275 u9 9),(R Z1275 u9 9)⟩,⟨(R u48 Z2050 48),(R Z6064 u98 98),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3088,(R Z6984 u89 89),Z3088,Z3088⟩⟩,⟨⟨(R (R Z563 u67 67) u107 107),Z4214,(R (R (R (R Z7502 u21 21) u82 82) u85 85) u98 98),(R (R Z563 u67 67) u107 107)⟩,⟨Z1473,Z5235,Z1473,Z1473⟩,⟨(R u48 Z2351 48),(R (R Z6404 u21 21) u85 85),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3324,Z7103,Z3324,Z3324⟩⟩,⟨⟨Z738,Z4454,(R Z7594 u98 98),Z738⟩,⟨(R u32 Z1642 32),Z5477,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R (R (R u113 (R Z2521 u97 97) 113) u115 115) u117 117),(R Z6731 u74 74),(R (R (R u113 (R Z2521 u97 97) 113) u115 115) u117 117),(R (R (R u113 (R Z2521 u97 97) 113) u115 115) u117 117)⟩,⟨Z3498,(R Z7193 u74 74),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z182,Z3799,(R (R Z7310 u82 82) u98 98),Z182⟩,⟨Z1141,Z4757,(R Z7708 u89 89),Z1141⟩,⟨Z1959,Z5815,Z1959,Z1959⟩,⟨Z2958,(R Z6850 u116 116),Z2958,Z2958⟩⟩,⟨⟨Z353,Z4038,Z7418,Z353⟩,⟨(R (R (R Z1358 u74 74) u82 82) u89 89),Z5072,(R (R (R Z1358 u74 74) u82 82) u89 89),(R (R (R Z1358 u74 74) u82 82) u89 89)⟩,⟨(R (R u105 (R Z2133 u97 97) 105) u107 107),Z6160,(R (R u105 (R Z2133 u97 97) 105) u107 107),(R (R u105 (R Z2133 u97 97) 105) u107 107)⟩,⟨(R Z3127 u57 57),(R Z7040 u74 74),(R Z3127 u57 57),(R Z3127 u57 57)⟩⟩,⟨⟨(R Z617 u74 74),Z4270,(R (R Z7520 u82 82) u89 89),(R Z617 u74 74)⟩,⟨(R u32 Z1523 32),Z5263,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2389 112),(R (R (R Z6469 u21 21) u85 85) u116 116),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3372,(R Z7120 u89 89),Z3372,Z3372⟩⟩,⟨⟨Z768,Z4510,(R Z7629 u125 125),Z768⟩,⟨(R u96 Z1658 96),Z5555,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2734,(R (R (R Z6752 u21 21) u74 74) u85 85),Z2734,Z2734⟩,⟨Z3555,(R (R Z7213 u74 74) u82 82),Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z247,Z3847,(R (R Z7334 u21 21) u85 85),Z247⟩,⟨Z1191,Z4900,(R (R (R Z7758 u98 98) u116 116) u125 125),Z1191⟩,⟨Z2002,Z5869,Z2002,Z2002⟩,⟨Z2991,(R Z6884 u74 74),Z2991,Z2991⟩⟩,⟨⟨Z392,(R Z4098 u107 107),(R (R Z7438 u89 89) u116 116),Z392⟩,⟨Z1403,Z5128,Z1403,Z1403⟩,⟨(R u48 Z2243 48),(R Z6240 u82 82),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R Z3206 u125 125),(R Z7058 u98 98),(R Z3206 u125 125),(R Z3206 u125 125)⟩⟩,⟨⟨Z645,Z4330,(R (R Z7552 u82 82) u116 116),Z645⟩,⟨(R u96 Z1561 96),Z5316,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2431 112),(R (R Z6512 u89 89) u116 116),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3418,(R Z7146 u116 116),Z3418,Z3418⟩⟩,⟨⟨Z830,Z4546,(R (R (R Z7647 u21 21) u85 85) u98 98),Z830⟩,⟨(R (R (R (R Z1815 u67 67) u97 97) u107 107) u115 115),(R Z5640 u107 107),(R (R (R (R Z1815 u67 67) u97 97) u107 107) u115 115),(R (R (R (R Z1815 u67 67) u97 97) u107 107) u115 115)⟩,⟨Z2774,Z6776,Z2774,Z2774⟩,⟨Z3633,(R (R (R (R Z7232 u21 21) u74 74) u85 85) u116 116),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z289,Z3871,(R Z7353 u98 98),Z289⟩,⟨(R u32 Z1215 32),Z4957,(R Z7814 u125 125),(R u32 Z1215 32)⟩,⟨Z2024,(R (R Z5984 u21 21) u85 85),Z2024,Z2024⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z6954 u82 82),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4154,(R Z7475 u116 116),(R (R Z484 u2 2) u9 9)⟩,⟨(R u32 Z1426 32),Z5173,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2295,(R Z6328 u116 116),Z2295,Z2295⟩,⟨Z3264,(R (R (R Z7083 u21 21) u82 82) u85 85),Z3264,Z3264⟩⟩,⟨⟨Z678,Z4394,(R (R Z7573 u21 21) u85 85),Z678⟩,⟨(R u96 Z1602 96),Z5386,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2476 112),Z6624,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3447,(R Z7171 u125 125),Z3447,Z3447⟩⟩,⟨⟨Z967,Z4607,(R (R Z7665 u21 21) u85 85),Z967⟩,⟨(R (R Z1867 u98 98) u116 116),Z5712,(R (R Z1867 u98 98) u116 116),(R (R Z1867 u98 98) u116 116)⟩,⟨Z2797,(R Z6807 u89 89),Z2797,Z2797⟩,⟨Z3668,(R (R Z7255 u74 74) u98 98),Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z87 u74 74) u82 82) u98 98),Z3761,(R Z7296 u89 89),(R (R (R Z87 u74 74) u82 82) u98 98)⟩,⟨(R (R Z1039 u82 82) u116 116),Z4715,(R (R Z7692 u89 89) u98 98),(R (R Z1039 u82 82) u116 116)⟩,⟨Z1929,Z5757,Z1929,Z1929⟩,⟨Z2869,(R Z6830 u89 89),Z2869,Z2869⟩⟩,⟨⟨(R Z322 u3 3),Z3990,(R (R Z7401 u82 82) u98 98),(R Z322 u3 3)⟩,⟨Z1307,Z5060,Z1307,Z1307⟩,⟨(R u112 Z2065 112),Z6112,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3101,(R Z6993 u98 98),Z3101,Z3101⟩⟩,⟨⟨Z580,(R Z4230 u107 107),(R (R (R Z7507 u21 21) u82 82) u85 85),Z580⟩,⟨Z1485,Z5240,Z1485,Z1485⟩,⟨(R u48 Z2361 48),(R (R (R Z6449 u21 21) u85 85) u89 89),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3328,(R (R (R Z7107 u21 21) u85 85) u89 89),Z3328,Z3328⟩⟩,⟨⟨Z745,Z4466,Z7602,Z745⟩,⟨(R u96 Z1646 96),Z5484,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2646,(R Z6738 u98 98),Z2646,Z2646⟩,⟨Z3505,(R Z7198 u74 74),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z186,Z3818,(R Z7317 u82 82),Z186⟩,⟨(R Z1145 u85 85),Z4773,(R (R Z7720 u89 89) u116 116),(R Z1145 u85 85)⟩,⟨(R Z1971 u98 98),Z5848,(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z6857 u116 116),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z372,Z4058,(R (R (R Z7424 u21 21) u85 85) u98 98),Z372⟩,⟨Z1371,Z5091,Z1371,Z1371⟩,⟨Z2156,(R (R (R Z6185 u21 21) u74 74) u85 85),Z2156,Z2156⟩,⟨Z3163,(R Z7044 u74 74),Z3163,Z3163⟩⟩,⟨⟨Z622,Z4286,(R (R Z7526 u82 82) u98 98),Z622⟩,⟨(R u32 Z1533 32),Z5267,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2402 48),(R (R Z6476 u21 21) u85 85),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3384,(R Z7125 u89 89),Z3384,Z3384⟩⟩,⟨⟨Z773,Z4519,(R (R (R (R Z7633 u21 21) u85 85) u89 89) u98 98),Z773⟩,⟨Z1723,Z5598,Z1723,Z1723⟩,⟨Z2744,(R (R Z6758 u74 74) u116 116),Z2744,Z2744⟩,⟨Z3572,(R (R Z7217 u74 74) u98 98),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z262,Z3854,(R (R Z7339 u21 21) u85 85),Z262⟩,⟨(R Z1195 u85 85),Z4910,(R Z7764 u98 98),(R Z1195 u85 85)⟩,⟨Z2009,Z5879,Z2009,Z2009⟩,⟨Z2995,(R Z6902 u74 74),Z2995,Z2995⟩⟩,⟨⟨Z404,Z4114,(R (R Z7443 u89 89) u125 125),Z404⟩,⟨(R Z1407 u89 89),Z5139,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨(R u48 Z2254 48),(R (R Z6248 u21 21) u85 85),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3222,Z7064,Z3222,Z3222⟩⟩,⟨⟨Z651,(R Z4346 u107 107),(R (R (R Z7556 u82 82) u116 116) u125 125),Z651⟩,⟨(R u32 Z1574 32),(R Z5346 u107 107),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R Z2453 u107 107),(R Z6536 u98 98),(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3427,(R Z7151 u125 125),Z3427,Z3427⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4554,(R (R (R (R Z7651 u21 21) u85 85) u98 98) u125 125),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1820,Z5649,Z1820,Z1820⟩,⟨Z2779,(R Z6787 u116 116),Z2779,Z2779⟩,⟨Z3641,(R (R (R Z7236 u21 21) u74 74) u85 85),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R Z294 u69 69),Z3875,(R Z7359 u98 98),(R Z294 u69 69)⟩,⟨(R u32 Z1221 32),Z4983,(R (R Z7836 u116 116) u125 125),(R u32 Z1221 32)⟩,⟨Z2028,Z5996,Z2028,Z2028⟩,⟨(R (R Z3046 u107 107) u115 115),Z6962,(R (R Z3046 u107 107) u115 115),(R (R Z3046 u107 107) u115 115)⟩⟩,⟨⟨Z522,Z4170,Z7484,Z522⟩,⟨(R u96 Z1440 96),Z5185,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R Z2316 u41 41),(R (R (R Z6354 u21 21) u82 82) u85 85),(R Z2316 u41 41),(R Z2316 u41 41)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7089 u82 82) u116 116),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z695,Z4410,(R (R (R Z7577 u21 21) u85 85) u125 125),Z695⟩,⟨(R u96 Z1606 96),Z5432,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2480 112),(R Z6668 u116 116),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3456,(R (R (R Z7176 u21 21) u74 74) u85 85),Z3456,Z3456⟩⟩,⟨⟨(R (R Z988 u67 67) u115 115),(R Z4626 u107 107),(R (R (R Z7675 u21 21) u85 85) u116 116),(R (R Z988 u67 67) u115 115)⟩,⟨Z1871,Z5716,Z1871,Z1871⟩,⟨(R Z2810 u51 51),(R Z6812 u116 116),(R Z2810 u51 51),(R Z2810 u51 51)⟩,⟨Z3677,(R Z7263 u74 74),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z3765,Z7302,Z160⟩,⟨Z1107,Z4722,(R (R (R Z7696 u89 89) u98 98) u125 125),Z1107⟩,⟨Z1936,Z5771,Z1936,Z1936⟩,⟨(R Z2887 u116 116),(R Z6835 u89 89),(R Z2887 u116 116),(R Z2887 u116 116)⟩⟩,⟨⟨Z335,Z4006,(R Z7406 u82 82),Z335⟩,⟨Z1316,Z5064,Z1316,Z1316⟩,⟨(R u112 Z2073 112),(R (R Z6124 u21 21) u85 85),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3108,(R (R Z7000 u98 98) u125 125),Z3108,Z3108⟩⟩,⟨⟨Z599,Z4242,(R (R (R (R Z7511 u21 21) u82 82) u85 85) u125 125),Z599⟩,⟨(R (R Z1515 u89 89) u125 125),Z5247,(R (R Z1515 u89 89) u125 125),(R (R Z1515 u89 89) u125 125)⟩,⟨(R u112 Z2375 112),(R (R (R Z6454 u21 21) u85 85) u98 98),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3337,(R (R (R Z7112 u21 21) u85 85) u116 116),Z3337,Z3337⟩⟩,⟨⟨Z749,Z4478,Z7610,Z749⟩,⟨(R u96 Z1650 96),Z5508,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R (R Z2651 u50 50) u51 51),Z6744,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3527,(R (R (R (R Z7203 u21 21) u74 74) u82 82) u85 85),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3824,(R Z7321 u89 89),(R Z190 u67 67)⟩,⟨Z1154,Z4789,(R Z7730 u89 89),Z1154⟩,⟨Z1977,(R Z5856 u107 107),Z1977,Z1977⟩,⟨Z2973,(R Z6869 u116 116),Z2973,Z2973⟩⟩,⟨⟨Z378,Z4074,(R (R Z7429 u21 21) u85 85),Z378⟩,⟨Z1378,Z5104,Z1378,Z1378⟩,⟨(R (R Z2188 u74 74) u98 98),(R (R Z6192 u74 74) u89 89),(R (R Z2188 u74 74) u98 98),(R (R Z2188 u74 74) u98 98)⟩,⟨Z3179,(R Z7049 u74 74),Z3179,Z3179⟩⟩,⟨⟨Z633,Z4302,(R Z7531 u82 82),Z633⟩,⟨(R u96 Z1547 96),(R Z5298 u107 107),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2406 48),(R (R Z6484 u21 21) u85 85),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3393,(R Z7132 u98 98),Z3393,Z3393⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z4530 u107 107),(R (R (R Z7638 u21 21) u85 85) u89 89),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z1737 u2 2) u50 50),Z5603,(R (R Z1737 u2 2) u50 50),(R (R Z1737 u2 2) u50 50)⟩,⟨Z2754,(R Z6762 u74 74),Z2754,Z2754⟩,⟨Z3614,(R Z7222 u74 74),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R Z269 u2 2),Z3861,(R (R Z7343 u89 89) u98 98),(R Z269 u2 2)⟩,⟨Z1199,Z4926,(R (R Z7768 u98 98) u125 125),Z1199⟩,⟨Z2015,(R Z5964 u74 74),Z2015,Z2015⟩,⟨Z2999,(R (R Z6920 u21 21) u85 85),Z2999,Z2999⟩⟩,⟨⟨(R u105 (R u65 Z450 65) 105),Z4123,(R Z7451 u98 98),(R u105 (R u65 Z450 65) 105)⟩,⟨(R Z1412 u89 89),Z5143,(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨(R u48 Z2261 48),Z6274,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3236,(R Z7068 u82 82),Z3236,Z3236⟩⟩,⟨⟨(R Z665 u69 69),Z4363,(R (R Z7560 u82 82) u125 125),(R Z665 u69 69)⟩,⟨(R u32 Z1578 32),Z5368,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2462 48),(R Z6556 u98 98),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3434,(R Z7161 u116 116),Z3434,Z3434⟩⟩,⟨⟨(R (R Z907 u2 2) u50 50),Z4578,(R (R Z7656 u21 21) u85 85),(R (R Z907 u2 2) u50 50)⟩,⟨Z1830,Z5671,Z1830,Z1830⟩,⟨(R Z2783 u117 117),(R (R Z6796 u82 82) u98 98),(R Z2783 u117 117),(R Z2783 u117 117)⟩,⟨Z3647,(R (R Z7240 u74 74) u89 89),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3879,Z7368,(R Z298 u69 69)⟩,⟨(R u96 Z1236 96),(R Z4996 u107 107),(R (R Z7842 u116 116) u125 125),(R u96 Z1236 96)⟩,⟨(R u48 Z2035 48),(R Z6035 u74 74),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R (R Z3051 u107 107) u115 115),(R (R Z6973 u21 21) u85 85),(R (R Z3051 u107 107) u115 115),(R (R Z3051 u107 107) u115 115)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4187,(R (R Z7490 u82 82) u89 89),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1450 96),Z5195,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u105 Z2332 105),(R Z6372 u82 82),(R u105 Z2332 105),(R u105 Z2332 105)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7093 u82 82),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R Z719 u74 74),Z4426,(R Z7583 u89 89),(R Z719 u74 74)⟩,⟨(R u32 Z1628 32),(R Z5458 u107 107),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2484 112),(R Z6714 u74 74),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3464,(R Z7184 u74 74),Z3464,Z3464⟩⟩,⟨⟨Z992,(R Z4650 u107 107),(R (R Z7679 u21 21) u85 85),Z992⟩,⟨Z1881,Z5733,Z1881,Z1881⟩,⟨Z2823,Z6816,Z2823,Z2823⟩,⟨Z3708,(R (R Z7278 u74 74) u116 116),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3773,(R Z7306 u125 125),(R (R Z165 u2 2) u3 3)⟩,⟨Z1114,Z4730,(R Z7702 u89 89),Z1114⟩,⟨Z1950,Z5794,Z1950,Z1950⟩,⟨(R u113 Z2921 113),(R Z6843 u98 98),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z4022,(R (R Z7411 u21 21) u85 85),(R (R Z348 u67 67) u69 69)⟩,⟨(R (R (R Z1354 u74 74) u82 82) u89 89),Z5068,(R (R (R Z1354 u74 74) u82 82) u89 89),(R (R (R Z1354 u74 74) u82 82) u89 89)⟩,⟨(R u105 Z2116 105),(R Z6146 u116 116),(R u105 Z2116 105),(R u105 Z2116 105)⟩,⟨Z3120,Z7032,Z3120,Z3120⟩⟩,⟨⟨(R Z612 u74 74),Z4254,(R (R (R Z7516 u82 82) u89 89) u116 116),(R Z612 u74 74)⟩,⟨Z1519,Z5259,Z1519,Z1519⟩,⟨(R u112 Z2385 112),(R (R Z6460 u21 21) u85 85),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3352,(R (R Z7116 u21 21) u85 85),Z3352,Z3352⟩⟩,⟨⟨Z764,Z4498,(R Z7621 u116 116),Z764⟩,⟨(R u96 Z1654 96),Z5541,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u49 Z2687 49),(R Z6748 u74 74),(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3534,(R (R Z7207 u74 74) u82 82),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3830,Z7330,(R u1 Z201 1)⟩,⟨(R Z1172 u21 21),Z4854,(R (R Z7754 u98 98) u116 116),(R Z1172 u21 21)⟩,⟨Z1993,Z5864,Z1993,Z1993⟩,⟨Z2985,(R (R Z6873 u116 116) u125 125),Z2985,Z2985⟩⟩,⟨⟨Z383,Z4083,(R (R (R Z7433 u21 21) u85 85) u125 125),Z383⟩,⟨Z1385,Z5117,Z1385,Z1385⟩,⟨Z2209,(R Z6216 u74 74),Z2209,Z2209⟩,⟨Z3184,Z7053,Z3184,Z3184⟩⟩,⟨⟨(R Z640 u9 9),Z4314,(R Z7537 u82 82),(R Z640 u9 9)⟩,⟨(R u96 Z1557 96),Z5306,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2410 48),(R (R (R Z6490 u21 21) u85 85) u125 125),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3399,(R Z7139 u116 116),Z3399,Z3399⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4538,(R (R (R (R Z7642 u21 21) u85 85) u89 89) u125 125),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R Z1789 u3 3) u51 51),Z5625,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R Z2759 u50 50),(R Z6768 u89 89),(R Z2759 u50 50),(R Z2759 u50 50)⟩,⟨Z3618,(R (R (R (R Z7227 u21 21) u74 74) u85 85) u89 89),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z285,Z3866,(R Z7349 u89 89),Z285⟩,⟨(R u32 Z1206 32),Z4939,(R Z7783 u116 116),(R u32 Z1206 32)⟩,⟨Z2019,Z5980,Z2019,Z2019⟩,⟨Z3018,Z6942,Z3018,Z3018⟩⟩,⟨⟨Z478,Z4142,Z7458,Z478⟩,⟨(R u32 Z1419 32),Z5147,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2285 112),(R (R Z6302 u21 21) u85 85),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R Z3258 u125 125),Z7074,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R Z670 u69 69),Z4379,(R (R (R Z7568 u21 21) u85 85) u98 98),(R Z670 u69 69)⟩,⟨(R u32 Z1582 32),Z5378,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2472 112),(R Z6580 u116 116),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3441,Z7167,Z3441,Z3441⟩⟩,⟨⟨(R Z958 u51 51),Z4594,(R (R (R Z7661 u21 21) u85 85) u116 116),(R Z958 u51 51)⟩,⟨Z1851,Z5701,Z1851,Z1851⟩,⟨Z2789,(R Z6802 u82 82),Z2789,Z2789⟩,⟨Z3658,(R (R Z7246 u74 74) u89 89),Z3658,Z3658⟩⟩⟩,⟨⟨⟨Z304,Z3884,(R Z7386 u116 116),Z304⟩,⟨(R u96 Z1244 96),Z5012,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2044 48),(R (R Z6053 u21 21) u85 85),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3077,(R (R Z6978 u21 21) u85 85),Z3077,Z3077⟩⟩,⟨⟨Z550,Z4203,(R Z7498 u82 82),Z550⟩,⟨(R u96 Z1457 96),Z5217,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R Z2345 u125 125),(R Z6396 u82 82),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3320,(R Z7097 u98 98),Z3320,Z3320⟩⟩,⟨⟨Z724,Z4438,(R (R Z7587 u89 89) u125 125),Z724⟩,⟨(R u32 Z1633 32),Z5463,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R Z6720 u89 89),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57)⟩,⟨Z3489,(R Z7189 u74 74),Z3489,Z3489⟩⟩,⟨⟨Z1004,Z4671,(R (R Z7683 u21 21) u85 85),Z1004⟩,⟨Z1894,Z5743,Z1894,Z1894⟩,⟨(R (R Z2836 u115 115) u117 117),(R (R Z6821 u21 21) u85 85),(R (R Z2836 u115 115) u117 117),(R (R Z2836 u115 115) u117 117)⟩,⟨Z3719,(R Z7288 u74 74),Z3719,Z3719⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3758,(R Z7293 u82 82),(R u65 Z31 65)⟩,⟨(R Z1036 u82 82),Z4695,(R (R Z7688 u89 89) u98 98),(R Z1036 u82 82)⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),Z5749,(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,⟨Z2864,(R (R Z6827 u21 21) u85 85),Z2864,Z2864⟩⟩,⟨⟨Z315,Z3978,(R Z7396 u125 125),Z315⟩,⟨(R (R Z1278 u9 9) u57 57),Z5057,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨(R u112 Z2058 112),(R Z6080 u116 116),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3094,(R (R Z6986 u89 89) u116 116),Z3094,Z3094⟩⟩,⟨⟨(R (R Z564 u67 67) u107 107),Z4218,(R (R (R Z7503 u21 21) u82 82) u85 85),(R (R Z564 u67 67) u107 107)⟩,⟨Z1476,Z5236,Z1476,Z1476⟩,⟨(R u48 Z2352 48),(R Z6410 u98 98),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3325,Z7104,Z3325,Z3325⟩⟩,⟨⟨Z739,Z4455,(R (R Z7596 u98 98) u125 125),Z739⟩,⟨(R u96 Z1643 96),Z5478,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u113 Z2553 113),Z6732,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3500,(R Z7194 u74 74),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z183,Z3800,(R Z7312 u82 82),Z183⟩,⟨(R (R Z1142 u82 82) u85 85),Z4758,(R Z7709 u89 89),(R (R Z1142 u82 82) u85 85)⟩,⟨Z1960,Z5816,Z1960,Z1960⟩,⟨Z2959,Z6851,Z2959,Z2959⟩⟩,⟨⟨Z354,Z4046,Z7419,Z354⟩,⟨(R (R Z1359 u74 74) u82 82),Z5077,(R (R Z1359 u74 74) u82 82),(R (R Z1359 u74 74) u82 82)⟩,⟨(R u105 (R Z2134 u97 97) 105),Z6164,(R u105 (R Z2134 u97 97) 105),(R u105 (R Z2134 u97 97) 105)⟩,⟨(R Z3130 u57 57),(R (R (R Z7041 u21 21) u74 74) u85 85),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z618,Z4274,(R (R (R Z7521 u82 82) u89 89) u125 125),Z618⟩,⟨(R u32 Z1530 32),Z5264,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2390 112),(R (R (R Z6470 u21 21) u85 85) u116 116),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3375,(R (R Z7122 u89 89) u116 116),Z3375,Z3375⟩⟩,⟨⟨Z770,Z4511,Z7630,Z770⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5591,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2738,(R (R Z6753 u74 74) u89 89),Z2738,Z2738⟩,⟨Z3559,(R (R (R Z7214 u74 74) u82 82) u125 125),Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z256,Z3848,(R (R Z7335 u21 21) u85 85),Z256⟩,⟨Z1192,Z4903,(R Z7759 u98 98),Z1192⟩,⟨Z2004,Z5870,Z2004,Z2004⟩,⟨Z2992,(R (R Z6889 u21 21) u85 85),Z2992,Z2992⟩⟩,⟨⟨Z398,Z4106,(R Z7439 u89 89),Z398⟩,⟨Z1404,Z5133,Z1404,Z1404⟩,⟨(R u48 Z2247 48),(R (R Z6245 u21 21) u85 85),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R Z3207 u125 125),Z7059,(R Z3207 u125 125),(R Z3207 u125 125)⟩⟩,⟨⟨Z647,Z4334,(R (R Z7553 u82 82) u116 116),Z647⟩,⟨Z1570,Z5330,Z1570,Z1570⟩,⟨(R u112 Z2435 112),(R Z6516 u89 89),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3420,Z7147,Z3420,Z3420⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4547,(R (R (R Z7648 u21 21) u85 85) u98 98),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R (R (R Z1817 u67 67) u97 97) u107 107) u115 115),(R Z5641 u107 107),(R (R (R (R Z1817 u67 67) u97 97) u107 107) u115 115),(R (R (R (R Z1817 u67 67) u97 97) u107 107) u115 115)⟩,⟨Z2775,Z6777,Z2775,Z2775⟩,⟨Z3635,(R (R (R Z7233 u21 21) u74 74) u85 85),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z291,Z3872,(R Z7354 u98 98),Z291⟩,⟨(R u32 Z1216 32),Z4979,Z7815,(R u32 Z1216 32)⟩,⟨Z2025,(R Z5990 u98 98),Z2025,Z2025⟩,⟨Z3029,(R Z6957 u82 82),Z3029,Z3029⟩⟩,⟨⟨Z512,Z4158,(R Z7476 u116 116),Z512⟩,⟨(R u32 Z1430 32),(R Z5178 u107 107),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2305,(R Z6348 u125 125),Z2305,Z2305⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7084 u82 82) u89 89),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z679,(R Z4398 u107 107),(R (R Z7574 u21 21) u85 85),Z679⟩,⟨(R u96 Z1603 96),Z5413,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2477 112),(R Z6628 u125 125),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3452,(R Z7172 u125 125),Z3452,Z3452⟩⟩,⟨⟨(R Z984 u115 115),Z4614,(R (R (R Z7666 u21 21) u85 85) u125 125),(R Z984 u115 115)⟩,⟨(R (R Z1868 u98 98) u116 116),Z5713,(R (R Z1868 u98 98) u116 116),(R (R Z1868 u98 98) u116 116)⟩,⟨Z2807,(R Z6808 u98 98),Z2807,Z2807⟩,⟨Z3670,(R (R (R Z7256 u74 74) u98 98) u125 125),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3762,(R Z7297 u98 98),Z141⟩,⟨(R Z1040 u116 116),Z4718,(R (R Z7693 u89 89) u98 98),(R Z1040 u116 116)⟩,⟨Z1930,Z5759,Z1930,Z1930⟩,⟨Z2870,(R Z6831 u89 89),Z2870,Z2870⟩⟩,⟨⟨(R Z323 u3 3),Z3994,(R Z7402 u82 82),(R Z323 u3 3)⟩,⟨Z1312,Z5061,Z1312,Z1312⟩,⟨(R u112 Z2067 112),(R Z6114 u82 82),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R Z3103 u116 116),(R Z6996 u98 98),(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨Z588,Z4234,(R (R (R Z7508 u21 21) u82 82) u85 85),Z588⟩,⟨(R Z1490 u21 21),(R Z5241 u107 107),(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u48 Z2362 48),(R (R (R Z6450 u21 21) u85 85) u89 89),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3331,(R (R (R Z7108 u21 21) u85 85) u98 98),Z3331,Z3331⟩⟩,⟨⟨Z746,Z4467,Z7603,Z746⟩,⟨(R u96 Z1647 96),Z5486,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2647,Z6739,Z2647,Z2647⟩,⟨Z3506,(R Z7199 u74 74),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z187,Z3820,(R Z7318 u82 82),Z187⟩,⟨(R (R Z1146 u82 82) u85 85),Z4774,(R (R (R Z7722 u89 89) u116 116) u125 125),(R (R Z1146 u82 82) u85 85)⟩,⟨(R Z1972 u98 98),Z5849,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R (R Z2968 u50 50) u57 57),Z6858,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z374,Z4062,(R (R Z7425 u21 21) u85 85),Z374⟩,⟨Z1374,Z5097,Z1374,Z1374⟩,⟨(R Z2159 u41 41),(R (R (R Z6186 u21 21) u74 74) u85 85),(R Z2159 u41 41),(R Z2159 u41 41)⟩,⟨Z3164,(R Z7045 u74 74),Z3164,Z3164⟩⟩,⟨⟨Z626,(R Z4290 u107 107),(R (R Z7527 u82 82) u98 98),Z626⟩,⟨(R u32 Z1534 32),Z5272,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2403 48),(R (R Z6477 u21 21) u85 85),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3385,(R Z7126 u89 89),Z3385,Z3385⟩⟩,⟨⟨Z774,Z4522,(R (R (R Z7634 u21 21) u85 85) u89 89),Z774⟩,⟨(R Z1734 u2 2),Z5599,(R Z1734 u2 2),(R Z1734 u2 2)⟩,⟨Z2748,(R Z6759 u74 74),Z2748,Z2748⟩,⟨Z3579,(R Z7218 u74 74),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z263,Z3855,(R (R Z7340 u21 21) u85 85),Z263⟩,⟨(R Z1196 u85 85),Z4911,(R (R Z7765 u98 98) u125 125),(R Z1196 u85 85)⟩,⟨Z2010,Z5922,Z2010,Z2010⟩,⟨Z2996,(R (R Z6903 u74 74) u82 82),Z2996,Z2996⟩⟩,⟨⟨Z405,Z4118,(R (R Z7447 u98 98) u116 116),Z405⟩,⟨(R Z1408 u89 89),Z5140,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u48 Z2255 48),(R Z6254 u98 98),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3229,Z7065,Z3229,Z3229⟩⟩,⟨⟨Z654,Z4354,(R Z7557 u82 82),Z654⟩,⟨(R u32 Z1575 32),Z5362,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2456 48),(R Z6540 u98 98),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3430,(R Z7158 u116 116),Z3430,Z3430⟩⟩,⟨⟨Z894,Z4558,(R (R Z7652 u21 21) u85 85),Z894⟩,⟨Z1821,Z5652,Z1821,Z1821⟩,⟨Z2780,(R Z6793 u82 82),Z2780,Z2780⟩,⟨Z3642,(R (R (R (R Z7237 u21 21) u74 74) u85 85) u125 125),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3876,(R Z7360 u98 98),(R Z295 u69 69)⟩,⟨(R u96 Z1229 96),Z4984,(R Z7837 u116 116),(R u96 Z1229 96)⟩,⟨Z2029,(R Z6008 u116 116),Z2029,Z2029⟩,⟨(R Z3047 u115 115),Z6966,(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z531,Z4171,(R Z7485 u125 125),Z531⟩,⟨(R u96 Z1444 96),Z5186,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u105 Z2326 105),(R (R (R Z6356 u21 21) u82 82) u85 85),(R u105 Z2326 105),(R u105 Z2326 105)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7090 u82 82),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z697,Z4414,(R (R Z7578 u89 89) u98 98),Z697⟩,⟨(R u96 Z1607 96),Z5443,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2481 112),(R (R Z6672 u116 116) u125 125),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3460,(R (R Z7177 u74 74) u89 89),Z3460,Z3460⟩⟩,⟨⟨Z989,Z4634,(R (R (R Z7676 u21 21) u85 85) u116 116),Z989⟩,⟨Z1873,Z5720,Z1873,Z1873⟩,⟨(R Z2813 u51 51),Z6813,(R Z2813 u51 51),(R Z2813 u51 51)⟩,⟨Z3679,(R (R Z7264 u74 74) u125 125),Z3679,Z3679⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z3767,Z7303,Z161⟩,⟨Z1108,Z4725,(R Z7697 u89 89),Z1108⟩,⟨Z1941,Z5785,Z1941,Z1941⟩,⟨Z2890,(R Z6836 u89 89),Z2890,Z2890⟩⟩,⟨⟨Z336,Z4010,(R Z7407 u82 82),Z336⟩,⟨Z1317,Z5065,Z1317,Z1317⟩,⟨(R u112 Z2074 112),(R Z6126 u89 89),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3109,(R Z7025 u116 116),Z3109,Z3109⟩⟩,⟨⟨Z600,Z4243,(R (R (R Z7512 u82 82) u89 89) u98 98),Z600⟩,⟨(R (R Z1516 u85 85) u125 125),Z5253,(R (R Z1516 u85 85) u125 125),(R (R Z1516 u85 85) u125 125)⟩,⟨(R u112 Z2376 112),(R (R (R Z6456 u21 21) u85 85) u98 98),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3339,(R (R Z7113 u21 21) u85 85),Z3339,Z3339⟩⟩,⟨⟨Z761,Z4482,(R Z7611 u125 125),Z761⟩,⟨(R u96 Z1651 96),Z5511,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R (R Z2652 u50 50) u51 51),Z6745,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3528,(R (R (R Z7204 u74 74) u82 82) u89 89),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3825,(R Z7322 u98 98),(R Z191 u67 67)⟩,⟨Z1155,Z4804,(R (R Z7731 u89 89) u125 125),Z1155⟩,⟨Z1989,(R Z5858 u107 107),Z1989,Z1989⟩,⟨Z2978,(R Z6870 u116 116),Z2978,Z2978⟩⟩,⟨⟨Z379,Z4078,(R (R Z7430 u21 21) u85 85),Z379⟩,⟨Z1380,Z5105,Z1380,Z1380⟩,⟨Z2197,(R (R Z6194 u74 74) u98 98),Z2197,Z2197⟩,⟨Z3180,(R Z7050 u74 74),Z3180,Z3180⟩⟩,⟨⟨Z634,Z4306,(R (R Z7533 u82 82) u116 116),Z634⟩,⟨(R u96 Z1548 96),Z5303,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2407 48),(R (R Z6485 u21 21) u85 85),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3394,(R Z7134 u98 98),Z3394,Z3394⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z4531 u107 107),(R (R (R Z7639 u21 21) u85 85) u89 89),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1765,Z5610,Z1765,Z1765⟩,⟨(R Z2755 u50 50),(R Z6765 u82 82),(R Z2755 u50 50),(R Z2755 u50 50)⟩,⟨Z3615,(R Z7223 u74 74),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3862,(R Z7345 u89 89),(R Z270 u2 2)⟩,⟨(R Z1200 u85 85),Z4927,(R Z7770 u116 116),(R Z1200 u85 85)⟩,⟨Z2016,Z5966,Z2016,Z2016⟩,⟨Z3005,(R Z6921 u89 89),Z3005,Z3005⟩⟩,⟨⟨Z471,Z4126,(R (R Z7452 u98 98) u125 125),Z471⟩,⟨Z1413,Z5144,Z1413,Z1413⟩,⟨(R u112 Z2279 112),Z6284,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3254,Z7069,Z3254,Z3254⟩⟩,⟨⟨(R Z666 u69 69),Z4370,(R (R Z7563 u82 82) u125 125),(R Z666 u69 69)⟩,⟨(R u32 Z1579 32),Z5370,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2466 48),(R Z6564 u98 98),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3436,(R (R Z7162 u116 116) u125 125),Z3436,Z3436⟩⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z4582,(R (R Z7657 u21 21) u85 85),(R (R Z908 u2 2) u50 50)⟩,⟨Z1834,Z5679,Z1834,Z1834⟩,⟨(R Z2784 u117 117),(R Z6797 u82 82),(R Z2784 u117 117),(R Z2784 u117 117)⟩,⟨Z3649,(R (R (R Z7242 u74 74) u89 89) u116 116),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z300,Z3880,Z7373,Z300⟩,⟨(R u96 Z1238 96),Z5001,Z7849,(R u96 Z1238 96)⟩,⟨(R u48 Z2038 48),(R Z6036 u74 74),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3052,(R (R Z6974 u21 21) u85 85),Z3052,Z3052⟩⟩,⟨⟨Z539,Z4190,(R (R Z7491 u82 82) u98 98),Z539⟩,⟨(R u96 Z1451 96),Z5197,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u105 Z2334 105),(R (R Z6380 u82 82) u116 116),(R u105 Z2334 105),(R u105 Z2334 105)⟩,⟨Z3317,(R (R Z7094 u82 82) u125 125),Z3317,Z3317⟩⟩,⟨⟨(R Z720 u74 74),Z4430,(R Z7584 u89 89),(R Z720 u74 74)⟩,⟨(R u32 Z1629 32),Z5459,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2485 112),(R Z6717 u82 82),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3465,(R Z7185 u74 74),Z3465,Z3465⟩⟩,⟨⟨Z993,Z4658,(R (R Z7680 u21 21) u85 85),Z993⟩,⟨Z1886,(R Z5738 u107 107),Z1886,Z1886⟩,⟨Z2833,(R (R (R Z6818 u21 21) u85 85) u89 89),Z2833,Z2833⟩,⟨Z3710,(R (R Z7280 u74 74) u116 116),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨Z178,Z3774,(R Z7307 u82 82),Z178⟩,⟨(R Z1119 u21 21),Z4734,(R Z7703 u89 89),(R Z1119 u21 21)⟩,⟨Z1953,Z5811,Z1953,Z1953⟩,⟨(R u113 (R u105 Z2927 105) 113),(R Z6844 u98 98),(R u113 (R u105 Z2927 105) 113),(R u113 (R u105 Z2927 105) 113)⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),(R Z4026 u107 107),(R Z7412 u89 89),(R (R Z349 u67 67) u69 69)⟩,⟨(R (R Z1355 u82 82) u89 89),Z5069,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨(R u105 Z2128 105),(R Z6148 u116 116),(R u105 Z2128 105),(R u105 Z2128 105)⟩,⟨Z3121,(R Z7037 u74 74),Z3121,Z3121⟩⟩,⟨⟨(R Z613 u74 74),Z4258,(R (R Z7517 u82 82) u89 89),(R Z613 u74 74)⟩,⟨(R u32 Z1520 32),Z5260,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2386 112),(R (R Z6461 u21 21) u85 85),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3353,(R (R (R Z7117 u21 21) u85 85) u125 125),Z3353,Z3353⟩⟩,⟨⟨Z765,Z4502,(R Z7626 u125 125),Z765⟩,⟨(R u96 Z1655 96),Z5543,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u49 Z2692 49),(R Z6749 u74 74),(R u49 Z2692 49),(R u49 Z2692 49)⟩,⟨Z3536,(R (R (R Z7209 u74 74) u82 82) u116 116),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3831,(R Z7331 u125 125),(R u1 Z205 1)⟩,⟨Z1173,(R Z4862 u107 107),(R (R Z7755 u98 98) u116 116),Z1173⟩,⟨Z1996,Z5865,Z1996,Z1996⟩,⟨Z2986,(R Z6877 u125 125),Z2986,Z2986⟩⟩,⟨⟨Z386,Z4086,(R (R Z7434 u89 89) u98 98),Z386⟩,⟨Z1394,(R Z5121 u107 107),Z1394,Z1394⟩,⟨(R Z2212 u41 41),(R Z6224 u74 74),(R Z2212 u41 41),(R Z2212 u41 41)⟩,⟨Z3201,Z7055,Z3201,Z3201⟩⟩,⟨⟨(R Z641 u9 9),Z4318,(R Z7542 u82 82),(R Z641 u9 9)⟩,⟨(R u96 Z1558 96),Z5308,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2411 48),(R (R (R Z6491 u21 21) u85 85) u125 125),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3412,Z7141,Z3412,Z3412⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4539,(R (R (R Z7643 u21 21) u85 85) u98 98),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R Z1791 u3 3) u51 51),(R Z5626 u107 107),(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨Z2771,(R Z6769 u98 98),Z2771,Z2771⟩,⟨Z3619,(R (R (R (R Z7228 u21 21) u74 74) u85 85) u98 98),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z286,Z3868,(R Z7350 u89 89),Z286⟩,⟨(R u32 Z1209 32),Z4942,(R Z7785 u116 116),(R u32 Z1209 32)⟩,⟨Z2021,(R (R Z5981 u21 21) u85 85),Z2021,Z2021⟩,⟨(R (R Z3020 u51 51) u57 57),(R Z6945 u125 125),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z4146,(R Z7462 u116 116),(R (R Z480 u2 2) u9 9)⟩,⟨(R u32 Z1420 32),Z5152,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u112 Z2286 112),(R (R Z6303 u21 21) u85 85),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R Z3260 u125 125),(R Z7076 u116 116),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨Z671,Z4382,(R (R Z7569 u21 21) u85 85),Z671⟩,⟨(R u96 Z1599 96),Z5379,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2473 112),(R Z6600 u125 125),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3443,Z7168,Z3443,Z3443⟩⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z4602,(R (R Z7662 u21 21) u85 85),(R (R Z959 u3 3) u51 51)⟩,⟨Z1853,Z5704,Z1853,Z1853⟩,⟨Z2791,(R Z6803 u82 82),Z2791,Z2791⟩,⟨Z3660,(R (R (R Z7247 u74 74) u89 89) u125 125),Z3660,Z3660⟩⟩⟩,⟨⟨⟨Z308,Z3885,(R Z7391 u125 125),Z308⟩,⟨(R u96 Z1245 96),Z5025,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2045 48),(R (R Z6054 u21 21) u85 85),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3078,(R (R Z6979 u21 21) u85 85),Z3078,Z3078⟩⟩,⟨⟨(R Z559 u67 67),Z4206,(R Z7499 u82 82),(R Z559 u67 67)⟩,⟨(R u96 Z1458 96),Z5221,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2348,(R (R Z6400 u82 82) u125 125),Z2348,Z2348⟩,⟨Z3321,Z7099,Z3321,Z3321⟩⟩,⟨⟨Z735,Z4442,(R Z7589 u98 98),Z735⟩,⟨(R u32 Z1636 32),Z5464,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u113 Z2508 113),Z6722,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3493,(R (R (R Z7190 u21 21) u74 74) u85 85),Z3493,Z3493⟩⟩,⟨⟨Z1005,(R Z4682 u107 107),(R (R (R Z7684 u21 21) u85 85) u125 125),Z1005⟩,⟨Z1896,Z5744,Z1896,Z1896⟩,⟨(R Z2838 u115 115),(R (R (R Z6823 u21 21) u85 85) u116 116),(R Z2838 u115 115),(R Z2838 u115 115)⟩,⟨Z3721,(R (R Z7289 u74 74) u125 125),Z3721,Z3721⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38149 ok38149)
