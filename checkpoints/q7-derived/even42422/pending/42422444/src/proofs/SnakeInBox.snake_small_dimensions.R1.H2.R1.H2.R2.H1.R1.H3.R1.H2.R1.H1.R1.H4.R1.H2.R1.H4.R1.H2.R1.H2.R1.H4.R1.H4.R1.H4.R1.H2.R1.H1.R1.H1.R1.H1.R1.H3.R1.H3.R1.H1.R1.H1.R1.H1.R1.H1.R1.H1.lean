import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s35466 : Store4 := (node (node (node (node (node (node (lf 1204363) (lf 3506559) (lf 135247849373732) (lf 1204363)) (node (lf 7583703085) (lf 1135043458626453624) (lf 7583703085) (lf 7583703085)) (node (lf 5436465225) (lf 1157552657650221078) (lf 5436465225) (lf 5436465225)) (node (lf 68727329169461) (lf 693632411296284686) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 113811198828687) (lf 927831143905607708) (lf 1107993268392067110) (lf 113811198828687)) (node (lf 16711622839) (lf 900822190525055004) (lf 16711622839) (lf 16711622839)) (node (lf 135804250415315) (lf 1157554862176436328) (lf 135804250415315) (lf 135804250415315)) (node (lf 114852675792889672658288700) (lf 135250265948186) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1269787) (lf 918841537910636588) (lf 111058862293042) (lf 1269787)) (node (lf 2105533) (lf 7527091336166825705524) (lf 2105533) (lf 2105533)) (node (lf 6241869853) (lf 74769341120520) (lf 6241869853) (lf 6241869853)) (node (lf 3359007) (lf 14093860946) (lf 3359007) (lf 3359007))) (node (node (lf 3557105701) (lf 112162669617228) (lf 3557105701) (lf 3557105701)) (node (lf 8560262138234951729288) (lf 9298276025712291807322) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 132506789159081) (lf 108861046964236) (lf 132506789159081) (lf 132506789159081)) (node (lf 3195219) (lf 7748524306153106620438) (lf 3195219) (lf 3195219)))) (node (node (node (lf 40134926082057) (lf 900827137522073616) (lf 135247849472036) (lf 40134926082057)) (node (lf 20535738419) (lf 837756402310299672) (lf 20535738419) (lf 20535738419)) (node (lf 16174948553) (lf 141302814277668) (lf 16174948553) (lf 16174948553)) (node (lf 66528440148023) (lf 945833992576647182) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 114908697059469) (lf 900809546275553310) (lf 108856349179946) (lf 114908697059469)) (node (lf 4094074909) (lf 7896017198347805163550) (lf 4094074909) (lf 4094074909)) (node (lf 8191327264458147414166) (lf 5682236760618164142088) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2105473) (lf 13153894438) (lf 2105473) (lf 2105473))) (node (node (lf 120409073901723) (lf 927837191689322542) (lf 945863682075279428) (lf 120409073901723)) (node (lf 5704884293) (lf 981886985562701878) (lf 5704884293) (lf 5704884293)) (node (lf 6375989279) (lf 945830694041731080) (lf 6375989279) (lf 6375989279)) (node (lf 3244331) (lf 7453178242589612261398) (lf 3244331) (lf 3244331))) (node (node (lf 89464347826477860678565896) (lf 963880284506996808) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 8634058123378647646346) (lf 639588115115261964) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1941613) (lf 909804095509135372) (lf 1941613) (lf 1941613)) (node (lf 3473761) (lf 9076897045045469675542) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1155085) (lf 878294296514854936) (lf 1062960569982205988) (lf 1155085)) (node (lf 31339772796967) (lf 7822239225953552613400) (lf 31339772796967) (lf 31339772796967)) (node (lf 8043744303020015894674) (lf 141303082745898) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1144050111280234678) (lf 9076707889463073259534) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 30238650343447) (lf 810740302842593320) (lf 945864778902454314) (lf 30238650343447)) (node (lf 4228309039) (lf 9371756729744811786280) (lf 4228309039) (lf 4228309039)) (node (lf 14564384981) (lf 9127100424) (lf 14564384981) (lf 14564384981)) (node (lf 3547567) (lf 16509747242) (lf 3547567) (lf 3547567))) (node (node (lf 1302559) (lf 918833290969448500) (lf 1108000965242306642) (lf 1302559)) (node (lf 117661570228418) (lf 1144031965579558998) (lf 117661570228418) (lf 117661570228418)) (node (lf 1056861) (lf 1044909887320375304) (lf 1056861) (lf 1056861)) (node (lf 3424567) (lf 82466727837718) (lf 3424567) (lf 3424567))) (node (node (lf 24741897609229) (lf 954876381639639118) (lf 24741897609229) (lf 24741897609229)) (node (lf 130305886871693) (lf 88520215789582) (lf 130305886871693) (lf 130305886871693)) (node (lf 16175161551) (lf 7453367388276404027404) (lf 16175161551) (lf 16175161551)) (node (lf 3482023) (lf 882790193923702810) (lf 3482023) (lf 3482023)))) (node (node (node (lf 918828891648401546) (lf 981874339165716504) (lf 129749620178982) (lf 918828891648401546)) (node (lf 1107989974287310998) (lf 7822131141761518780444) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 134154915848402) (lf 1157560357318737988) (lf 134154915848402) (lf 134154915848402)) (node (lf 136904835801273) (lf 115458787917846) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 963870386017198226) (lf 981891932425502760) (lf 135248118464554) (lf 963870386017198226)) (node (lf 9371806279240076607646) (lf 837768498280562732) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 67626341195851) (lf 675614714251886600) (lf 67626341195851) (lf 67626341195851)) (node (lf 3408153) (lf 134153572876356) (lf 3408153) (lf 3408153))) (node (node (lf 7010483411371519295630) (lf 102266796531766) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 128106595147973) (lf 9298113888429124780108) (lf 128106595147973) (lf 128106595147973)) (node (lf 1925283) (lf 9076842994153359736840) (lf 1925283) (lf 1925283)) (node (lf 3424585) (lf 1098960780235456534) (lf 3424585) (lf 3424585))) (node (node (lf 26941189349415) (lf 1144030864524427348) (lf 26941189349415) (lf 26941189349415)) (node (lf 14027448519) (lf 14093533217) (lf 14027448519) (lf 14027448519)) (node (lf 16175177961) (lf 111060204470286) (lf 16175177961) (lf 16175177961)) (node (lf 3187075) (lf 8560181047596826542106) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1597587) (lf 734172510832263184) (lf 111055640805412) (lf 1597587)) (node (lf 11879702701) (lf 5829873768000938803216) (lf 11879702701) (lf 11879702701)) (node (lf 7583965261) (lf 1157532866709061658) (lf 7583965261) (lf 7583965261)) (node (lf 139104933028083) (lf 9076491716680959082510) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 927837191354318991) (lf 981874339434151964) (lf 1044943972181000230) (lf 927837191354318991)) (node (lf 12416524441) (lf 9298077833243826683932) (lf 12416524441) (lf 12416524441)) (node (lf 135804250415255) (lf 141303082860652) (lf 135804250415255) (lf 135804250415255)) (node (lf 1153060609204256956) (lf 409636) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 155037179559963) (lf 963864889196724268) (lf 1108013059601662002) (lf 155037179559963)) (node (lf 1450145) (lf 7822320306140008218676) (lf 1450145) (lf 1450145)) (node (lf 8389369933) (lf 891787497707962376) (lf 8389369933) (lf 8389369933)) (node (lf 3490079) (lf 134156257230956) (lf 3490079) (lf 3490079))) (node (node (lf 161631296618535) (lf 119859251011674) (lf 161631296618535) (lf 161631296618535)) (node (lf 50033081294923) (lf 9372081032898448162936) (lf 50033081294923) (lf 50033081294923)) (node (lf 131957033337000) (lf 134149814779916) (lf 131957033337000) (lf 131957033337000)) (node (lf 3342675) (lf 9076689879462610255894) (lf 3342675) (lf 3342675)))) (node (node (node (lf 110512261243017) (lf 954852740864573456) (lf 1044942872669356068) (lf 110512261243017)) (node (lf 33538661834789) (lf 6715389545532692463640) (lf 33538661834789) (lf 33538661834789)) (node (lf 1728595) (lf 108856349081633) (lf 1728595) (lf 1728595)) (node (lf 1684415537855774774) (lf 1107963581577969678) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 97316510998665) (lf 954852741804097566) (lf 129749620244522) (lf 97316510998665)) (node (lf 8389107741) (lf 918836589168787486) (lf 8389107741) (lf 8389107741)) (node (lf 9076798001593970114710) (lf 639585917232857096) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1056881) (lf 15570108454) (lf 1056881) (lf 1056881))) (node (node (lf 8043618172539877081226) (lf 981880387217866798) (lf 8560199086184591867974) (lf 8043618172539877081226)) (node (lf 112163609419970) (lf 7896107283534492270646) (lf 112163609419970) (lf 112163609419970)) (node (lf 17114587355) (lf 1107960283042988040) (lf 17114587355) (lf 17114587355)) (node (lf 3506477) (lf 82465922514966) (lf 3506477) (lf 3506477))) (node (node (lf 127555698294953) (lf 1117002669690388552) (lf 127555698294953) (lf 127555698294953)) (node (lf 59928551710789) (lf 88520081571852) (lf 59928551710789) (lf 59928551710789)) (node (lf 68726792233005) (lf 76969169698828) (lf 68726792233005) (lf 68726792233005)) (node (lf 3162467) (lf 909811792090529818) (lf 3162467) (lf 3162467)))) (node (node (node (lf 3020136461) (lf 810737553325326360) (lf 1062964968028782628) (lf 3020136461)) (node (lf 30239992635415) (lf 9371846792941266337816) (lf 30239992635415) (lf 30239992635415)) (node (lf 1744981) (lf 107756703334433) (lf 1744981) (lf 1744981)) (node (lf 113643749955258445950812216) (lf 945833995261329422) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1252030385236410391) (lf 102265857007656) (lf 1044946171204288554) (lf 1252030385236410391)) (node (lf 8523341871) (lf 1135009371954053160) (lf 8523341871) (lf 8523341871)) (node (lf 14564368585) (lf 107761266884616) (lf 14564368585) (lf 14564368585)) (node (lf 3260687) (lf 13556596786) (lf 3260687) (lf 3260687))) (node (node (lf 86441664369572614550798358) (lf 954870335466537012) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 40136939708425) (lf 1117024661466447984) (lf 40136939708425) (lf 40136939708425)) (node (lf 106390194915959185433296928) (lf 7305793433487435923464) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3408193) (lf 945838390623125526) (lf 3408193) (lf 3408193))) (node (node (lf 33538124849165) (lf 1117005968225271886) (lf 33538124849165) (lf 33538124849165)) (node (lf 1062963875027697860) (lf 909805195020738574) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 17114685647) (lf 8707754992490189996044) (lf 17114685647) (lf 17114685647)) (node (lf 3277173) (lf 882790193923768346) (lf 3277173) (lf 3277173)))) (node (node (node (lf 25840603766799) (lf 1144003925751349272) (lf 107756703334438) (lf 25840603766799)) (node (lf 3825655849) (lf 9297870667660967264284) (lf 3825655849) (lf 3825655849)) (node (lf 48934106587207) (lf 1157554859894734918) (lf 48934106587207) (lf 48934106587207)) (node (lf 9445854497302006923448) (lf 10067329046) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 10330573015638421454856) (lf 1144006675268616232) (lf 1044942872669356082) (lf 10330573015638421454856)) (node (lf 499745) (lf 7527172396562072010796) (lf 499745) (lf 499745)) (node (lf 67626072629275) (lf 8559964864919107715080) (lf 67626072629275) (lf 67626072629275)) (node (lf 3522841) (lf 115462009143366) (lf 3522841) (lf 3522841))) (node (node (lf 8191210140627843072142) (lf 954863187500105782) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 119310502125705) (lf 8855419052257054507084) (lf 119310502125705) (lf 119310502125705)) (node (lf 133056612024482) (lf 1098953084057321480) (lf 133056612024482) (lf 133056612024482)) (node (lf 3195211) (lf 891795194289471510) (lf 3195211) (lf 3195211))) (node (node (lf 11142112670088899674126) (lf 1117010366271782998) (lf 11142112670088899674126) (lf 11142112670088899674126)) (node (lf 13893198023) (lf 16375513121) (lf 13893198023) (lf 13893198023)) (node (lf 16175145137) (lf 5682272792713718054926) (lf 16175145137) (lf 16175145137)) (node (lf 3309947) (lf 9076707896060143026202) (lf 3309947) (lf 3309947))))) (node (node (node (node (lf 565257) (lf 878294295977984016) (lf 8187625508) (lf 565257)) (node (lf 11879686313) (lf 6346382606463792283672) (lf 11879686313) (lf 11879686313)) (node (lf 7583965201) (lf 2550431777) (lf 7583965201) (lf 7583965201)) (node (lf 1135043461982863572) (lf 891790796242845710) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 26939175854089) (lf 774708756708950046) (lf 1107996566926999590) (lf 26939175854089)) (node (lf 104466222637210) (lf 8855401011470265925660) (lf 104466222637210) (lf 104466222637210)) (node (lf 135804116164807) (lf 5239505895649074839560) (lf 135804116164807) (lf 135804116164807)) (node (lf 69827243728991) (lf 14093533220) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 120407194837147) (lf 1116987276527599660) (lf 7453376426261984362564) (lf 120407194837147)) (node (lf 1614019) (lf 7822338320538517733428) (lf 1614019) (lf 1614019)) (node (lf 6376087639) (lf 1062924286098178056) (lf 6376087639) (lf 6376087639)) (node (lf 3227943) (lf 16375562356) (lf 3227943) (lf 3227943))) (node (node (lf 22542605918217) (lf 138550948683900) (lf 22542605918217) (lf 22542605918217)) (node (lf 1486246157188956235) (lf 1157502079175065608) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 7315742795) (lf 9076473701182937939980) (lf 7315742795) (lf 7315742795)) (node (lf 3424599) (lf 9076707893861119770646) (lf 3424599) (lf 3424599)))) (node (node (node (lf 109962438312073) (lf 1080953530431176720) (lf 909835981346619428) (lf 109962438312073)) (node (lf 11363716799950966136868) (lf 8855211858086892765208) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 185823505580115) (lf 129749620146209) (lf 185823505580115) (lf 185823505580115)) (node (lf 140204444672215) (lf 8707745986390446866446) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 7674638256168252850316) (lf 1080953531370700830) (lf 891820483057057834) (lf 7674638256168252850316)) (node (lf 16980091067) (lf 7896107270340352737310) (lf 16980091067) (lf 16980091067)) (node (lf 8120901719) (lf 7748272096877392019464) (lf 8120901719) (lf 8120901719)) (node (lf 2105585) (lf 999462) (lf 2105585) (lf 2105585))) (node (node (lf 10478164998020239958042) (lf 1135002774548742190) (lf 9076743949046417866822) (lf 10478164998020239958042)) (node (lf 47834058006599) (lf 963882482926272588) (lf 47834058006599) (lf 47834058006599)) (node (lf 14967038111) (lf 891787497708011528) (lf 14967038111) (lf 14967038111)) (node (lf 3195187) (lf 891795194289356822) (lf 3195187) (lf 3195187))) (node (node (lf 58827026571307) (lf 954875282128011340) (lf 58827026571307) (lf 58827026571307)) (node (lf 59928551661581) (lf 1157532865769537548) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104396091597) (lf 76969169731596) (lf 139104396091597) (lf 139104396091597)) (node (lf 3309923) (lf 84665751093274) (lf 3309923) (lf 3309923)))) (node (node (node (lf 95117487743115) (lf 107214867202072) (lf 127551536955428) (lf 95117487743115)) (node (lf 65424633159703) (lf 9372062965723380514840) (lf 65424633159703) (lf 65424633159703)) (node (lf 12544308438262711230546) (lf 17247977522) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 136905775554777) (lf 84672461881366) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 100615582834835) (lf 918826693899681832) (lf 111058862293034) (lf 100615582834835)) (node (lf 12819325087) (lf 8855337967672552390696) (lf 12819325087) (lf 12819325087)) (node (lf 14564270233) (lf 127552476479496) (lf 14564270233) (lf 14564270233)) (node (lf 3440913) (lf 16375513138) (lf 3440913) (lf 3440913))) (node (node (lf 105014032031895) (lf 981891933230809140) (lf 105014032031895) (lf 105014032031895)) (node (lf 57729259986953) (lf 1144050657277231224) (lf 57729259986953) (lf 57729259986953)) (node (lf 1777873) (lf 9076680864566774104072) (lf 1777873) (lf 1777873)) (node (lf 3522881) (lf 1107967979624382486) (lf 3522881) (lf 3522881))) (node (node (lf 130304812884109) (lf 981901277938794580) (lf 130304812884109) (lf 130304812884109)) (node (lf 1695823) (lf 1157554856136638478) (lf 1695823) (lf 1695823)) (node (lf 131957100495022) (lf 1062926486061547532) (lf 131957100495022) (lf 131957100495022)) (node (lf 3277175) (lf 1107970178647736346) (lf 3277175) (lf 3277175)))) (node (node (node (lf 1215997190170869775) (lf 878294296783290396) (lf 127550328553510) (lf 1215997190170869775)) (node (lf 3825639449) (lf 9371702679952213475356) (lf 3825639449) (lf 3825639449)) (node (lf 47834326425623) (lf 1157552661139882058) (lf 47834326425623) (lf 47834326425623)) (node (lf 1702429936701104218) (lf 10335174682) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 101715094462601) (lf 878300894926897196) (lf 909835981346619442) (lf 101715094462601)) (node (lf 96718788214909369626001440) (lf 7896161321232462676012) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 120410684874907) (lf 675614719083724808) (lf 120410684874907) (lf 120410684874907)) (node (lf 3293467) (lf 13288554566) (lf 3293467) (lf 3293467))) (node (node (lf 270361) (lf 981884785264377910) (lf 270361) (lf 270361)) (node (lf 128107668906181) (lf 9372081008709192351820) (lf 128107668906181) (lf 128107668906181)) (node (lf 62129453998121) (lf 8707502790911056789516) (lf 62129453998121) (lf 62129453998121)) (node (lf 3342667) (lf 1098960780235522070) (lf 3342667) (lf 3342667))) (node (node (lf 104465417232526) (lf 1117012565295038554) (lf 104465417232526) (lf 104465417232526)) (node (lf 13893197967) (lf 1319034) (lf 13893197967) (lf 13893197967)) (node (lf 16577896691) (lf 7453160223793056235534) (lf 16577896691) (lf 16577896691)) (node (lf 3441021) (lf 1044919784133427226) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 1122313) (lf 819744752043212816) (lf 115454224252964) (lf 1122313)) (node (lf 16174686377) (lf 7600761203478323494936) (lf 16174686377) (lf 16174686377)) (node (lf 14027448465) (lf 17247322148) (lf 14027448465) (lf 14027448465)) (node (lf 1135043461982617780) (lf 1098956382188896270) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 82209907429036952849072140) (lf 878300893987373086) (lf 1108013059601661990) (lf 82209907429036952849072140)) (node (lf 12617998490) (lf 837761900271173662) (lf 12617998490) (lf 12617998490)) (node (lf 122609976533143) (lf 8559919828922833928200) (lf 122609976533143) (lf 122609976533143)) (node (lf 17114783967) (lf 16509747236) (lf 17114783967) (lf 17114783967))) (node (node (lf 102815008776339) (lf 819750800632234030) (lf 7748542345840383574084) (lf 102815008776339)) (node (lf 1613893) (lf 9371900851529957670964) (lf 1613893) (lf 1613893)) (node (lf 6376054863) (lf 74770146443272) (lf 6376054863) (lf 6376054863)) (node (lf 3375401) (lf 693636808805924886) (lf 3375401) (lf 3375401))) (node (node (lf 57727649128457) (lf 927851485340483656) (lf 57727649128457) (lf 57727649128457)) (node (lf 129207314800843) (lf 74775448141832) (lf 129207314800843) (lf 129207314800843)) (node (lf 7181262891) (lf 76968632811532) (lf 7181262891) (lf 7181262891)) (node (lf 3318163) (lf 945838393307840534) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13624254603) (lf 878287699444989976) (lf 1107994367903711268) (lf 13624254603)) (node (lf 16376070325) (lf 7527082313574408159256) (lf 16376070325) (lf 16376070325)) (node (lf 133605361361107) (lf 141300532297770) (lf 133605361361107) (lf 133605361361107)) (node (lf 140204310192311) (lf 9076689875064563744782) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 14161207443) (lf 774711505823563816) (lf 1098986069003108394) (lf 14161207443)) (node (lf 12684992669) (lf 7822194198753371848744) (lf 12684992669) (lf 12684992669)) (node (lf 5973385241) (lf 9076437670186895654920) (lf 5973385241) (lf 5973385241)) (node (lf 3416479) (lf 13556596778) (lf 3416479) (lf 3416479))) (node (node (lf 87971467575436) (lf 102266662314036) (lf 1107994368172539974) (lf 87971467575436)) (node (lf 179226167328839) (lf 1080980471284629588) (lf 179226167328839) (lf 179226167328839)) (node (lf 778333) (lf 74774978314248) (lf 778333) (lf 778333)) (node (lf 3326259) (lf 1062931982679572502) (lf 3326259) (lf 3326259))) (node (node (lf 1417261) (lf 1080976071694614604) (lf 1417261) (lf 1417261)) (node (lf 130306155323595) (lf 1157559254048997388) (lf 130306155323595) (lf 130306155323595)) (node (lf 1135039063399415980) (lf 945832893065019404) (lf 1135039063399415980) (lf 1135039063399415980)) (node (lf 3285391) (lf 1062934181702844442) (lf 3285391) (lf 3285391)))) (node (node (node (lf 112711552868493) (lf 927831143637172248) (lf 3355787302) (lf 112711552868493)) (node (lf 104465954168982) (lf 837756402578735132) (lf 104465954168982) (lf 104465954168982)) (node (lf 134704470319301) (lf 945863682545041476) (lf 134704470319301) (lf 134704470319301)) (node (lf 136905775325369) (lf 10066739222) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 100615985488019) (lf 954870334661230632) (lf 127551536955434) (lf 100615985488019)) (node (lf 17114325175) (lf 7896161319033439420456) (lf 17114325175) (lf 17114325175)) (node (lf 67626206978131) (lf 5682272789415183171592) (lf 67626206978131) (lf 67626206978131)) (node (lf 3277079) (lf 111063828348996) (lf 3277079) (lf 3277079))) (node (node (lf 122608365592731) (lf 1135006073083625524) (lf 122608365592731) (lf 122608365592731)) (node (lf 99135754527527676485877768) (lf 9298140907827865796680) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1153043564894748832) (lf 8560199052099731406856) (lf 1153043564894748832) (lf 1153043564894748832)) (node (lf 3227975) (lf 909809593067323414) (lf 3227975) (lf 3227975))) (node (node (lf 1062952877965025420) (lf 1117009266760155220) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 12322848423588720590862) (lf 1056806) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 13577380161132188991568) (lf 9529802766) (lf 13577380161132188991568) (lf 13577380161132188991568)) (node (lf 3449251) (lf 9076680874462378754074) (lf 3449251) (lf 3449251)))) (node (node (node (lf 113809185431691) (lf 819744752848519196) (lf 909834881834975270) (lf 113809185431691)) (node (lf 8120639513) (lf 7896017197248293535772) (lf 8120639513) (lf 8120639513)) (node (lf 65426780905495) (lf 141300801159242) (lf 65426780905495) (lf 65426780905495)) (node (lf 68727732084845) (lf 115459056353306) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 972865490711134344) (lf 107214867365932) (lf 1107994367903711282) (lf 972865490711134344)) (node (lf 2105535) (lf 9298276000423524368428) (lf 2105535) (lf 2105535)) (node (lf 122060489179290) (lf 7305604282303086018568) (lf 122060489179290) (lf 122060489179290)) (node (lf 3440925) (lf 127557442535506) (lf 3440925) (lf 3440925))) (node (node (lf 1319065) (lf 1135007172595253302) (lf 1319065) (lf 1319065)) (node (lf 128107668906121) (lf 9298239994716249522262) (lf 128107668906121) (lf 128107668906121)) (node (lf 1621357445551554600) (lf 9395552268) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3359055) (lf 8560172038198548529174) (lf 3359055) (lf 3359055))) (node (node (lf 3288719377) (lf 1135039058432458864) (lf 3288719377) (lf 3288719377)) (node (lf 14966972559) (lf 141297310842902) (lf 14966972559) (lf 14966972559)) (node (lf 2007157) (lf 9002686725987477143566) (lf 2007157) (lf 2007157)) (node (lf 3383707) (lf 107756703236132) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 1335435) (lf 3539327) (lf 3355787300) (lf 1335435)) (node (lf 3288670225) (lf 1144050655733727352) (lf 3288670225) (lf 3288670225)) (node (lf 7583965263) (lf 1157559254720086038) (lf 7583965263) (lf 7583965263)) (node (lf 1675407239156768852) (lf 7305604285601620901902) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 783713206245908618) (lf 954852741669879836) (lf 107760327360550) (lf 783713206245908618)) (node (lf 12416622761) (lf 954865386053599260) (lf 12416622761) (lf 12416622761)) (node (lf 119311441748119) (lf 141302814425192) (lf 119311441748119) (lf 119311441748119)) (node (lf 114852675792886373586534460) (lf 10335764506) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 50029859676187) (lf 927836092177694764) (lf 1098993765584617522) (lf 50029859676187)) (node (lf 1515697) (lf 7822239241346715402292) (lf 1515697) (lf 1515697)) (node (lf 6241820749) (lf 74769609555976) (lf 6241820749) (lf 6241820749)) (node (lf 3408159) (lf 134155988795496) (lf 3408159) (lf 3408159))) (node (node (lf 3557138469) (lf 113262181245006) (lf 3557138469) (lf 3557138469)) (node (lf 8560262142083443769480) (lf 9372063002007264231514) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 136904835670185) (lf 111060070252556) (lf 136904835670185) (lf 136904835670185)) (node (lf 3227987) (lf 8560181045397803286550) (lf 3227987) (lf 3227987)))) (node (node (node (lf 92919001391241) (lf 918823943845543952) (lf 8187691044) (lf 92919001391241)) (node (lf 20535754803) (lf 6346436649659320827928) (lf 20535754803) (lf 20535754803)) (node (lf 14027399313) (lf 141303082745892) (lf 14027399313) (lf 14027399313)) (node (lf 69826975031351) (lf 1062927584633110542) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 97316511015049) (lf 900827138461597726) (lf 111055640870954) (lf 97316511015049)) (node (lf 8389107765) (lf 837769596852682782) (lf 8389107765) (lf 8389107765)) (node (lf 9076798002144061571222) (lf 639585916293333000) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1056895) (lf 13288128550) (lf 1056895) (lf 1056895))) (node (node (lf 6862900449933387776138) (lf 954858789453594670) (lf 9076843027138708570180) (lf 6862900449933387776138)) (node (lf 1459212463857270853) (lf 1116994974384062518) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 8523603999) (lf 1044909887320277000) (lf 8523603999) (lf 8523603999)) (node (lf 3260715) (lf 7748326147769501958166) (lf 3260715) (lf 3260715))) (node (node (lf 128104984289417) (lf 981894680869027912) (lf 128104984289417) (lf 128104984289417)) (node (lf 8634058124478159274122) (lf 17248124940) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 68727060930637) (lf 1062926485121433612) (lf 68727060930637) (lf 68727060930637)) (node (lf 3490145) (lf 1107967979893473302) (lf 3490145) (lf 3490145)))) (node (node (node (lf 24740957921293) (lf 774708756306296856) (lf 1107996566926999588) (lf 24740957921293)) (node (lf 31339772796951) (lf 7896026202248525037592) (lf 31339772796951) (lf 31339772796951)) (node (lf 8929188018558074372242) (lf 141303619682346) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 2039929) (lf 909805198242299918) (lf 2039929) (lf 2039929))) (node (node (lf 47830836387863) (lf 878300894658461736) (lf 1062958370958917674) (lf 47830836387863)) (node (lf 4228309023) (lf 837769597523771432) (lf 4228309023) (lf 4228309023)) (node (lf 14564384969) (lf 9127116808) (lf 14564384969) (lf 14564384969)) (node (lf 3383707) (lf 999466) (lf 3383707) (lf 3383707))) (node (node (lf 17044242358287) (lf 918841538447507508) (lf 9076897092324469669996) (lf 17044242358287)) (node (lf 1646665) (lf 1080983769819512922) (lf 1646665) (lf 1646665)) (node (lf 761889) (lf 1062924286098292744) (lf 761889) (lf 761889)) (node (lf 3506487) (lf 882787994900414486) (lf 3506487) (lf 3506487))) (node (node (lf 59926403964965) (lf 963883580894396494) (lf 59926403964965) (lf 59926403964965)) (node (lf 130306155323589) (lf 78073982910478) (lf 130306155323589) (lf 130306155323589)) (node (lf 17114734799) (lf 7748515293456293724172) (lf 17114734799) (lf 17114734799)) (node (lf 3506545) (lf 909811792090578970) (lf 3506545) (lf 3506545)))) (node (node (node (lf 918828892453707914) (lf 1080953530968047640) (lf 134148203560998) (lf 918828892453707914)) (node (lf 135252682399894) (lf 7895918118056491204636) (lf 135252682399894) (lf 135252682399894)) (node (lf 134154714497220) (lf 141300398506052) (lf 134154714497220) (lf 134154714497220)) (node (lf 9445854497302812360920) (lf 129752439291926) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 963870386419851410) (lf 1080956280485314600) (lf 891820483057057842) (lf 963870386419851410)) (node (lf 516153) (lf 7822239236948668891180) (lf 516153) (lf 516153)) (node (lf 67626072694859) (lf 7231799291609604079624) (lf 67626072694859) (lf 67626072694859)) (node (lf 3424537) (lf 135253084520516) (lf 3424537) (lf 3424537))) (node (node (lf 8191075032088930599054) (lf 900819991971561526) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 110514274869385) (lf 9371900864724097204300) (lf 110514274869385) (lf 110514274869385)) (node (lf 1990851) (lf 1044909888528777224) (lf 1990851) (lf 1990851)) (node (lf 3457353) (lf 1107967979624415254) (lf 3457353) (lf 3457353))) (node (node (lf 26941189316623) (lf 981902377450422358) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912858267791) (lf 17248698450) (lf 114912858267791) (lf 114912858267791)) (node (lf 16175177937) (lf 115458251046926) (lf 16175177937) (lf 16175177937)) (node (lf 3219847) (lf 8707755000186771390490) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 106663500726410) (lf 734173610343907344) (lf 127550328487972) (lf 106663500726410)) (node (lf 11879702697) (lf 837756401773428752) (lf 11879702697) (lf 11879702697)) (node (lf 5436448785) (lf 891797393312587802) (lf 5436448785) (lf 5436448785)) (node (lf 139104933028053) (lf 693632416128122894) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 927837191354310794) (lf 1116982328255512604) (lf 1107994367903711270) (lf 927837191354310794)) (node (lf 16711622825) (lf 9371864809538799108124) (lf 16711622825) (lf 16711622825)) (node (lf 122609976631495) (lf 1157560360539963508) (lf 122609976631495) (lf 122609976631495)) (node (lf 140754468896956) (lf 13153894436) (lf 140754468896956) (lf 140754468896956))) (node (node (lf 87421711769747) (lf 963877534184423468) (lf 1108015258624950322) (lf 87421711769747)) (node (lf 2105521) (lf 7896107282434980642868) (lf 2105521) (lf 2105521)) (node (lf 6241755165) (lf 909801896485879816) (lf 6241755165) (lf 6241755165)) (node (lf 3522847) (lf 135255768875116) (lf 3522847) (lf 3522847))) (node (node (lf 161631833489447) (lf 119859855179866) (lf 161631833489447) (lf 161631833489447)) (node (lf 58829979639883) (lf 141300398063649) (lf 58829979639883) (lf 58829979639883)) (node (lf 136355079848104) (lf 135249326424076) (lf 136355079848104) (lf 136355079848104)) (node (lf 3391829) (lf 7748542320551616135190) (lf 3391829) (lf 3391829)))) (node (node (node (lf 92369178460297) (lf 954870333050617872) (lf 1062957271447273508) (lf 92369178460297)) (node (lf 64325524299827) (lf 7379472332187444281368) (lf 64325524299827) (lf 64325524299827)) (node (lf 50033618231379) (lf 111055640772641) (lf 50033618231379) (lf 50033618231379)) (node (lf 140204444672243) (lf 7305793436785970806798) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 114908697043081) (lf 954870333990141982) (lf 134148203626538) (lf 114908697043081)) (node (lf 12685107381) (lf 954865386187816990) (lf 12685107381) (lf 12685107381)) (node (lf 1777753) (lf 7231763262812585050120) (lf 1777753) (lf 1777753)) (node (lf 2105599) (lf 15838576678) (lf 2105599) (lf 2105599))) (node (node (lf 1286173) (lf 981891932828155950) (lf 8707773038774536716358) (lf 1286173)) (node (lf 116561655931074) (lf 9371846809433940754486) (lf 116561655931074) (lf 116561655931074)) (node (lf 14967070879) (lf 74774978281480) (lf 14967070879) (lf 14967070879)) (node (lf 3359023) (lf 82466190950422) (lf 3359023) (lf 3359023))) (node (node (lf 127555161366664) (lf 1135017068199903304) (lf 127555161366664) (lf 127555161366664)) (node (lf 42336231399437) (lf 141296639705100) (lf 42336231399437) (lf 42336231399437)) (node (lf 13429788191944845393964) (lf 891789696731234316) (lf 13429788191944845393964) (lf 13429788191944845393964)) (node (lf 3195235) (lf 945840589646364698) (lf 3195235) (lf 3195235)))) (node (node (node (lf 5167751181) (lf 878300893584719896) (lf 1108000964973576228) (lf 5167751181)) (node (lf 65424633258023) (lf 7896161310237346398232) (lf 65424633258023) (lf 65424633258023)) (node (lf 51132995625029) (lf 107760797122610) (lf 51132995625029) (lf 51132995625029)) (node (lf 113643749955258445145505848) (lf 9076842997451894620174) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1252047979033067543) (lf 107214867333160) (lf 1062960569982205994) (lf 1252047979033067543)) (node (lf 8523341855) (lf 1144016571208810536) (lf 8523341855) (lf 8523341855)) (node (lf 16711885013) (lf 108860778528776) (lf 16711885013) (lf 16711885013)) (node (lf 3293455) (lf 14093533234) (lf 3293455) (lf 3293455))) (node (node (lf 86441664369572614550798350) (lf 963869287243235380) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 44535120453641) (lf 1135039059975962736) (lf 44535120453641) (lf 44535120453641)) (node (lf 1827033) (lf 7748515291257270468616) (lf 1827033) (lf 1827033)) (node (lf 3440961) (lf 1044917583901671446) (lf 3440961) (lf 3440961))) (node (node (lf 59926403915789) (lf 1135020366734786638) (lf 59926403915789) (lf 59926403915789)) (node (lf 936861435992506508) (lf 1157536164438687758) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 17114456239) (lf 891789700221157388) (lf 17114456239) (lf 17114456239)) (node (lf 3309941) (lf 891797393312727066) (lf 3309941) (lf 3309941)))) (node (node (node (lf 43432789811215) (lf 734173611149213724) (lf 108856349179942) (lf 43432789811215)) (node (lf 3825655833) (lf 9371657643955939688476) (lf 3825655833) (lf 3825655833)) (node (lf 52232641470535) (lf 1157559257941311558) (lf 52232641470535) (lf 52232641470535)) (node (lf 9445854496202495295672) (lf 10335059994) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 10330573028833030774806) (lf 783720904101576748) (lf 1098986069003108402) (lf 10330573028833030774806)) (node (lf 466993) (lf 9371846803936382615596) (lf 466993) (lf 466993)) (node (lf 122610245066955) (lf 8707538817509052563464) (lf 122610245066955) (lf 122610245066955)) (node (lf 3195163) (lf 129755660517446) (lf 3195163) (lf 3195163))) (node (node (lf 1318945) (lf 954870335600754742) (lf 1318945) (lf 1318945)) (node (lf 128106595147913) (lf 9150666036628746534988) (lf 128106595147913) (lf 128106595147913)) (node (lf 1908841) (lf 1107960283312078856) (lf 1908841) (lf 1908841)) (node (lf 3244363) (lf 909809593067388950) (lf 3244363) (lf 3244363))) (node (node (lf 11142112670088899641358) (lf 1135024764781297750) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 113813078204559) (lf 17248977012) (lf 113813078204559) (lf 113813078204559)) (node (lf 16174948529) (lf 675618012249899022) (lf 16174948529) (lf 16174948529)) (node (lf 3342715) (lf 909811795312066586) (lf 3342715) (lf 3342715))))) (node (node (node (node (lf 303117) (lf 774708755769425936) (lf 107756703334436) (lf 303117)) (node (lf 11879686289) (lf 837755302798655512) (lf 11879686289) (lf 11879686289)) (node (lf 14027448525) (lf 10804838436) (lf 14027448525) (lf 14027448525)) (node (lf 1135043461982863540) (lf 909805195020763150) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 44531361882121) (lf 878296495940796446) (lf 111058862293030) (lf 44531361882121)) (node (lf 12752224443) (lf 8855419025868775440412) (lf 12752224443) (lf 12752224443)) (node (lf 118211661586583) (lf 76974940848136) (lf 118211661586583) (lf 118211661586583)) (node (lf 69827243728959) (lf 15570108452) (lf 69827243728959) (lf 69827243728959))) (node (node (lf 102814874558611) (lf 1135001675037114412) (lf 7748524331441874059332) (lf 102814874558611)) (node (lf 1630403) (lf 7896125296833490157620) (lf 1630403) (lf 1630403)) (node (lf 6376087631) (lf 1107960283042971656) (lf 6376087631) (lf 6376087631)) (node (lf 3260711) (lf 16509780086) (lf 3260711) (lf 3260711))) (node (node (lf 57727112241189) (lf 139650460311678) (lf 57727112241189) (lf 57727112241189)) (node (lf 1486246157188972619) (lf 10805641224) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 7315742763) (lf 693631310845132812) (lf 7315742763) (lf 7315742763)) (node (lf 3473751) (lf 909809596288811030) (lf 3473751) (lf 3473751)))) (node (node (node (lf 900812294652559497) (lf 1116982327450206224) (lf 945864778902454308) (lf 900812294652559497)) (node (lf 12617973941) (lf 9371720692151699734552) (lf 12617973941) (lf 12617973941)) (node (lf 185823505596499) (lf 141303619682342) (lf 185823505596499) (lf 185823505596499)) (node (lf 140204444672183) (lf 9076680867865308987406) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 7674638256168252850312) (lf 1116982328389730334) (lf 909834881834975274) (lf 7674638256168252850312)) (node (lf 12685058221) (lf 8855419026968287068190) (lf 12685058221) (lf 12685058221)) (node (lf 5973401625) (lf 8559928836122088685576) (lf 5973401625) (lf 5973401625)) (node (lf 3219847) (lf 409642) (lf 3219847) (lf 3219847))) (node (node (lf 85837127663781805736280076) (lf 1144009973803499566) (lf 945864781586907206) (lf 85837127663781805736280076)) (node (lf 1468220762757857351) (lf 1117004870257147980) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 17114587343) (lf 909801896485928968) (lf 17114587343) (lf 17114587343)) (node (lf 3227955) (lf 909809593067274262) (lf 3227955) (lf 3227955))) (node (node (lf 1342130966160048171) (lf 954875284275494988) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 100344237589254090412032012) (lf 1157533965281181708) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 139104396091565) (lf 882782497342308364) (lf 139104396091565) (lf 139104396091565)) (node (lf 3342691) (lf 882790193923670042) (lf 3342691) (lf 3342691)))) (node (node (node (lf 112709673787531) (lf 900809545872900120) (lf 129750560243748) (lf 112709673787531)) (node (lf 93696104730989123407757334) (lf 6198817663272125448220) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12544308438262711230532) (lf 891820483057057825) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 136905775554745) (lf 10066624534) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 100615985504407) (lf 918841537642201128) (lf 1098993765584617514) (lf 100615985504407)) (node (lf 17114325179) (lf 9298059825442386935848) (lf 17114325179) (lf 17114325179)) (node (lf 16711884953) (lf 134149546344456) (lf 16711884953) (lf 16711884953)) (node (lf 3457297) (lf 16509747250) (lf 3457297) (lf 3457297))) (node (node (lf 122606218076311) (lf 1080962877555081268) (lf 122606218076311) (lf 122606218076311)) (node (lf 57730333745221) (lf 8855355999663247949896) (lf 57730333745221) (lf 57730333745221)) (node (lf 2105561) (lf 882780301943144456) (lf 2105561) (lf 2105561)) (node (lf 3547567) (lf 82471559675926) (lf 3547567) (lf 3547567))) (node (node (lf 103365905588364) (lf 981901280086278228) (lf 103365905588364) (lf 103365905588364)) (node (lf 52232104534087) (lf 1157559254183215118) (lf 52232104534087) (lf 52232104534087)) (node (lf 139654084542638) (lf 9076897039547911536652) (lf 139654084542638) (lf 139654084542638)) (node (lf 3375481) (lf 84670583029786) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1216014782356914191) (lf 774708756574732316) (lf 129749620244518) (lf 1216014782356914191)) (node (lf 8120639541) (lf 7379508363183486566428) (lf 8120639541) (lf 8120639541)) (node (lf 65426781003799) (lf 1157554860163170378) (lf 65426781003799) (lf 65426781003799)) (node (lf 1702428837122228314) (lf 107762474844186) (lf 1702428837122228314) (lf 1702428837122228314))) (node (node (lf 119307280507017) (lf 819749701120606252) (lf 945864778902454322) (lf 119307280507017)) (node (lf 1564861) (lf 9371900847131911159852) (lf 1564861) (lf 1564861)) (node (lf 122060489244874) (lf 693629111956094984) (lf 122060489244874) (lf 122060489244874)) (node (lf 3326235) (lf 115462277578826) (lf 3326235) (lf 3326235))) (node (node (lf 270353) (lf 981891933365026870) (lf 270353) (lf 270353)) (node (lf 119310502109321) (lf 9372026966613175435342) (lf 119310502109321) (lf 119310502109321)) (node (lf 66527500509225) (lf 82472767504396) (lf 66527500509225) (lf 66527500509225)) (node (lf 3391821) (lf 1107967979624480790) (lf 3391821) (lf 3391821))) (node (node (lf 1450033) (lf 1144034163059310682) (lf 1450033) (lf 1450033)) (node (lf 14966972615) (lf 2105466) (lf 14966972615) (lf 14966972615)) (node (lf 16443662547) (lf 7748308128972945932302) (lf 16443662547) (lf 16443662547)) (node (lf 3473789) (lf 1062934182642941978) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 22541666230281) (lf 102265521307664) (lf 127550328553508) (lf 22541666230281)) (node (lf 16174686353) (lf 7895909108658213191704) (lf 16174686353) (lf 16174686353)) (node (lf 14027432137) (lf 141300398063652) (lf 14027432137) (lf 14027432137)) (node (lf 2023543) (lf 1107963581577854990) (lf 2023543) (lf 2023543))) (node (node (lf 82209907429036952849072136) (lf 819744752982736926) (lf 1108019656671526950) (lf 82209907429036952849072136)) (node (lf 12752216218) (lf 837764099294461982) (lf 12752216218) (lf 12752216218)) (node (lf 135804653068439) (lf 8707493781512778776584) (lf 135804653068439) (lf 135804653068439)) (node (lf 17114783935) (lf 999460) (lf 17114783935) (lf 17114783935))) (node (node (lf 120407194820755) (lf 102266259660846) (lf 909834885056249924) (lf 120407194820755)) (node (lf 46734412161093) (lf 9372026952319524274228) (lf 46734412161093) (lf 46734412161093)) (node (lf 8523604055) (lf 882780298319020040) (lf 8523604055) (lf 8523604055)) (node (lf 3424553) (lf 693636809342795798) (lf 3424553) (lf 3424553))) (node (node (lf 89462576903014139050622984) (lf 954873083104755784) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 8634058124478226456770) (lf 1157532865501102088) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1941739) (lf 76969169682444) (lf 1941739) (lf 1941739)) (node (lf 3375457) (lf 9076843001849941131286) (lf 3375457) (lf 3375457)))) (node (node (node (lf 10403045515) (lf 734173610880778264) (lf 108859839004708) (lf 10403045515)) (node (lf 16376103093) (lf 7822230218754297856024) (lf 16376103093) (lf 16376103093)) (node (lf 120410819158163) (lf 141300800765994) (lf 120410819158163) (lf 120410819158163)) (node (lf 1144050661371822294) (lf 891790799732785166) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 14161240211) (lf 878296496611885096) (lf 1107993268392067114) (lf 14161240211)) (node (lf 16980091053) (lf 7895981175048344272936) (lf 16980091053) (lf 16980091053)) (node (lf 8120901705) (lf 639585922064695304) (lf 8120901705) (lf 8120901705)) (node (lf 3449251) (lf 14093533226) (lf 3449251) (lf 3449251))) (node (node (lf 103364831715482) (lf 107214867431476) (lf 9076743951245441122378) (lf 103364831715482)) (node (lf 963883583378350274) (lf 981902378993926230) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 778329) (lf 882780298319118344) (lf 778329) (lf 778329)) (node (lf 3391797) (lf 1107967979624366102) (lf 3391797) (lf 3391797))) (node (node (lf 26941055131685) (lf 1117004868713644108) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912724082829) (lf 141296640409612) (lf 114912724082829) (lf 114912724082829)) (node (lf 1080994218401956012) (lf 1062926485121482764) (lf 1080994218401956012) (lf 1080994218401956012)) (node (lf 3375473) (lf 1107970178647638042) (lf 3375473) (lf 3375473)))) (node (node (node (lf 112711552966797) (lf 954852741401444376) (lf 107756703268902) (lf 112711552966797)) (node (lf 135252682408119) (lf 7379409283991684235292) (lf 135252682408119) (lf 135252682408119)) (node (lf 134704738771141) (lf 1157554859760517188) (lf 134704738771141) (lf 134704738771141)) (node (lf 136905641238745) (lf 107762206408726) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 118209782210711) (lf 963862690173468712) (lf 1108015258624950314) (lf 118209782210711)) (node (lf 12819226783) (lf 9371900844932887904296) (lf 12819226783) (lf 12819226783)) (node (lf 67626206978123) (lf 675614713312362504) (lf 67626206978123) (lf 67626206978123)) (node (lf 3293463) (lf 115461874925636) (lf 3293463) (lf 3293463))) (node (node (lf 105014031999119) (lf 1135014320561684532) (lf 105014031999119) (lf 105014031999119)) (node (lf 99135754527527676485861384) (lf 9298239987019668127816) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 2900074) (lf 8707773004689676255240) (lf 2900074) (lf 2900074)) (node (lf 3293511) (lf 945838390623158294) (lf 3293511) (lf 3293511))) (node (node (lf 129754989961356) (lf 1117009268907638868) (lf 129754989961356) (lf 129754989961356)) (node (lf 114912858300615) (lf 344097) (lf 114912858300615) (lf 114912858300615)) (node (lf 13577380161132188794928) (lf 9529868302) (lf 13577380161132188794928) (lf 13577380161132188794928)) (node (lf 3473785) (lf 882790197547794458) (lf 3473785) (lf 3473785)))) (node (node (node (lf 96217938927759) (lf 102265521405980) (lf 945863679390810150) (lf 96217938927759)) (node (lf 12416639157) (lf 9371756723147742019612) (lf 12416639157) (lf 12416639157)) (node (lf 103367511432038939215151126) (lf 1157554860700041298) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 68727732084797) (lf 127553684439066) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 972878685320454294) (lf 900814494413422636) (lf 108859839004722) (lf 972878685320454294)) (node (lf 1548473) (lf 9372062976718496792620) (lf 1548473) (lf 1548473)) (node (lf 120410617757850) (lf 8559982879317617229832) (lf 120410617757850) (lf 120410617757850)) (node (lf 3473693) (lf 129756465823826) (lf 3473693) (lf 3473693))) (node (node (lf 1319057) (lf 1144014371850010678) (lf 1319057) (lf 1319057)) (node (lf 8560262142083443769540) (lf 9372026971011221946454) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1621361843598065704) (lf 9395585036) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3408207) (lf 9076680872263355498518) (lf 3408207) (lf 3408207))) (node (node (lf 7583703087) (lf 1144046257687216240) (lf 7583703087) (lf 7583703087)) (node (lf 8191291231262545068174) (lf 882787998994300950) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 68727597867093) (lf 9076473702282449567758) (lf 68727597867093) (lf 68727597867093)) (node (lf 3408255) (lf 108856349081636) (lf 3408255) (lf 3408255)))))) (node (node (node (node (node (lf 1597579) (lf 734170311808974864) (lf 107756703268900) (lf 1597579)) (node (lf 7583703081) (lf 5756068777307456864272) (lf 7583703081) (lf 7583703081)) (node (lf 5436465169) (lf 1107967980363235350) (lf 5436465169) (lf 5436465169)) (node (lf 1675407239156768820) (lf 7453178238191565750286) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 927828394321764490) (lf 954870333855924252) (lf 909835981346619430) (lf 927828394321764490)) (node (lf 12416622745) (lf 1144016570403504156) (lf 12416622745) (lf 12416622745)) (node (lf 135804250415303) (lf 1157559260491448428) (lf 135804250415303) (lf 135804250415303)) (node (lf 139104664527037) (lf 311332) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 155033153011739) (lf 954857689941966892) (lf 1108000964973576242) (lf 155033153011739)) (node (lf 1515681) (lf 7896026217641687826484) (lf 1515681) (lf 1515681)) (node (lf 8389369941) (lf 74770146426888) (lf 8389369941) (lf 8389369941)) (node (lf 3440927) (lf 135255500439656) (lf 3440927) (lf 3440927))) (node (node (lf 1315079681447624741) (lf 116560716128340) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 8560262142083443753096) (lf 9372063014101892137072) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 136355549880520) (lf 115458116829196) (lf 136355549880520) (lf 136355549880520)) (node (lf 3277139) (lf 8707754997987748134934) (lf 3277139) (lf 3277139)))) (node (node (node (lf 110511187435657) (lf 918841536031588368) (lf 891820483057057828) (lf 110511187435657)) (node (lf 1482805) (lf 6715371531134182948888) (lf 1482805) (lf 1482805)) (node (lf 16174948497) (lf 10804871206) (lf 16174948497) (lf 16174948497)) (node (lf 1684415537923154006) (lf 945833992576712718) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 114908697059465) (lf 918823944785068062) (lf 115454224252970) (lf 114908697059465)) (node (lf 4094009373) (lf 7379517371482252951582) (lf 4094009373) (lf 4094009373)) (node (lf 9076770979996205891734) (lf 639585916427550728) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1056893) (lf 13556596774) (lf 1056893) (lf 1056893))) (node (node (lf 8043492070650799079562) (lf 954870335063883822) (lf 1107993268660912196) (lf 8043492070650799079562)) (node (lf 117111747322053) (lf 1135009372893577270) (lf 117111747322053) (lf 117111747322053)) (node (lf 14967070935) (lf 1062924286098194440) (lf 14967070935) (lf 14967070935)) (node (lf 3309867) (lf 9076491721079005593622) (lf 3309867) (lf 3309867))) (node (node (lf 128105521160329) (lf 981894683016511560) (lf 128105521160329) (lf 128105521160329)) (node (lf 1679437) (lf 675616918576742412) (lf 1679437) (lf 1679437)) (node (lf 68727060930605) (lf 76974001520652) (lf 68727060930605) (lf 68727060930605)) (node (lf 3514795) (lf 84665214205978) (lf 3514795) (lf 3514795)))) (node (node (node (lf 42333143965709) (lf 878296495538143256) (lf 111058862293028) (lf 42333143965709)) (node (lf 34638307680295) (lf 918836588766134296) (lf 34638307680295) (lf 34638307680295)) (node (lf 8929206032956583854226) (lf 141303753916458) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 66528440393833) (lf 9002956941965119864846) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 47832447000599) (lf 819747502097350696) (lf 108859839004714) (lf 47832447000599)) (node (lf 8523341879) (lf 963872586113663016) (lf 8523341879) (lf 8523341879)) (node (lf 16711885015) (lf 9127149576) (lf 16711885015) (lf 16711885015)) (node (lf 3211535) (lf 13153894450) (lf 3211535) (lf 3211535))) (node (node (lf 86440483642843358226989070) (lf 927840490224205876) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 48933166964805) (lf 1117012566838542426) (lf 48933166964805) (lf 48933166964805)) (node (lf 729121) (lf 1107960283043086344) (lf 729121) (lf 729121)) (node (lf 3350935) (lf 891795194289373206) (lf 3350935) (lf 3350935))) (node (node (lf 59926403964941) (lf 981897979403911246) (lf 59926403964941) (lf 59926403964941)) (node (lf 114912724033677) (lf 882783596853862414) (lf 114912724033677) (lf 114912724033677)) (node (lf 17114734767) (lf 8707745985290935238668) (lf 17114734767) (lf 17114734767)) (node (lf 3539313) (lf 945840589646413850) (lf 3539313) (lf 3539313)))) (node (node (node (lf 918828892453732493) (lf 1116982327987077144) (lf 135247849406502) (lf 918828892453732493)) (node (lf 1515577) (lf 8855148809891132719132) (lf 1515577) (lf 1515577)) (node (lf 134154915848388) (lf 909835981346619425) (lf 134154915848388) (lf 134154915848388)) (node (lf 9445854497302812360888) (lf 134150485868566) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1253401) (lf 1116985077504344104) (lf 909834881834975282) (lf 1253401)) (node (lf 516145) (lf 8855256905078282829868) (lf 516145) (lf 516145)) (node (lf 50033349713947) (lf 7305586267904576503816) (lf 50033349713947) (lf 50033349713947)) (node (lf 3473689) (lf 13154336836) (lf 3473689) (lf 3473689))) (node (node (lf 8191210140627843104918) (lf 918834390481076278) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 128107132035271) (lf 8855401037858544992332) (lf 128107132035271) (lf 128107132035271)) (node (lf 1990819) (lf 1062924287038291976) (lf 1990819) (lf 1990819)) (node (lf 3490121) (lf 82471559708694) (lf 3490121) (lf 3490121))) (node (node (lf 34637770743847) (lf 981902379597906006) (lf 34637770743847) (lf 34637770743847)) (node (lf 14027448463) (lf 17248878696) (lf 14027448463) (lf 14027448463)) (node (lf 16175177905) (lf 134149948997646) (lf 16175177905) (lf 16175177905)) (node (lf 3244411) (lf 9076689881661633511450) (lf 3244411) (lf 3244411))))) (node (node (node (node (lf 106505) (lf 878288798419763216) (lf 129749620178980) (lf 106505)) (node (lf 11879702673) (lf 9372026932528314974224) (lf 11879702673) (lf 11879702673)) (node (lf 7583965257) (lf 909811792090505242) (lf 7583965257) (lf 7583965257)) (node (lf 139104933028021) (lf 78067876003854) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1187857) (lf 1144003926019784732) (lf 108859839004710) (lf 1187857)) (node (lf 16711622809) (lf 7896161312436369653788) (lf 16711622809) (lf 16711622809)) (node (lf 135804653068499) (lf 141303619731572) (lf 135804653068499) (lf 135804653068499)) (node (lf 140754468831420) (lf 13288128548) (lf 140754468831420) (lf 140754468831420))) (node (node (lf 87421711769739) (lf 981891932693938220) (lf 1108019656671526962) (lf 87421711769739)) (node (lf 2105505) (lf 8855337974269622157364) (lf 2105505) (lf 2105505)) (node (lf 8389369885) (lf 945830694041714696) (lf 8389369885) (lf 8389369885)) (node (lf 3326245) (lf 15838691436) (lf 3326245) (lf 3326245))) (node (node (lf 161631833538599) (lf 131953878917232) (lf 161631833538599) (lf 161631833538599)) (node (lf 12175328519692063703115) (lf 141300800765985) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 1925227) (lf 9396240396) (lf 1925227) (lf 1925227)) (node (lf 3539285) (lf 8707773012386257649686) (lf 3539285) (lf 3539285)))) (node (node (node (lf 109961364504713) (lf 963859940119330832) (lf 1107993268392067108) (lf 109961364504713)) (node (lf 64324987412517) (lf 7527046284777389129752) (lf 64324987412517) (lf 64324987412517)) (node (lf 1522266157846528083) (lf 141300800765990) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 136905775538391) (lf 7453367389375915655182) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 114910844559497) (lf 963859941058854942) (lf 135247849472042) (lf 114910844559497)) (node (lf 12685107373) (lf 981886983952089118) (lf 12685107373) (lf 12685107373)) (node (lf 5973401685) (lf 7305550239107557474312) (lf 5973401685) (lf 5973401685)) (node (lf 2105597) (lf 16375513126) (lf 2105597) (lf 2105597))) (node (node (lf 10478020867438799962124) (lf 1080959579020197934) (lf 9076707920249398837318) (lf 10478020867438799962124)) (node (lf 116561924366530) (lf 7822338321638029361206) (lf 116561924366530) (lf 116561924366530)) (node (lf 14967038159) (lf 74770146476040) (lf 14967038159) (lf 14967038159)) (node (lf 3457327) (lf 82466727821334) (lf 3457327) (lf 3457327))) (node (node (lf 127555698237576) (lf 1144024267454660680) (lf 127555698237576) (lf 127555698237576)) (node (lf 59929625469003) (lf 141296639754252) (lf 59929625469003) (lf 59929625469003)) (node (lf 139104396091627) (lf 1062926485121449996) (lf 139104396091627) (lf 139104396091627)) (node (lf 3228003) (lf 84670582915098) (lf 3228003) (lf 3228003)))) (node (node (node (lf 42334217805837) (lf 819744752580083736) (lf 115456908869668) (lf 42334217805837)) (node (lf 65424633258007) (lf 9371900836136794882072) (lf 65424633258007) (lf 65424633258007)) (node (lf 64327135158341) (lf 111055640870945) (lf 64327135158341) (lf 64327135158341)) (node (lf 113643749955257345633878072) (lf 9076897040647423164430) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 10256777044239291973655) (lf 900812295390167080) (lf 1098989367538040874) (lf 10256777044239291973655)) (node (lf 12819325111) (lf 7822320299542938452008) (lf 12819325111) (lf 12819325111)) (node (lf 14564368537) (lf 111059801817096) (lf 14564368537) (lf 14564368537)) (node (lf 3375377) (lf 15570108466) (lf 3375377) (lf 3375377))) (node (node (lf 86441664369572614550765582) (lf 963877534721294388) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 57730333745223) (lf 1144046259230720112) (lf 57730333745223) (lf 57730333745223)) (node (lf 1827025) (lf 8560172030501967134728) (lf 1827025) (lf 1827025)) (node (lf 3473729) (lf 1062931982679588886) (lf 3473729) (lf 3473729))) (node (node (lf 90673421238059478307602444) (lf 1144027565989544014) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1062963875027697804) (lf 1044913185855119374) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 139654084772046) (lf 8707773006888699510796) (lf 139654084772046) (lf 139654084772046)) (node (lf 3211639) (lf 909811792090644506) (lf 3211639) (lf 3211639)))) (node (node (node (lf 43433863553039) (lf 878288799225069596) (lf 111055640870950) (lf 43433863553039)) (node (lf 8120639543) (lf 7379454319987958022172) (lf 8120639543) (lf 8120639543)) (node (lf 65427317907539) (lf 141300532723782) (lf 65427317907539) (lf 65427317907539)) (node (lf 69827377979483) (lf 10335076378) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 84628054252200188107210760) (lf 878297596391964716) (lf 1107993268392067122) (lf 84628054252200188107210760)) (node (lf 466977) (lf 9298077842039919706156) (lf 466977) (lf 466977)) (node (lf 122610245066907) (lf 9002686722688942260232) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244315) (lf 134153707094086) (lf 3244315) (lf 3244315))) (node (node (lf 270367) (lf 963870386754863158) (lf 270367) (lf 270367)) (node (lf 128107132035269) (lf 9372026965513663807564) (lf 128107132035269) (lf 128107132035269)) (node (lf 66528037642313) (lf 639588115316588556) (lf 66528037642313) (lf 66528037642313)) (node (lf 3260747) (lf 945838390623223830) (lf 3260747) (lf 3260747))) (node (node (lf 11879702671) (lf 1144031964036055126) (lf 11879702671) (lf 11879702671)) (node (lf 14966972619) (lf 16509747233) (lf 14966972619) (lf 14966972619)) (node (lf 132506789224625) (lf 675618012786769934) (lf 132506789224625) (lf 132506789224625)) (node (lf 3391869) (lf 9076743924857162055706) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 565261) (lf 783715955024183312) (lf 108856349179940) (lf 565261)) (node (lf 16174686381) (lf 7379400274593406222360) (lf 16174686381) (lf 16174686381)) (node (lf 14027448521) (lf 8657354788) (lf 14027448521) (lf 14027448521)) (node (lf 1117027414004367540) (lf 1044913185855143950) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 82208726765350394861289480) (lf 783715955963707422) (lf 1108000964973576230) (lf 82208726765350394861289480)) (node (lf 104466222637210) (lf 9372026939125384740892) (lf 104466222637210) (lf 104466222637210)) (node (lf 135804116164759) (lf 630578717038575624) (lf 135804116164759) (lf 135804116164759)) (node (lf 14093889002893577273406) (lf 15838576676) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 102814874558603) (lf 1144008874291871788) (lf 8560181070686570725444) (lf 102814874558603)) (node (lf 1663171) (lf 9371864822732938641460) (lf 1663171) (lf 1663171)) (node (lf 8523604059) (lf 74774978265096) (lf 8523604059) (lf 8523604059)) (node (lf 3309863) (lf 693636808403271702) (lf 3309863) (lf 3309863))) (node (node (lf 57727112241161) (lf 918844286085726280) (lf 57727112241161) (lf 57727112241161)) (node (lf 120410416455883) (lf 1157507576733286408) (lf 120410416455883) (lf 120410416455883)) (node (lf 8255266891) (lf 9076491715581447454732) (lf 8255266891) (lf 8255266891)) (node (lf 3490135) (lf 8707809041183276679190) (lf 3490135) (lf 3490135)))) (node (node (node (lf 9597722763) (lf 1144003925214478352) (lf 1044943972181000228) (lf 9597722763)) (node (lf 134153036562613) (lf 6715425574329711493144) (lf 134153036562613) (lf 134153036562613)) (node (lf 120410953392339) (lf 17247387690) (lf 120410953392339) (lf 120410953392339)) (node (lf 136905775308983) (lf 7453376396575170412558) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 7674638256168252833928) (lf 1134996726899245086) (lf 945863679390810154) (lf 7674638256168252833928)) (node (lf 12685058205) (lf 9372026940224896368670) (lf 12685058205) (lf 12685058205)) (node (lf 5973385289) (lf 8707502788712033533960) (lf 5973385289) (lf 5973385289)) (node (lf 3252619) (lf 13153894442) (lf 3252619) (lf 3252619))) (node (node (lf 10478164998020239958028) (lf 819754099167117364) (lf 9076843028238220197958) (lf 10478164998020239958028)) (node (lf 179225630408775) (lf 1144026468021420108) (lf 179225630408775) (lf 179225630408775)) (node (lf 14966972575) (lf 1044909887320309768) (lf 14966972575) (lf 14966972575)) (node (lf 3277107) (lf 945838390623109142) (lf 3277107) (lf 3277107))) (node (node (lf 163834346438699) (lf 963882481382768716) (lf 163834346438699) (lf 163834346438699)) (node (lf 100344827939109294114897932) (lf 1157540562351046668) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 139104127393965) (lf 891789696731267084) (lf 139104127393965) (lf 139104127393965)) (node (lf 3211625) (lf 909811792090546202) (lf 3211625) (lf 3211625)))) (node (node (node (lf 95118293082253) (lf 900827138058944536) (lf 1108019656671526948) (lf 95118293082253)) (node (lf 135802102669463) (lf 6346391615862070296604) (lf 135802102669463) (lf 135802102669463)) (node (lf 119311307530437) (lf 891820487016497220) (lf 119311307530437) (lf 119311307530437)) (node (lf 136905775456473) (lf 10066640918) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 118208171548823) (lf 927833893154439208) (lf 115456908869674) (lf 118208171548823)) (node (lf 12819292335) (lf 9371846801737359360040) (lf 12819292335) (lf 12819292335)) (node (lf 9150562459341049888920) (lf 135249057988616) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 3490065) (lf 999474) (lf 3490065) (lf 3490065))) (node (node (lf 105014032031887) (lf 1116991674574110772) (lf 105014032031887) (lf 105014032031887)) (node (lf 57729259970569) (lf 9298077857433082495048) (lf 57729259970569) (lf 57729259970569)) (node (lf 1777825) (lf 8560181037701221892104) (lf 1777825) (lf 1777825)) (node (lf 3178821) (lf 82466727870486) (lf 3178821) (lf 3178821))) (node (node (lf 129754989985965) (lf 1080980469741125716) (lf 129754989985965) (lf 129754989985965)) (node (lf 43435743043599) (lf 294945) (lf 43435743043599) (lf 43435743043599)) (node (lf 139653681889454) (lf 9529753614) (lf 139653681889454) (lf 139653681889454)) (node (lf 3408249) (lf 7453367395972985421850) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1216014783430770703) (lf 783715955829489692) (lf 135247849472038) (lf 1216014783430770703)) (node (lf 3825541145) (lf 7527082315773431414812) (lf 3825541145) (lf 3825541145)) (node (lf 65427317907527) (lf 1157559258209747018) (lf 65427317907527) (lf 65427317907527)) (node (lf 1702429936633856090) (lf 108861986488346) (lf 1702429936633856090) (lf 1702429936633856090))) (node (node (lf 119309428007063) (lf 878301994438541356) (lf 1044943972181000242) (lf 119309428007063)) (node (lf 1564857) (lf 8855401020266358947884) (lf 1564857) (lf 1564857)) (node (lf 999919527894007962) (lf 693629112224530440) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3375389) (lf 135253487173706) (lf 3375389) (lf 3375389))) (node (node (lf 1319071) (lf 1080963977066709046) (lf 1319071) (lf 1319071)) (node (lf 128106595131529) (lf 9372026969911710318676) (lf 128106595131529) (lf 128106595131529)) (node (lf 1621361844068098120) (lf 84671790792716) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3457357) (lf 82471559774230) (lf 3457357) (lf 3457357))) (node (node (lf 3288719405) (lf 1144034165206794330) (lf 3288719405) (lf 3288719405)) (node (lf 122609439662223) (lf 141297310793750) (lf 122609439662223) (lf 122609439662223)) (node (lf 16577880275) (lf 8559964868217642598414) (lf 16577880275) (lf 16577880275)) (node (lf 3506557) (lf 1107970178916728858) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 40133852274697) (lf 107214867136528) (lf 129749620244516) (lf 40133852274697)) (node (lf 168228903354419) (lf 8043483061248158040088) (lf 168228903354419) (lf 168228903354419)) (node (lf 16174948557) (lf 141300532297764) (lf 16174948557) (lf 16174948557)) (node (lf 69827109511255) (lf 1044913185855160334) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 82209907429036952849055752) (lf 102265521422366) (lf 135248118464550) (lf 82209907429036952849055752)) (node (lf 1548349) (lf 6715425577628246376478) (lf 1548349) (lf 1548349)) (node (lf 135804116066455) (lf 78074452492296) (lf 135804116066455) (lf 135804116066455)) (node (lf 140204310257855) (lf 344102) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 102815008776331) (lf 900815593925050414) (lf 9002956971651933814852) (lf 102815008776331)) (node (lf 5167980613) (lf 900822192269885494) (lf 5167980613) (lf 5167980613)) (node (lf 6376054815) (lf 891787497707978760) (lf 6376054815) (lf 6376054815)) (node (lf 3522857) (lf 7231817313704694988822) (lf 3522857) (lf 3522857))) (node (node (lf 89464347826477860678582308) (lf 954873085252239432) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 8043708269824413548682) (lf 1157540562082611208) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15906726091) (lf 882782497342259212) (lf 15906726091) (lf 15906726091)) (node (lf 3408225) (lf 9003074039953478221846) (lf 3408225) (lf 3408225)))) (node (node (node (lf 13624270987) (lf 878288798956634136) (lf 945866977925742628) (lf 13624270987)) (node (lf 134153036562613) (lf 7896017195049270280216) (lf 134153036562613) (lf 134153036562613)) (node (lf 133605361377491) (lf 141301337702442) (lf 133605361377491) (lf 133605361377491)) (node (lf 1144050661371822262) (lf 7748542316153569624078) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 115459056910483) (lf 783718705078321192) (lf 107760327360554) (lf 115459056910483)) (node (lf 16980091037) (lf 9371720700947792756776) (lf 16980091037) (lf 16980091037)) (node (lf 5973286937) (lf 82472499068936) (lf 5973286937) (lf 5973286937)) (node (lf 3482023) (lf 15838576682) (lf 3482023) (lf 3482023))) (node (node (lf 846764701413228684) (lf 900818892459933748) (lf 1062960570922008650) (lf 846764701413228684)) (node (lf 113263121064130) (lf 1080981570796257366) (lf 113263121064130) (lf 113263121064130)) (node (lf 778273) (lf 891787497708077064) (lf 778273) (lf 778273)) (node (lf 3424565) (lf 82471559659542) (lf 3424565) (lf 3424565))) (node (node (lf 59926672416811) (lf 1135019267223158860) (lf 59926672416811) (lf 59926672416811)) (node (lf 130305886871749) (lf 675618011645919246) (lf 130305886871749) (lf 130305886871749)) (node (lf 1135037413930401964) (lf 1062926485121548300) (lf 1135037413930401964) (lf 1135037413930401964)) (node (lf 3441009) (lf 84670582931482) (lf 3441009) (lf 3441009)))) (node (node (node (lf 774704907479523466) (lf 954870333587488792) (lf 111055640805414) (lf 774704907479523466)) (node (lf 1107989974287310998) (lf 7526983236581629083676) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 1098997070630109380) (lf 1157559257807093828) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 136905641238713) (lf 108861718052886) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 819742003801809042) (lf 963877533915988008) (lf 129750560243754) (lf 819742003801809042)) (node (lf 17114325167) (lf 9372026945722454507560) (lf 17114325167) (lf 17114325167)) (node (lf 51133398212635) (lf 675614713446580232) (lf 51133398212635) (lf 51133398212635)) (node (lf 3326231) (lf 127556503011396) (lf 3326231) (lf 3326231))) (node (node (lf 122606218043535) (lf 1144013272338382900) (lf 122606218043535) (lf 122606218043535)) (node (lf 114912455614661) (lf 9372026963314640552008) (lf 114912455614661) (lf 114912455614661)) (node (lf 1990891) (lf 8560235080896750436360) (lf 1990891) (lf 1990891)) (node (lf 3342663) (lf 1044917583901704214) (lf 3342663) (lf 3342663))) (node (node (lf 1062952877965025420) (lf 1135023665269669972) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 14027448523) (lf 13153894433) (lf 14027448523) (lf 14027448523)) (node (lf 13577380161131920359472) (lf 107761669537806) (lf 13577380161131920359472) (lf 13577380161131920359472)) (node (lf 3506553) (lf 7453376403172240179226) (lf 3506553) (lf 3506553)))) (node (node (node (lf 113810124972175) (lf 900809546141335580) (lf 1044942872669356070) (lf 113810124972175)) (node (lf 12416639145) (lf 837769596718465052) (lf 12416639145) (lf 12416639145)) (node (lf 103367511432038939215052822) (lf 1157560358258262098) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 68727732019293) (lf 129752707727386) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 7969822190145161576584) (lf 900827139401121836) (lf 945866977925742642) (lf 7969822190145161576584)) (node (lf 1548465) (lf 9372080991117006307372) (lf 1548465) (lf 1548465)) (node (lf 6241869909) (lf 9076491713382424199176) (lf 6241869909) (lf 6241869909)) (node (lf 3490077) (lf 134154512400466) (lf 3490077) (lf 3490077))) (node (node (lf 29140078370853) (lf 109963646361672) (lf 29140078370853) (lf 29140078370853)) (node (lf 7969930299079227113608) (lf 9150666044325327929434) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 136905372803273) (lf 9395650572) (lf 136905372803273) (lf 136905372803273)) (node (lf 3440975) (lf 882787998524538902) (lf 3440975) (lf 3440975))) (node (node (lf 3288703017) (lf 1144046259834699888) (lf 3288703017) (lf 3288703017)) (node (lf 1712209) (lf 891795194289332246) (lf 1712209) (lf 1712209)) (node (lf 68727597867061) (lf 675618017618608142) (lf 68727597867061) (lf 68727597867061)) (node (lf 3441023) (lf 111055640772644) (lf 3441023) (lf 3441023)))))) (node (node (node (node (node (lf 1335443) (lf 878285499884830736) (lf 108856349114404) (lf 1335443)) (node (lf 7583703057) (lf 837753103238496272) (lf 7583703057) (lf 7583703057)) (node (lf 5436448841) (lf 141297579278362) (lf 5436448841) (lf 5436448841)) (node (lf 1675405039931916340) (lf 7748326143371455447054) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 927837190414786698) (lf 963859940924637212) (lf 945864778902454310) (lf 927837190414786698)) (node (lf 16711622837) (lf 7822338307344378200092) (lf 16711622837) (lf 16711622837)) (node (lf 119311441649815) (lf 1157560360003092588) (lf 119311441649815) (lf 119311441649815)) (node (lf 140754468897004) (lf 344100) (lf 140754468897004) (lf 140754468897004))) (node (node (lf 155037179543579) (lf 954870334929666092) (lf 115456908869682) (lf 155037179543579)) (node (lf 2105529) (lf 9371765743541136310324) (lf 2105529) (lf 2105529)) (node (lf 6241820701) (lf 882780298319003656) (lf 6241820701) (lf 6241820701)) (node (lf 3473695) (lf 15570255976) (lf 3473695) (lf 3473695))) (node (node (lf 30239724216359) (lf 117660227756118) (lf 30239724216359) (lf 30239724216359)) (node (lf 1663051) (lf 9372081028500401651824) (lf 1663051) (lf 1663051)) (node (lf 136355549880488) (lf 129751768203276) (lf 136355549880488) (lf 136355549880488)) (node (lf 3293523) (lf 9002902903167637831702) (lf 3293523) (lf 3293523)))) (node (node (node (lf 110512261177481) (lf 927831143100301328) (lf 909834881834975268) (lf 110512261177481)) (node (lf 64325255864371) (lf 9371702677753190219800) (lf 64325255864371) (lf 64325255864371)) (node (lf 8855378520966094717072) (lf 17247322150) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1684412239320891446) (lf 1062927584633176078) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 114910844559503) (lf 927831144039825438) (lf 127550328553514) (lf 114910844559503)) (node (lf 8389107757) (lf 900822190659272734) (lf 8389107757) (lf 8389107757)) (node (lf 9076798002144061472918) (lf 639585916695986184) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1056889) (lf 14093533222) (lf 1056889) (lf 1056889))) (node (node (lf 8043618171440365453450) (lf 963865988708352046) (lf 7748542346939895201862) (lf 8043618171440365453450)) (node (lf 954875284611965122) (lf 1144016572148334646) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 14967070927) (lf 1098953083654029320) (lf 14967070927) (lf 14967070927)) (node (lf 3326251) (lf 693636814174634006) (lf 3326251) (lf 3326251))) (node (node (lf 101166882300040) (lf 1080973872671359048) (lf 101166882300040) (lf 101166882300040)) (node (lf 51132458688581) (lf 1157507577001721868) (lf 51132458688581) (lf 51132458688581)) (node (lf 62129722466349) (lf 76968632827916) (lf 62129722466349) (lf 62129722466349)) (node (lf 3539297) (lf 84665751076890) (lf 3539297) (lf 3539297)))) (node (node (node (lf 42334217707533) (lf 783715955561054232) (lf 1044950569250865188) (lf 42334217707533)) (node (lf 34638307680279) (lf 954865385785163800) (lf 34638307680279) (lf 34638307680279)) (node (lf 8929206034056095482002) (lf 17247977514) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 113643749955258445950943320) (lf 9076743918260092289038) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 47832447049751) (lf 878301994170105896) (lf 945866977925742634) (lf 47832447049751)) (node (lf 4228243487) (lf 981886984623177768) (lf 4228243487) (lf 4228243487)) (node (lf 14564384921) (lf 9127215112) (lf 14564384921) (lf 14564384921)) (node (lf 3244303) (lf 13288128562) (lf 3244303) (lf 3244303))) (node (node (lf 86441664234464075638292494) (lf 954862087988478004) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 57729259987013) (lf 1144034164602814554) (lf 57729259987013) (lf 57729259987013)) (node (lf 663585) (lf 74774978379784) (lf 663585) (lf 663585)) (node (lf 3375425) (lf 909809593067290646) (lf 3375425) (lf 3375425))) (node (node (lf 26941055082509) (lf 1080977171206242382) (lf 26941055082509) (lf 26941055082509)) (node (lf 130305886822541) (lf 891790796242821134) (lf 130305886822541) (lf 130305886822541)) (node (lf 16174932143) (lf 7453376395475658784780) (lf 16174932143) (lf 16174932143)) (node (lf 3178869) (lf 84670582964250) (lf 3178869) (lf 3178869)))) (node (node (node (lf 1171471) (lf 1134996726496591896) (lf 8187625510) (lf 1171471)) (node (lf 3825655861) (lf 9150296715071022415900) (lf 3825655861) (lf 3825655861)) (node (lf 1761367) (lf 1157536168196784198) (lf 1761367) (lf 1761367)) (node (lf 9445854497302812229816) (lf 135249997512726) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10330428900450345598984) (lf 1134999476013858856) (lf 945863679390810162) (lf 10330428900450345598984)) (node (lf 516129) (lf 918836590108311596) (lf 516129) (lf 516129)) (node (lf 67626072694811) (lf 7453160220494521352200) (lf 67626072694811) (lf 67626072694811)) (node (lf 3490073) (lf 111063962566726) (lf 3490073) (lf 3490073))) (node (node (lf 8191210140627843104910) (lf 927841589735833654) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 128107668906183) (lf 9298122895628379537484) (lf 128107668906183) (lf 128107668906183)) (node (lf 1597603) (lf 9076897037348888281096) (lf 1597603) (lf 1597603)) (node (lf 3539273) (lf 882787994900512790) (lf 3539273) (lf 3539273))) (node (node (lf 25841409253391) (lf 1080981569252753494) (lf 25841409253391) (lf 25841409253391)) (node (lf 122609439695047) (lf 17248911468) (lf 122609439695047) (lf 122609439695047)) (node (lf 16175145169) (lf 9530458126) (lf 16175145169) (lf 16175145169)) (node (lf 3277179) (lf 891797396802551834) (lf 3277179) (lf 3277179))))) (node (node (node (node (lf 303113) (lf 756694357259911184) (lf 135247849406500) (lf 303113)) (node (lf 16174686383) (lf 5829873772398985314328) (lf 16174686383) (lf 16174686383)) (node (lf 5436416017) (lf 1157536165243994138) (lf 5436416017) (lf 5436416017)) (node (lf 139104664330421) (lf 78068144439310) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 26939175854093) (lf 756694358199435294) (lf 945866977925742630) (lf 26939175854093)) (node (lf 9150418326558640242840) (lf 9298113862040845713436) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 122609976631447) (lf 141303753949302) (lf 122609976631447) (lf 122609976631447)) (node (lf 2089087) (lf 13556596772) (lf 2089087) (lf 2089087))) (node (node (lf 102815008792731) (lf 1080958479508570156) (lf 135248118464562) (lf 102815008792731)) (node (lf 9445588753034933305504) (lf 9371846808334429126708) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1826911) (lf 1044909887320260616) (lf 1826911) (lf 1826911)) (node (lf 3211559) (lf 135256305746036) (lf 3211559) (lf 3211559))) (node (node (lf 1384489) (lf 136351925428344) (lf 1384489) (lf 1384489)) (node (lf 1486246156383649867) (lf 141303082745889) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 8255283307) (lf 8707538819708075819020) (lf 8255283307) (lf 8255283307)) (node (lf 3359063) (lf 9002920917566147346454) (lf 3359063) (lf 3359063)))) (node (node (node (lf 109962438246537) (lf 981874338628845584) (lf 107760327360548) (lf 109962438246537)) (node (lf 11363716799950966136882) (lf 7822194189957278826520) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 185823237144659) (lf 127550328455201) (lf 185823237144659) (lf 185823237144659)) (node (lf 136905775538359) (lf 8560172033800502018062) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 7674566190327676371080) (lf 981891931754414110) (lf 8187691050) (lf 7674566190327676371080)) (node (lf 12685107357) (lf 1135009371282964510) (lf 12685107357) (lf 12685107357)) (node (lf 5973401673) (lf 7453124191697502322696) (lf 5973401673) (lf 5973401673)) (node (lf 2105593) (lf 16509747238) (lf 2105593) (lf 2105593))) (node (node (lf 10478164982626875817996) (lf 1116988376039227438) (lf 909835984567877702) (lf 10478164982626875817996)) (node (lf 1630279) (lf 963880283903017032) (lf 1630279) (lf 1630279)) (node (lf 17114587351) (lf 882780298319052808) (lf 17114587351) (lf 17114587351)) (node (lf 3522863) (lf 882787994900398102) (lf 3522863) (lf 3522863))) (node (node (lf 1044936280432255112) (lf 927853684363739212) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 59928551710733) (lf 882794047046451212) (lf 59928551710733) (lf 59928551710733)) (node (lf 139104127639757) (lf 1107962482066243596) (lf 139104127639757) (lf 139104127639757)) (node (lf 3260771) (lf 84665214222362) (lf 3260771) (lf 3260771)))) (node (node (node (lf 86321394720907) (lf 102265521373208) (lf 1108013059601661988) (lf 86321394720907)) (node (lf 34638307581975) (lf 9372026936926361485336) (lf 34638307581975) (lf 34638307581975)) (node (lf 12544200349672429731908) (lf 141303619682354) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 136905775554793) (lf 1107963581846962190) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1252047979033116695) (lf 900827139132686376) (lf 1107996566926999594) (lf 1252047979033116695)) (node (lf 12819325103) (lf 7896107275837910876200) (lf 12819325103) (lf 12819325103)) (node (lf 16711885001) (lf 115457848393736) (lf 16711885001) (lf 16711885001)) (node (lf 3408145) (lf 15838576690) (lf 3408145) (lf 3408145))) (node (node (lf 87421577519247) (lf 981883685752750132) (lf 87421577519247) (lf 87421577519247)) (node (lf 48933166964745) (lf 1135043458022473848) (lf 48933166964745) (lf 48933166964745)) (node (lf 2105567) (lf 8707745983091911983112) (lf 2105567) (lf 2105567)) (node (lf 3506497) (lf 1098960780235423766) (lf 3506497) (lf 3506497))) (node (node (lf 130304007577741) (lf 963886879429279828) (lf 130304007577741) (lf 130304007577741)) (node (lf 1062963875027648652) (lf 1062927584633036814) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 139654084772014) (lf 9003074034455920082956) (lf 139654084772014) (lf 139654084772014)) (node (lf 3252619) (lf 945840589646479386) (lf 3252619) (lf 3252619)))) (node (node (node (lf 43433863667727) (lf 756694358065217564) (lf 115454224252966) (lf 43433863667727)) (node (lf 3825639465) (lf 7527028272577902870556) (lf 3825639465) (lf 3825639465)) (node (lf 65426781003847) (lf 1157540566511796298) (lf 65426781003847) (lf 65426781003847)) (node (lf 1702429936701104234) (lf 10335109146) (lf 1702429936701104234) (lf 1702429936701104234))) (node (node (lf 10330573028833030774792) (lf 810742501865848876) (lf 107760327360562) (lf 10330573028833030774792)) (node (lf 401441) (lf 9371864818334892130348) (lf 401441) (lf 401441)) (node (lf 122610245001371) (lf 9076473698983914684424) (lf 122610245001371) (lf 122610245001371)) (node (lf 3277083) (lf 135253218738246) (lf 3277083) (lf 3277083))) (node (node (lf 270365) (lf 963877534855512118) (lf 270365) (lf 270365)) (node (lf 114912455598217) (lf 9298276018015710412876) (lf 114912455598217) (lf 114912455598217)) (node (lf 66528037642281) (lf 639588115719241740) (lf 66528037642281) (lf 66528037642281)) (node (lf 3293515) (lf 1062931982679687190) (lf 3293515) (lf 3293515))) (node (node (lf 12819226767) (lf 1080983768276009050) (lf 12819226767) (lf 12819226767)) (node (lf 122609439694991) (lf 16509837430) (lf 122609439694991) (lf 122609439694991)) (node (lf 9445818463007429755056) (lf 7231799294908138962958) (lf 9445818463007429755056) (lf 9445818463007429755056)) (node (lf 3416479) (lf 9076843004048964386842) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 565285) (lf 810737552788455440) (lf 111055640870948) (lf 565285)) (node (lf 11879653521) (lf 7526974227183351070744) (lf 11879653521) (lf 11879653521)) (node (lf 16174948559) (lf 10804871204) (lf 16174948559) (lf 16174948559)) (node (lf 1135041812513849524) (lf 1062927584633061390) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 82209907356971112272592904) (lf 810737553727979550) (lf 115456908869670) (lf 82209907356971112272592904)) (node (lf 104466222637210) (lf 9372062967922403770396) (lf 104466222637210) (lf 104466222637210)) (node (lf 135804653068487) (lf 630578717172793352) (lf 135804653068487) (lf 135804653068487)) (node (lf 14093889002893308837950) (lf 16375513124) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 120409073885339) (lf 810743601377476654) (lf 9076689904751377694788) (lf 120409073885339)) (node (lf 1728707) (lf 7896161325630509187124) (lf 1728707) (lf 1728707)) (node (lf 6376087583) (lf 74769609572360) (lf 6376087583) (lf 6376087583)) (node (lf 3326247) (lf 693636808537489430) (lf 3326247) (lf 3326247))) (node (node (lf 57727112224777) (lf 918844288233209928) (lf 57727112224777) (lf 57727112224777)) (node (lf 129207314784459) (lf 74769341095944) (lf 129207314784459) (lf 129207314784459)) (node (lf 8255266859) (lf 76968364376076) (lf 8255266859) (lf 8255266859)) (node (lf 3539287) (lf 9076743922658138800150) (lf 3539287) (lf 3539287)))) (node (node (node (lf 10403029131) (lf 734172511369134104) (lf 1062958370958917668) (lf 10403029131)) (node (lf 134153036562613) (lf 7379508360984463310872) (lf 134153036562613) (lf 134153036562613)) (node (lf 118211795902611) (lf 141300398063658) (lf 118211795902611) (lf 118211795902611)) (node (lf 135805995245751) (lf 8560181040999756775438) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 10403111059) (lf 1144003926154002462) (lf 1062957271447273514) (lf 10403111059)) (node (lf 16980091061) (lf 6715389554328785485864) (lf 16980091061) (lf 16980091061)) (node (lf 8120901717) (lf 9002650693891923230728) (lf 8120901717) (lf 8120901717)) (node (lf 3350935) (lf 13288128554) (lf 3350935) (lf 3350935))) (node (node (lf 103914386186381) (lf 878301994975412276) (lf 1098987168917782598) (lf 103914386186381)) (node (lf 179226167279687) (lf 963886880972783700) (lf 179226167279687) (lf 179226167279687)) (node (lf 17114587295) (lf 1062924286098227208) (lf 17114587295) (lf 17114587295)) (node (lf 3309875) (lf 1044917583901655062) (lf 3309875) (lf 3309875))) (node (node (lf 163834346455083) (lf 981896882039767116) (lf 163834346455083) (lf 163834346455083)) (node (lf 114912724082885) (lf 1157554856002420748) (lf 114912724082885) (lf 114912724082885)) (node (lf 1135039063399416012) (lf 909804095509184524) (lf 1135039063399416012) (lf 1135039063399416012)) (node (lf 3178861) (lf 945840589646381082) (lf 3178861) (lf 3178861)))) (node (node (node (lf 112710479126669) (lf 918823944382414872) (lf 135248118464548) (lf 112710479126669)) (node (lf 135802505322647) (lf 6420178592157042720796) (lf 135802505322647) (lf 135802505322647)) (node (lf 134704738771155) (lf 1157536168062566468) (lf 134704738771155) (lf 134704738771155)) (node (lf 136905775456441) (lf 10066673686) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 118209782161559) (lf 954855490918711336) (lf 1108013059601661994) (lf 118209782161559)) (node (lf 12819292319) (lf 7822338313941447966760) (lf 12819292319) (lf 12819292319)) (node (lf 1794139) (lf 9127804936) (lf 1794139) (lf 1794139)) (node (lf 3522833) (lf 108864805060676) (lf 3522833) (lf 3522833))) (node (node (lf 122606218076303) (lf 1116999922052169780) (lf 122606218076303) (lf 122606218076303)) (node (lf 99135164195684672269221896) (lf 9298122893429356281928) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 2105553) (lf 8707754990291166740488) (lf 2105553) (lf 2105553)) (node (lf 3211591) (lf 882787994900447254) (lf 3211591) (lf 3211591))) (node (node (lf 129754184654988) (lf 1080980471888609364) (lf 129754184654988) (lf 129754184654988)) (node (lf 12322848423588720623630) (lf 1318948) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 1974385) (lf 9529769998) (lf 1974385) (lf 1974385)) (node (lf 3424633) (lf 7748515301152875118618) (lf 3424633) (lf 3424633)))) (node (node (node (lf 87420906365067) (lf 810737553593761820) (lf 8187691046) (lf 87420906365067)) (node (lf 8120639529) (lf 7822230220953321111580) (lf 8120639529) (lf 8120639529)) (node (lf 65427317907479) (lf 1157560357721391178) (lf 65427317907479) (lf 65427317907479)) (node (lf 2072701) (lf 111061009776666) (lf 2072701) (lf 2072701))) (node (node (lf 828750302635278472) (lf 102266125443116) (lf 1098987168514752562) (lf 828750302635278472)) (node (lf 1564849) (lf 9372026947921477763116) (lf 1564849) (lf 1564849)) (node (lf 122060489244826) (lf 693629112761401352) (lf 122060489244826) (lf 122060489244826)) (node (lf 3391773) (lf 13556990026) (lf 3391773) (lf 3391773))) (node (node (lf 1319069) (lf 1116992774085738550) (lf 1319069) (lf 1319069)) (node (lf 128107132035209) (lf 8855419057754612645974) (lf 128107132035209) (lf 128107132035209)) (node (lf 1621361844068098088) (lf 9395535884) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3490125) (lf 7305793441184017317910) (lf 3490125) (lf 3490125))) (node (node (lf 3288719401) (lf 1117024659922944112) (lf 3288719401) (lf 3288719401)) (node (lf 13893165199) (lf 141297310810134) (lf 13893165199) (lf 13893165199)) (node (lf 135256306770130) (lf 8707538820807587446798) (lf 135256306770130) (lf 135256306770130)) (node (lf 3359103) (lf 3355754532) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 40134926016521) (lf 900809545336029200) (lf 134148203626532) (lf 40134926016521)) (node (lf 168228903354419) (lf 6641539518842936737816) (lf 168228903354419) (lf 168228903354419)) (node (lf 14027432081) (lf 141300800765988) (lf 14027432081) (lf 14027432081)) (node (lf 69827109511223) (lf 1107963581577871374) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 79724190736521) (lf 107214867251230) (lf 107756703334442) (lf 79724190736521)) (node (lf 4094074925) (lf 837768497341038622) (lf 4094074925) (lf 4094074925)) (node (lf 9076798002144061571270) (lf 5534662808028219293704) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1153061708849987774) (lf 409638) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 120407194820747) (lf 918829992434565166) (lf 9076743947946906239044) (lf 120407194820747)) (node (lf 5704851525) (lf 918836590779400246) (lf 5704851525) (lf 5704851525)) (node (lf 8523604047) (lf 909801896485896200) (lf 8523604047) (lf 8523604047)) (node (lf 3195179) (lf 7305604289999667413014) (lf 3195179) (lf 3195179))) (node (node (lf 89464347826477860678582280) (lf 963880282359513160) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 8634004080183119200394) (lf 1044909887320236040) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1925323) (lf 891789696731217932) (lf 1925323) (lf 1925323)) (node (lf 3440993) (lf 9076861016248450646038) (lf 3440993) (lf 3440993)))) (node (node (node (lf 13624369291) (lf 756694357796782104) (lf 1044946171204288548) (lf 13624369291)) (node (lf 1499191) (lf 9371756720948718764056) (lf 1499191) (lf 1499191)) (node (lf 8929206034056162730178) (lf 141302814277674) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 1117028513516011702) (lf 8707773007988211138574) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 1237015) (lf 878297596123529256) (lf 909835981346619434) (lf 1237015)) (node (lf 1564735) (lf 7896017203845363302440) (lf 1564735) (lf 1564735)) (node (lf 8120901657) (lf 84671522357256) (lf 8120901657) (lf 8120901657)) (node (lf 3514795) (lf 16375513130) (lf 3514795) (lf 3514795))) (node (node (lf 103364831715468) (lf 900827139937992756) (lf 1107996567195795530) (lf 103364831715468)) (node (lf 117661167575234) (lf 1135024766324801622) (lf 117661167575234) (lf 117661167575234)) (node (lf 761937) (lf 909801896485994504) (lf 761937) (lf 761937)) (node (lf 3359031) (lf 82466190966806) (lf 3359031) (lf 3359031))) (node (node (lf 33538124898341) (lf 1144026466477916236) (lf 33538124898341) (lf 33538124898341)) (node (lf 112713566560397) (lf 693632416597884942) (lf 112713566560397) (lf 112713566560397)) (node (lf 1135039063399170220) (lf 1107962482066341900) (lf 1135039063399170220) (lf 1135039063399170220)) (node (lf 3457393) (lf 84665751126042) (lf 3457393) (lf 3457393)))) (node (node (node (lf 918820095555379338) (lf 963859940656201752) (lf 127550328487974) (lf 918820095555379338)) (node (lf 135252279746710) (lf 7600770212876601507868) (lf 135252279746710) (lf 135252279746710)) (node (lf 118761551708356) (lf 1107993268392067105) (lf 118761551708356) (lf 118761551708356)) (node (lf 136905641107641) (lf 111060741341206) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 963857191877664914) (lf 981877088682983464) (lf 134148606820394) (lf 963857191877664914)) (node (lf 17114325151) (lf 9372062974519473537064) (lf 17114325151) (lf 17114325151)) (node (lf 67626341195859) (lf 675614713715015688) (lf 67626341195859) (lf 67626341195859)) (node (lf 3375385) (lf 129755526299716) (lf 3375385) (lf 3375385))) (node (node (lf 122608365592727) (lf 1144021519816441908) (lf 122608365592727) (lf 122608365592727)) (node (lf 119310502125765) (lf 9298276015816687157320) (lf 119310502125765) (lf 119310502125765)) (node (lf 1925315) (lf 8707908112678497615880) (lf 1925315) (lf 1925315)) (node (lf 3408201) (lf 1062931982679621654) (lf 3408201) (lf 3408201))) (node (node (lf 1433647) (lf 1135023667417153620) (lf 1433647) (lf 1433647)) (node (lf 114912858300559) (lf 13154656324) (lf 114912858300559) (lf 114912858300559)) (node (lf 111225898279994892218925104) (lf 108861181181966) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (node (lf 3539321) (lf 7748524308352129875994) (lf 3539321) (lf 3539321)))) (node (node (node (lf 113811198713999) (lf 918823944650850332) (lf 1062957271447273510) (lf 113811198713999)) (node (lf 12416639129) (lf 7527091322972686172188) (lf 12416639129) (lf 12416639129)) (node (lf 119311441748167) (lf 141301338030162) (lf 119311441748167) (lf 119311441748167)) (node (lf 68727732019261) (lf 134150754304026) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 972878685320454280) (lf 918828892922937388) (lf 1107996566926999602) (lf 972878685320454280)) (node (lf 1548449) (lf 837769598329077812) (lf 1548449) (lf 1548449)) (node (lf 6241869901) (lf 693629117593239560) (lf 6241869901) (lf 6241869901)) (node (lf 3522845) (lf 135254024044626) (lf 3522845) (lf 3522845))) (node (node (lf 3020234789) (lf 109964250529864) (lf 3020234789) (lf 3020234789)) (node (lf 8560226109437932765320) (lf 9372026973210245202010) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 136905372803241) (lf 107761535320076) (lf 136905372803241) (lf 136905372803241)) (node (lf 3457359) (lf 7453376400973216923670) (lf 3457359) (lf 3457359))) (node (node (lf 3288702993) (lf 1135043456478969976) (lf 3288702993) (lf 3288702993)) (node (lf 5436465229) (lf 1157536164975558678) (lf 5436465229) (lf 5436465229)) (node (lf 66528305913909) (lf 693632410759413774) (lf 66528305913909) (lf 66528305913909)) (node (lf 3473791) (lf 127550328455204) (lf 3473791) (lf 3473791)))))))
set_option maxRecDepth 524288 in
private def p35466 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xbe42f885f304c2128c93e46e787ee174a35fc6ab0d5e1ac45c2927b149e09e425f81710d5a2e1c350830706022e5400c80ed0dce1afc3ee8bf50ad649cc3264bf58d561ac45fb830b060e30040d4923517e9488691082f0972b2e545fb86b10d560c2c18381a717ea064456e528182e203bc04e927f8dc61f64368527d96f6031491c527ba4de49ec35886ab169b02dc5a6527b8d621aac4fd89fd001649e601b9274a4ef13e45bf52758d561ac45a6c30105f22d3239fc7f90e7d2d361488b4ca4e717e4938c5fd046e2c6a937c30d060e154c07d526d82de040c28b91f7a3ee04ca935c2790c9203bc934c7dd24b31e943735243807a002a918c0d723ad313e1548134986717f49214c03989e30cc18382f91806096492c4ad58d621aac56a856d24612b5635886ab15aa2d72933c7010f351b4e37187d90f3d1af635e86d28f771eec380c7f90e01499607792510269498e31487310f9b1f8c3e652618d5e1ab435585f10c7618f43098467047e0894217918b043d497e35786ab0c79497635786ad0aca184a5b6c58503512bf635886ad0d562db457e8b86a49b02d450652318ae62b725b8cc61075231da56ac56f15a92bf62d38afc96db1ac435585a30b522bda577d2310d561ac45b686ad16e249742d2924d15dd49769188be6a4b70dd41945259849248e292bd1570ab5495635786ad0aa6184c30c85f308bd477e0b791dea4a7155c186830b004e02d23d4c7a90ab545362ad914d071d494637b87ef0dc11efe35e87bea49f0c1c180823d8bf208f2926c30b060207523b1c7db0f821d8a38ec6c10e39492e18383010465492605b800aa48f005c0d05245840e10442ef524385461a0a920c7d5247f1fbc3f644518bf612dc282864d08a21e2c3ea52398d560c0417c9238a47b17cc2b4523b8d821ba291cc293164d1d562ad87550fc21ea2611cc41176e070461152378176002a14ac30105f20a5291ac19315b948ce01d8128a4631ac4356859b0b6d48be14981288e2f463c0c646eb8e2e1bac19b522d84921aca915c493243d48a605d803b0015489e0dc914ea44b1aac2998558823b0b4408e8166a4470bc432592218d761d2a90fc313068148768fb813482270454089800aa43700dc0305219856a04ea8f9c54923e6114a906c1772419485e0bb82af059a0c3a8f6c29f23d9485616a8258a4270c0c908c2f503e1483e1798232a41b149c2ac520b899211825d8c311082a149c8ff8559072a132419645ef8d6210842f74baf975e2ec41875209864a0f2a903c6b10bdd48161ca83faa4071d24178514f8ab6453c0d951ff882a47fc2ac444189f21102900c311065547ae8f582f0a3ff0d7c1fd51fd882a15628fdc2b5046547e61248eae95bf00dc02e4a518d461a9c52847a78d821e9a3ebc6a30d4e2b7a35dc6bb0fad47de2a486f70fde1e728fac4fd0a2212b42158549089e47ce3ce878b8fde1e2a3d1c6bf0f4615223fbc51b0c461b0e2a4879b0d861fdc8e551f1a07211c482541cd854e0732394c54b07f504ee0bb813a839b14242d481cd076a1ca43bbc7a50eed47be133862323db0bc48e591eb8e8e47a63fc87f6a09b413427290448e771fbc39d51e7899e19a23e7c1090f061bb63e786eca3cb160c33551e397562ea418751e182f2475c2a9830ea3bf04d437cc2310df21cf63ec873c81ef05e407b416182ea0582613ceb707aa0cd2612cc25184e0c3a8eec2cd0521476e3dc8722a3b316640d9516ba2d606d207ec17909a203f28ebc17901f947561888568a3a71dac3c146c780ea1b1c3ac51d1a2961da28e4c2a923911b1e3e786c68d2f1a8c28d869686770c4c19d51cf8eea1f0437d51cd8d46147c34b51cb8d461a5a8e4c6a50a1a0bc409a8749238f1fbc37b51c58f06470e3e787e4a3830c441b0833a8f1f1fe43c747798ff21de23dbc7e10f6d46fe8c78188a37b1eac2ad45418e761cf435c86bb0e921be41788541026946ee38986d98f721b6208dc54f061a0be408d84f7017205928d4d1a906691d6e3cc875aa373079c0db47278eba06dc35bc6b70e4d46de2cc8393236b45ac0db51b3a2c60cd28d8c6b70e2d46be38b83390dd71adc3ae46c58dd61f8c36251ad8926038a359c6b3031946ae35886af0b0a161c1a1818f066a06248d4c75b0f321c528d3c7570671469635886ab0b99468e19c84330eaf1d5c3f187808ed71f3c3b551a1889a4652386c6b70e19467e18a83bf065946762338432a337092c237918ca33308848c584308f0f1e643c35193a326156a8cbc601232b156c21891938f5e1e163dc8784a3230d842c2518f8ab61c3c3f187aaa31b10cc111918b8f0e1e6439b51898326062a8c3c24b22e7156c8b982228d671c3c3598731044546168a58730a307092c11151818f5e156a8bfd17922fb45cc2ad517b8466184a8bcc22d044145de2c89168a29b45343b551758ab608848b9c7af22e31ee439a516fa2a206d28b6c3a522d1459e8b38392a2d71c943b7c7990edd45a61c891678d6a1daa8b2c33922c745543b451618d5e1aac248863aa2bf00d404f8086a2bb15842af915b806a002a8acc55b0672455e3d591558fc61d5a8a9c55b229e06da390c7cf0e411ad635a87ad8f5a156a8a8c55b229f1c848a6c7cf0f59452e3f1870ea29330fc0c98c18a28f0c2c17c81f0a28b103410285710bb9) (ReplayFast.packedGroup 6 0x1821a0c31306811eae05b814f24650d061fb83408e1f156c3d587af0fc61ee438787350316060410f52558b2a165c2c790ca991700ec645517788de49523fcc3a922ed1cae3fc872aa4cb063c8f1525d98ee11bc637525589c6468a8b1d1630725061611681848d971e64365524f89ce10ca569c56f15a51e4e3bf87c10f25493627883a28fa31ee43e847e78f721f9a925d24d1889323e636924b191d45468a891b8a49b30f42378c38a49711bc63f51a98a9e13e405d84f296871ac45a14b4189ae10ca59fd1a903192cee35686ab16762d043368b3ea483165427483928fcb19d435ac6b50fc948e622f8610a46f1d6c19c52278cea47142195205816e053c0715193a32610ca8fec59722a5478e8c7818aa3c308fc38b5161849245ca645c14f011531f68d7818c98c3322c63e8c0118c11ece3d9855aa2af119c19c4c33a44e16e2610c599229930261d48c0897d7079c8a74be38b6e0e948a64bb597760ebc6444ba789d22e8e2ca91688e93156c8ab83348dd32d5457485a516a5155607783590e921ba209fc555056a04fa5cec21301610e06212821b01650dfe1bf855107012e4615e868c970f104c9024b85883615622eec6a90bb92dfe21180b096f707ec2ed460f8c1e1a2a5bac177027d2dce2a185390186293c0a48b5d8e021b7a58dc0d704fe1fb257ec54d07992bde261852d23f92b762cd85d495ab15f42bf802e956b0c6c20383b4952b1524933814c949f12cc06180ea941b08b476346d38a921b4c07549fd80720e723f6c4c701f51f56375818a8ecf1ac435791908d7317d435c475f8bea458236bc6d70e931d4c3b3470b81762e5237ec50718051bde3e186d58f4a1b52360c2070822026235cc6af0d5618ea340c5f10c7518de0e18c20861b1434627830d0d05186618383010466497223bc17104f212fc07592690c9911b628682a90d0604c4186c7f5047b1e9437e42378be215a20eec3630061046e360870a8127023c35786ab16a215bc565408f8d621aac1868301046e023c09f8a94811f08dc35586b10aae0c3418581dd016a28340478aef008a2e8a047c6ab0d5e1ac45c28301060e1ab45c3808f24e22fac047c557046e046c1e583cd0b421aac35786b1170a0c2c17c8301060e023c05f81dd23c2293c13c84bf061a02d450686ad170e0aa4286816f0d42154c2a785f918021a0c3f686b90f3a1f54324861b09462dec2398477176a2e74049854883bb1aac3588019047a293c3568b870a1a0aa40ee86af170a12fc236425d82de09720eec11b011e02fc35886ab0a9e0c3417c810102ca2ad408192768237023c05f86ad0d561ac45c382a90a1a1abc5c28553061a0c1c93a81010c32006408d8b7503ba14ee25b846d82de09e412ec0ef24a204c208dc61924ea1ac4355846d16fe00fc047811b0d621aac29d411b89e202fc35886ab13f627f42a9854f061a0c1c17c811b01f6117c55a8a4f0182030c91c8b7b04ba128431b856906c60e5c1944619a4ea1ac4355846d16fe00fc04780bf046e27ec4fe8557061a0c2c183830105f202d48f08a0d149e186408d8ab50182030c91c8b7b04ba18dc2b4859d07320e5c0ec8b73010a2bbc57e806b17a1186635586b124ea00fc29dc9fb13fa002a236d275007e023c05f86ab0d6227ec4fe85530a9e0c3417c846d0a26145c2888b73156a2dec0b483eb246e1282236d2750202023c05f82370d621aac2a9830d060e03ec5d18a4f0d561abc3588b8504f212fc3568b87055214340b782370d42155c186830b02621bdc35c86e10f3a03bc2a480190126493211ec08f017e49ba0eec0fb149d0246154850d0d024904324408f8d5a1aac3588b87055214343578b850d420c1c180808f0d721fb404885a118661a0c11e8b1a812308dc35886ab06160c1c18082f903ba2bdc048846d23c6070c5d6446d81221aac358823706020c2c0ee8af7038a072c60c40918d561ac404786b90fda1ab45c382a90a1a1abc5c286a118661a0c9278b1a811f1aac358808f24962c6a047c7490e061b8435686ab0d622e1c154816f046e1abc5c286a10aae0c34185827324be293c236853b096212ec5bd8b5d24de035406b8ab524720b0c178814d00ce02c450680910d621aac2a9830705ca080c0478add029a00a455a80d523ad024635586b10d5e2e1423684bb16ba12c45bd853b0dc2497c52782730e921c0c3568b87055205bc11b86a1174e035406b8ab524720b0c178814d0406024456e8029172111b635586af0d622e1413986ad170e17f435087d50c921934370925f149e08949328beb0d5a1abc30c830d060e154c07f80190c361e743af86ab0d622e1c286816f170a1a842a79255063211645f19273064a2d7456a8023141a103c2a4835708da0cbc24f8b7aa4e71aac35889fd15de0ca402280251419499611b8ba2a4bf09cc0b784bf01d548d60b8850d189d300e0b8926498031abc356845917ef17cc3084bf5816e2e5601b800a969b0bc4076874b0dc71f6437146bf8e960bc211bc6b10d5627ec4fe823724f22d3400542378d561ac493d8a4f13f627f418383010d7e49e40058bf5046e1ac435786ad0d56154c2a7830705f22e5412c8611247203145bd843724be128a5fac6b10d5e1ab43558b1b17ea1ab435586b1170e1abc5c285fd18052fd63098b958d621aac2a9854f060e)) (q (ReplayFast.packedGroup 6 0x2d3e21a84f2958f31fc9308c508eab1abc35685f10c22112461e926118690c8e3aa83228b7f2b1c5a7931703be1ac43568c470b321eb439081b3037216fc1d2914d07a21ac43559314969f2b1c98c8c78958f2f8c2cb931703be1ac4356859b1865024e563809295931ac43558561228e0fdc2e64ac78d621abc3568ac70cda2d2c5a7856f15912b1e5a18b450ade2b1a5a2c6af16892d4635786ab16a14cee18082f905252f8e35886ab0b3617341e893191876165435886ad17c54ce662b8017183d4cde2cd8568a4bb497463353358d621aac18582f903e20fc42e65333868e165c3a45331886a1172997c3d122bd4cb692286f70d814cae271918ca653138c219519389c6464a60dd17d043d2e6e60d800f17354c9e1ca84f2812319b404853258632005c96f51b3a3660e3a991c7bf0ffd4c863369166a63f31c4633834718ad4c762ce803907820e7a98dc77f0ffd4c662ce86b10d5a0c2c18085b90b6e0f040e953178d621aac2cd85cea62b166c2e653138b3a0e7a988c2810cd14c3e16d8166a61b0d0c2c4530b85aa4c2613f825aa60f022c0429305841a02d2981c06d01354c060e2916ea5ff093411152fda40e0bf4344470b862e1c2a914c31724514bee0b2808aa5f3346400890688c0b191430252f7883a481a8a7c1c5229d4bd62268eaca5e7133407d52f18f5a156c3b5875b23bd495e2379256a5df050406752ed87aa0e3a975c46f066d4ba620b833ca5cf04640054b7b89ca1eb42ad876b0f0e2dea972c5d10436021a971c4670c5149369268392a5c3077c0db52df9982004474552dd87c24aa296dc00f1a914b661408666a5a34b4402f52d787c24b561b2833ca3bf0f548ef52d3802e3b6a131c1b50e6a088212fc26305ea097a8efd1df06694b4615c81d4a59f09348b952cd88ce0cda965c459240149f60ef927ca59306540c545758c8a15d2963c24b19c14b162c4858525870a2c33352c1874a0cb295fc1a50ccd4af62e18584a5771edc3d452b984a2092c6f652b788b20cb295ac0111a11366e0e28d9aa46f0f5491b52b38726474c21852b1801e332a957c6cb0e494ab61ba9200a557112421852a986ba0cf2953c36106794a96128818c8e2f094438b52a38e120bc2950c3d10282022a94fc1e703194a163bf8548a4af495c9429201089247ba94ed257066d4a6e1d4914ca53348042608558a52f4a5468080111ff14a5600b800f1a354a4e12d929184fe037a313c6270ae6062a947c431251b0e94224832ca3df47bc2ad516587aa45941c7475788920cdc3ab842ea5170f448a65289883e02ca943c2bd16e94a161a18336a50711bc2398f30a4fb1a3c2ea526d889a3a2a5bdcb7b072649ae23383d1243d49361e8833ca49300dc188800aa43b191490ad1bd0f9a189a312c72d0e9915d631285750d1e175c2e651ef8f0e10ba8f2c03b2491477e1c7834323930e941944c4f89ca0e4c11187390ee12dee2728432956b0f5419c4a4f8bb61efc2a447ef858a47ba2aac4bd0aa91f8e0b7921c81231a94048430d82de0c323f0c2a123bd1f66353926a8f93140493647c784fa4852220c317088115060b785408dfb12e437e453b8a0e14ea236c16f08d9114635284508f8305bc8e447b9807e49323dac6a916f511de35384768f4b05c452747998a062ad23cac16f189d1d4e35791e48c9b1a9c326464b8d4e192a323c6a70c8d04ce0b78132826305bc098412d82de04b2097c16f025d04d60b781348d2b1a8c34a409582e6025204bc173012d19263538648813b05cc04e409982e602622ecc6a90bb1177e35485de81df05c407740e982e203a2075c17101d5039e0b880e681db05c407646838d4a1a0a2edc6a90bb51cbe3a9872e8dff1d4c37f47658f4a1e523a2c7a50ec91c263d287088e731d1439c46f38e8a1bca36ec7450db91bc63cc86f08db71e6436d477f8f821dfa3bac7c10ee91cb63e0872c8f231f643c847618fb21d823a0c7d90e811dce3f787728f631ee43e446ef8f721bba3d0c7e30f691e7e3f087c68ab71ec42ad45498f4215223cec79f0a911e6e3ce85488e9f1e6c2a442f18e9e0bc23a6c74d05e149ee188915a828f05b40a3414982da05220a5c16d029505160b68144813705cc04d414d82da05325c3c527170d183e356860ea3cf1abc8f34b918d5a2e425cec17b17392dfe0bd8b7e8fdb05e43f649fd862a27f2360c1730d8149163549244823b05d408e52098836482205ac17b016902be0bd80ae816705ec059432986220ca2058c17b016104e60bb8138827b05dc09e439f862a0e7a0b4c17502d105960ba8164865b0c441964443862e110a21fc317087d49e62cc8390a28b1aa48a2432786220c9a19fc313067d0cf6189833c888b0c5c2224447862e111a1cdc31507350e8e18a83a281ff05e407f40f982f203e207dc17901f50e7618a839c87430c541d0466b8d5e19aa334c6af0cd1199e35786668ccb1abc33246638d5e198a0b1c17502c5059e0ba81668d3f1aac34f468d8d5a1a32345c6ad0d151a2635686888d0f1ab4343438182f60e0292dc31124b52c6e0bc8b1a8e970bc43a5871b8fb21c6a3d3c2230e6a06d23a8c2f10a921e9c3a8527789ca0e4a3a3c74705e149d6125870ea4e70bc43a98750a4e3092c937c19323c5476e11181b70e6b476c39a5267829e02123d7c035013e) (ReplayFast.packedGroup 6 0xb8c1d38591074a0ebc5dc8c6b0f5a46f43b5915523be2f4c01a809f00c206e42d58c8c89eb04541718201074e16448e4833398861eb4390876b15de3232171c201074e023c2ab85bf0792154c2b5837b05c60ea41998c370b2245ba199c6b10d5a0cca171c5bf06160c041718618874f16fc5f341158b7e2f9c100808f0ad616fc2ab855306160c0408a83a709ea0f2461b837b075218660ea8ae889eb30e435786ad180230f427a87550c22492c3ab43a7822a15ac35786ad0aae154c2a783a706f6300427a8611064a1d5424f924b0c3216942d38b668c331ac435786ad0d5618ec9258b790b522d9227ac5530a9e0c0417c85f1093e492c62384f305262cea1d3c1150402164404785bf0aae0e9c600861906520f3433e818f09ea15e43d091bc89eb0e9c18885a509ea2fd461e8c390d5a154c2a78bf9094211c45ab44f5987a1ab42a784f5180e13945ac467d8d5e1ab433e85a515a62d7a33ecc190d620c1c1808ad102fa08cc58643a78b7e155c1e48c3707520b8a199c5a70b522d6a171c6b10d5a2d4c2d28b54822b080408a85910d621aac1d385910d621ab418082f9052645342d385a91695045610085910d621aac08a855d0f5a1c840d981df0b9d045610082e3180216443d687210366077c2c886b10d561edc2e9811525150b8e35786ad0c2211241008591011e1ac435587ad237a1edc39091550366077c2e983d118da4534199811505c6323a100c5bf18e630ec2c9820107a21ac435585d30f5a1c840ef8c3b0b7e31cc2c981b689bf1abc35592cd0c7508060478c3b0b7e31cc2c9874918cd023e047834318f2080462385bf1912164435886ab0f5a45343908a00840316fc1008c88887b093490a442d984610b460c81c5175510b60e181cb17590b8e6008ac6852f2dd40914201874a0ca408acc790752318a047c3430b7e1ac435786ad0aae153c100808f09be163c54b866d0cf2045414b82e307922da4279842d22d22fdc63a442d8d62155c2df83c90a9e2da4279808f0d5e1aac21c8be30c762d9430e916918ed0b8e900843d05c646043c284490632300433e8467085a45a4637467d811e1ac435786ab16ee1874340843118c110f62a784f318020b8e8b48c74852f16fc35886af0aae153c5be89f716d646a427c83cd24920f2208ac2010d621abc08a933b1691045654b8201011e19b42a7830105f2045408084f9052e2d0a08ac34304020e9454b84df0652163c04781150a3e0b8c047932118ad0b8e26f856b068608041d28a970652023c08a869116e219e435786ad0aa60ea498f8c750ebe17c491c411589be0d0c1d28a97065210f433f84bb080e19f4350879b022a471c171467f97160ea45c6443d9812303a171c54f0686080426f808f152e19b433e867f05c613cc33c856b0d5e1ab421e83a9263e31d42f9861117c60cfa21ec54f09e6023c35886af0d5a1aac62b8c5d075e17cc308813317c618ec548861d16e10b8e1d286b115260ca409983b1075e315a08ac4df152e19f425d86a1080e1d3c38087a3074a19e4100808f0cda0d0c35885530a9e0b8c08a84f316860ca40878b7115661a4c30e814916ee02fc2514115952e0804047866d0d620c5c05d843d022a045c4f7800a887b0e9426f8a970cf20804047866d06861ac435786ad16860ca45b8861d167a10f45f1861116720c6c62e42e38fba2004047861b0c920b8c8e54b4582de0a9402691f6966720048e54a978d5a1ac41008a9695f707e463f44df84021ac435684df152f4cec5a544df8b7e31cc100808f188210de2ca86b10d564c841d3c7b307a21adc21b420189be0d0c1d385bf15f631045c78595081a1a842ad876f16660e9428487b70402176c3e18a9718d20ca462d83530f4613849264a97868616fc1a38a96966716542ad876f0f661adc5774afb8ada169433c85a315f619b42d5830105f20a4c2df86af0aae153c5998b45079230042794afb86020be41498b508b571edc62143a789be16542b683430b7e1abc35685570a9e16ac1d385a716de0f249008afb09e62e0427187b30f5a1adc3b58aef18792bee22485570b7e1ab43578b6f0792165460087b30f521eb43cf86b70ed6180c6218aef8b2a1ac4355838f14030f4421bd2e10ba50e9e35786ad0ada28044ff84df0b2a0d0c2df86ab15de2bec1d38c870ebe17d463485690c760d1c2338c5b240210dc194915d074a45945e843a7868615b426f8afb00822bbc2d582010d5e1ab43558b890b2a10342df85570d2246042ed87b10f860e9c5b783c924023004224860319090e9e3bb85bf171e1a843cc8603190a300462d8353074e1e8a57dc5bf0d5e1ab42ab83cd176e2bec5b74a978652316a2d5c5ab152d2bee19483ab18b52bbe2df86af0d5a153c63d84f309c62e0254bc5bf0f6e31022d5c595152e4aec2d54a97874a0ea41948c370f6f16548b744dfa67216fc639858f171a15b420683430d5e1aac35085570a9e1edc2d2867d0cfe19e42d191b518ea2bec5778c01230248041e68c6f09e61e14224804100b62e0c54b84e709be04cc21791c7095e1e6a3dbc5bf18e6163c1a187a90f6e0ca41d285ab0b7e31cc60f81c3187546d62df8c730b1e19b433c8c75180231bc8c08785255648028a3d1b5071d31fe0a5809b0d7a1c1a628c193031130d607d802c986716648ed4be38a9e))) (q (q (ReplayFast.packedGroup 6 0x2fde10980b488b7116c14d4bf3877a0e825f3c33f082a487a159c2b304652f965ce8419084a174a5f1c2bb0412074a5e9c3a108260e8a5e8c363067d2f2e0eb88fe977714dc34f432ba402106c1954bb98aba111a1cec3bf07392ede22a9200976b167c1d14bb38b2a138c21891c50ce50bfe3ab8527074107661b0858882ef05ec0bb82ff06124c740ec4bb188be185a5d7c471049246320bac17b02ea0fac0424bad8c9e184a5d5d2790b3245aa5cdc13102921c0437a4b8f81d62e3637186be9717148c165814a96a710645a944df8692137a0edc36b0679075e0eb82fd03b52e26018802b0986108c14d4b85840e10442ee4b838ac6184430a82b705060a62254c279097e03b493f809a894b12a42a584a497030c5c1898b7d8986127a5bcc069058e05325bbc40b0a061e725b8c2790c912dbe29b816896d7139c2184b698992130419f4b6789f613e4293848b243d183e15b860e96cb00f41f5839e96bf17bc974920696b7167c1f8839e96b311c42174b57884602ca5aac2df0a6e059a5a9c20d00fe02c25a8c2d90d3d2d2e2e685d5041e481a195c5250536130c260832a96930cb41d083290992149c20a829a968f0cf490f8af78a4a2bda5a1c531261d1dc627192b28de71bcc3b84b3d878e0e1259dd0f5069243a259cc63d0c821314335439389c60e4a586c5270a5a111a57cc5290d3d1d2e3a5819a95ef130c31b43938726474c2194aefa62218bc2b44aed855e045c09d4ae986be0a6a573c2d701b614c40b44ad38a6a14dc2ea4ad184220ab414c4ac98a62058a563c52d05352ace168852b0242059254bc035013e1ebc02f8a93857204ea548c5cd00fe173a500c63525b11f5626286688f6f02e424a85f508851d4e14587528f631c74939824503391d9e06980fa8ebf14bc16c86390d3d1d5e1de93128b6b0aec2da868c8eab134c3a8c28d01fd1d2610d80b48e2f130c26880e08e2b134c07d46fb893a487a36bd25101d51ae6269866a8d630f1c19446af8bc21aac356c2dd0b991aae2f085d08d2317842dd408f811e4a6231bc08f170918160478af68b7f023c5d84559811e48322a7c08f242d0c3e04791fe8537023c2ac4299811e0c3a11dc29905e60a6a11cc23b05f608e2047c08f0d621aac2cf93350b9d10de1e88334871b0efc92d432391ce238c2d288b8860f148c1658750811f023c5f94301813e00b2099c1330d821af437d411583be476a047c6af0d62023c2c2811506d61d9c5cd808f0d5e1ac42c2811506d64c9214ac279097e192c049c5dd0f7e1f6a047c5bf012631041808093060e2f9404782950b2a1abc3568c43180217cc3088c3708920c2e1d483228603024c08a83070ebe2f9404782950b2a19e46228645237a46043d087b10af618142df86af0d5a0c2c18081d5183205f457c4307812616fc6208093052a165461e84e3022a0a548ca844905f20e941d4832d186d0be63d6876b23021e1435c838c81272f9421b84d706160c1c18082f9052606a40494437852a16542a7843709f213cc31b87ad0ed60e4c1e886d70d221c2c2b091a48daf10dc08a82950b2a18dc3d6876b07260f4490f8be325811b2e1c986b987a2467490f44378d564cec21b8b468c6f2e8c14a4437852a16543d68437238619ca2abd1c30e4206d42d48672822b045435886ab0aae153c18582f907f607c42e9455383f61044216c5dd0dee026a08ad33b022a0a542168c3f0c6e1edc641442d86020c2c2df81d5052a1ac43578557060e161c2c281a706ea0f243d78691085a2b9a26fc47904a21f521bec249043d0a561be86d70d960fdc8d2858d03be30b426f8c77052a48ac38b8bfe852b0df436b86cb18f20fdc8d2858d1592487c18981df185a1ac435785530a9e13cc25191bf031e161c638809323ca0a5226fc37d0dae1b2c1fb91a50aba16340ef8c2d0d5e1aac8f0863c86fb1b5c0ef86cb185a1ac4357854f18ce045463885870b0a46ac0c7834307a206248d287150aba15843ad833709be119c35c925d17fe02e4223837d09f21b9e01d92668daf16fc63986b10d5e1aac36b8c67022a30ec63885930b0a0d0c2e983d10e911b5e36586b10d561b9a35cc46708e211e463786b918ed0df62ab8553004e494c93d837c8d9730b42df8c73179630ec2c991508d6b19e4350c6b50ce51a4e24984468d230c2c183830105f21a441d78baf07521a462df8c5b07562eda340c6d706b119fe27284308cfb1aec3ce46378b7e18dc640461983221f522d5c6cb0ab513d601f84f1074101d60db92af00e90f3601c800a874f00e41df839e8667165c8b94201803a4a020ecc1d500b9045610083a7022a0762171c3d52365076635586b10ba6077c2c8856b22a60c2c183830105f230948a491be822b076408a82e304020e9c2c8808f0ad6155c2a783d107f60ccc1d291b2866700d42df85570aa60c2c18083290706027c0ea806083b30e9c1008c3918da1edc0e18c1c822b04541d38201011e16fc2ab83cd03b20f44199859123660ebc5dd83af175a16fc27a41d98b7e1ac435585d303be07641d78bb5175a13d621687b683b316440ec9153175907662c881d90cf2453c62341d986160c042df81d90d5a10b4576433386160c042df81d90d5a30e45d98c6d038a0ebc33c8aec822b08041d38591022a0ccc2b585570aa613d41c18201022a) (ReplayFast.packedGroup 6 0x4efe9bf8e8522c23a229dec6170c220a1c3ea4e458b3e39129ddcf2504923eea112c677044a185a24ec49d06814ee600b937ea76f1dd437253b5802a35ea9d9c2511da51d8e325876306b14ec62488340a75f0bec07d478d97b20bc237fc6ff0f194e662c99398a75b0fd41f1829aa757125c1fa921ea4f3166474346f3a4f21bcc084535ba6b6088a9d4c2f703a94e9e8c7929ea74b125c1f9921ea73f16449cf53a3802e3a329d0c3f722bd4e7e2c98eb8a73b12145a3c369067d1f3e3e7843082eb2d941f58175168d4e6e0f386b2a733070c0da5397802e3a3a9cac485067d2d1e5a383a2a727005c72d5103802e43927b8cf710172440a9c8c2810cd54dd69ba80bb01723c6a8b1cecb0172396255ac3d522c62ad278ad391017602e478a53919f5602dc79a538f8eea15229c6ce5701723aea9c5ce5b01723b6a9c4ce5501723a9a737ce57016e39ba9b0d3611ca94e1e7b080b921a54e162cc917ea5431aa435385768867040405e438b871610ca8bcc1df25411cd60da873522f14e0e3c59381a4d203b29bfce5301723a42824c0bb1d213ce682480b91e714df635d878aa6f7005c743467f889a19fa21bc43722bd35d600a8d74a6f300546c15367802e4d9a9bbc0151b094dd67b680b71f9d4dce29a8164a2af0f448ab5371802635f29b7c0131d154db600b8e52a603164c980536b842e31c29b4cd8d002a3b92312c22b0c491ad62c786b48f3f00ac5bf80308c0f1e7c3035367802a35da9b2c44d1e114d8e10a9206a6c302dc736535fa28a067c38e87c4a6bb08b475f45ab889a3afa039c5ab00e546161be918516814d6e08486f10e6d4d6626484cd0601406600b90188d8f1b1c19a535783ce48b29aac0171d114d4e00b8e84a6a3005c74b534f802e3a429a6c27b0465414e2c9859720a54d2e00b8ec4a693163c8b9534787a24aca8cbc4d7232d4d162c981c322dd4d0e0ef92a49683064c5a053418b2645fa99fc09f00554cf604f805ca677113478153399ca64cd605b8e6a968309240c5475d8eba1e245a04e7d9cfa02dc7315321868e343a98fd01b032a3fda98cc3191801498e1269262a62f163c8bf47eb8e721faa989c373064d4ba60078cce9db3005c76c4ccd801e3332970c00f002e3322639cc73005d4b6693f802aa537027c94d852b01094b361068298a577003c664529b80024a6a959c1df22bd4abe2388338a557003c65e51a788e2469c5ac529b813e457c042929985b60592945c471066d4a2600b8ddc98f731ec6ee527f81ee03ec268802ea4cf130422f52618276017292ec52709f1494e249833ea49b0ea465a524b874648e629284f6a44701749448062a42f0aac11a430782da0c1a906c6790ce510be8c5842ea4070b7431e51ff8792018a8fbc2cd053147861dd829aa3bf2a4c030443d8c8a10f2563c3a317a62b1a8e4c2d90ba92a7616d85d4946b2c1454e80c314692a862958162943f287c55080c11479471613f80fa943f031c0628a1ea36b017c15c8060a3670b6c0b451ab841a02ca8d2d1a51bc9019615680648fbf046c3ef41d183a2073c14c51a98d1e18f28d2c22d1bb5467627283909c8b0fa41d18b47073d181e32186069bc7132c3314c779bc631dc7224de3889a378a8b5c5290b992d0619c83d116820e8a8aec46723dd453e1b5833e86fb08b41be5149893a0cfa874c4e30b2a4652647c187066532362cb917e991308fc3204c878caa18ea642c2230cea08fc34786409907077c2ea4c81845a31fe273919898f7005c6ea4c79841e07c263bc44d1bc91ec613487b0860f1a8c1834c0982e230222abc5930aad1fbe35187ee88a712e42294b4d82e22d32527c173149d30660b88c18968b142c5a24c6d8b224a6a627c599189d15560b88554988b09a46224c078072301a5bbc17316ed0cae188832a95d30d745744b4996920e7a186c2a906191f660b887d8985b104c6364bf3840e30b217fc3bd05fd11b6352846c8c1b1834633478b897e1e2a0d6c59d17e506ae0d68303035505de0018176976f0dc45db4b71897e2dc2349c0b90d250e7601c839c8d57166c355476784fe1d9a357c59b0d5d0e3e2cc838e8f730c5c3dc47958a1a1e525ffc2d717fd016e15c805a82eb00f40ba4bbb85be2eea5b7c2df16dd1d4e26787528d730a3435c4a01898a28023a4c4250e911c56146871498eb0b4c57c4c73851203ea638c419016131be2f0858698db10541944c6b85ee0c0c12c4c2d8822026437b8c2c98d312ec2b6864a98cf0adc3454c63841207c2630c17104e2480a62ec1fb0bb9316e1058c5785aa07c2623c30305fa08ca622c2c90966031431181870e7f03b4129873f0dbd1e2e13c864a88a703bc229878b0dc12d3625f82791699310e2088c2c9883166c11b4c3f8496258261ec59b0bc2173a61dc5f50922111a61cc3f1176930de0ef91fc96671c245994c2f8c3e31f2616c2070bb5293e1038411149d30962ce803907820e82611c64f0b09307e3278586983b138c8b44c1984f212fc9114b8d971a03ba607c79d0f2211ea604c0c104d64a8c0a64c07877e0e9c1d08b650b7e0ca2600d26d1d2d296e0b7817302da28240128a5a973f14942504b97899a03fa362c6c5173e064c5cb46c58322065c61741b182de05cc0b681b1020a1b140384bff81b614c40b24bf9806202ca02dc05b16e9)) (q (ReplayFast.packedGroup 6 0x48c4618802500462a4c09c8041009e02a402b816b05e604ea0e6c89d113e002a0b5c27f0a9e151c177816b02da0a6415e82b511262aa45538a99155e073454f489384fe05b444888930016034412c41cd82fa0c740e64c3182e605b48478a0a979f30c40f38bcea46305b40b8908f14412e7602a8b9ca3ef02c48eec20d0ba52fa6212940497c32f845ee844d17d144660be8fa8a12f043c847c2af23b9413615a8b74946b09fc51a503d84f647da313c7cd22964554237824b0c4e4baa51ac4c72461287e50f8a349fb70db42c44fd78a520a6a7eace071c7a13a47244fab9f563eb67d684e509ce446a7d6d12109d244627d5cfdb1fae138c7ea4fa99f7a3eb47d584e31f513ef682684e909ce40f27dacfb5212e3edc274908e9f6b3ef427384e31f693ef69ed8fbca8130e5427c52f59d424bd475344a3894a128c261833ca6e7020c9b98086a80f2dd4093472f8e5e200aa02c21b0161500e2f98444a8030b541078298a7ff133c33153fd8bc24fee2dd85b705761a2a9fcc5f308b2110a9fbc4c1158d4fd6260852505354f969f29200937b26f45e585a513714fce2c593f18b0a08640d353ef8cbe134c07080df27db0b5c12d53eb97a648941d153e98c2618fc15a934ca7cf08ec14982d102494f961968af708894f8e14182870b154f8649e89450662252a9d0c1230a56049a6c9c3bf06511d762268eba82ef167c00b80150642364c0bb84710eba1ce48ae4177802e0054190844b1d1a364c18a83e91c8a05dc0054d93807200fc6c9536f96ba052a30cc3490c3130261618c088fdf146c3f744538a0e114a527c6a9149d1e9e2cb87a6a6a34d44770432b86560cb2186c6a5061938462cb81b48ce3164c3384d99802a4dba60bc40318b90bfe2ce82fe9783027c0174ba9850a08d25acc4ef07450c865ac8c170022005c1908d031a024d5c8b08ca30b1a16640ba8d0a8643005c60b80151b32112c5d48bc109ca49e41904c13813e00d41a083f7010a457c298929897833ff4804824926ae1acc70981df27412ea61898039001615840ba8ba91782304c7224bc1a6ae2f047224d999b32365c9ab91611ada16342cc81751b41305e7088017182e40c2959c59522e5384600b8ffb002a005c00892b31c224d5c80352b39b3e34241f892b324594f7e1f4921e96b34d4c1248b590e6e088a9ecc4e5227d4f260a1889aa63300e47224c17a63240ea5d4c003182e39120bbc17717514f0e0ef93c082eb00f40ba53c18b2e06da3f5c2210fd619ca921c31524854e8e1f5921ea73b101c3f14da5802a36925d6c5f117594ce67c480b71fc94c362f085848ee30d1c8844335a2aa452c19a87710311457612482228897320422580172672005c8ae937b0b2e4c34746442f88de10bc8c15397898218fa995c3432515468673a80b71cb9112e2258c81802e3a6a5acc75b0f0e4a2c18f8b5888974d549a98c810b2e112a640d32b09ce466c640844b0b1e00240038ec118823af2640c4e71902165c8d0935099033a1c6408ebea6ff057404253618be2193c308520d8b1e4832112d1710fce08841128672a65745749d153198b2a474a986c47123de46f48aa831f251549ae27290d0a3a71394190c3212329470e273912ea2bb10a48ae4321864245a28c5c217016545761139354a27b16642ca8f64a1bb17842c44771831e4c32113d0dd017e10cc1138770a1bb089c9dc50499f2202dc7f44227802e089a73ec27d04b52fc62ca8b7a8f131654761422797e2089c3c482491d0e0ccc74d47899d0e4ce474c824b0f124f0a63fc031005a085c0d44bf197e2089c00b8e9908e609349e1932b1d352fc65f8801727812fc675293611d3a16645bd47cf84964e6a3cacb6b2316460a3c4c4e5189e49ac8c642f98be24f22113c227017e10cc17c8771802e41223a0c67124aa4372338c5970b3244f217cc2f90e82005c33880170e873a6c2ca8e8e8e83005c17c87410ce34c949ce8bd70ce11d063a080170e860f4474d8771272d1d0e8ae921e8e83005c003800905f215a42f893188cff0a248eb4671800219c419e921f073e125c31b467187b60f9c14d42f9802e166c17c8e94844f005c9bf82270df639f400380090ad217c400b825307a23a6c1f480171d1e3a5c33f91d32481089e1298015002e001c0048e7d0ad217c41138e9b020200045f88017089616547994253802e4ce2113c61b26723a5c2268e9b09ce31fc5b587cf0456089c3c187890dda470c39c810704460b0c12987430e8208f43fe81350f2a14e48e586709cfb39f49ec858d002e3a6c225c4e7002e00543d6918122e646848ca86ed22e2090422581070fc208829ecce7d27be1bec1e883e927b14f7e2198e7d85f2166c73e53dd8f1e11f2640c44d19014f6e2729092a7b316347588ea509ce459a9ebc09f19dd4886910864885f3005c17c53bb849a4eea9eac249049a42529e4c45f2791306e1168c1a9dff3bfc05c8e66a7a7184415b8232a47748ec40151a9847e46a29e8c42908654f3e2f893c8a79b160c8f353cba396046e0a6811b10054f26327861497e30fa42cf8bf085f34f0417c4bf1a496487a17ccbf11d1e0ea42c882f909c63a6a9e3c64f0c754f160f391daa09341247d553bf89d20e429cfc3f703b52fc69df858f273e00045f88e44a78700045eb8e451d1d4f060008bd71c89) (q (ReplayFast.packedGroup 6 0x150e0bd817906ea00b229ec6eb03190d660e0916e86772e4c0078bd685df0ef419442ed8b8e020a174c36124010b9e0f391be84c3098459480c31549098606280c1156106c61d28baa82d72f7c00b8bd6827b1e1c3b786ca82730a243f6411f899a03e208ec10d01f5046633487d50227132c221410d898e13342214105865a0dea06cc4c10535034616b80e102c503360708164819318fc34f4079850a03ea03bc32908bd01ce25d801f0ae61a0404d405180a23f748e1912680a3014489984e91fbd014627284e31fcd013e028827f009e0b5c510405386620d62027c16f009e05b402881731412008c529805310d6296c43680670a8e14f400c807714ca03643be8073020a186c06480cd14be01e400580d104bd0326435886d00ce09fc1ec8a5f00f2002c0688261059a2962039c27f019201cc5318a5f02170cc41ec410581b21fc40b6816f009e0064028805314b605cc504809f014a008c529807714ca21ac436827f0a8e15142a182ed05d2041452f8079001603449798a6102160d6c18c831b14ba1c5453383cf0b4216c453485fb0d05042e06887450fba042a082c0d90efa013c0b7816d00a2014c52d80670a8e14f406683d881b305b40b7804f003201440298a5b02e628240118a5300ee29942a3854505da1aec3b0810d14be041406c8a6b0c3618cc53385730c9504360b7816d10d621b40b98a0900f2002c0688073021a186c12f407390d621b42b5857300e5043635d816f02da1514176810b8c961c5453341058ec21aec027816f02da01440b98a090046294c0298a5b00ce09fc2a3854505da0b9c29e801901b2186c8e587ff0efe0f641988a63019218d43258a6681b303341ac856b0ae6299c2699310819b09fc1988a6301ae1fb203bc5470a8a0bbc1768571020a06842ee87c30e8a005c1ad405380a2013c5ed816f02e605b400c805300ee282452d802317d2294c5328571019a297c6388b530426295c52a80d9020b1c6c3de914481b30bbc176819f0342079c0e08ba0819b15c40b6816f0a8e15140668a6b228a0b6413f87c30e8a0d641988a6301ae18e413040cd8ae205b40b785470a8a0bbc1768171047e03642ee85970f861f143a2871d06b2067c19891810f66298c36c91b101ae033494f8bbc81b3151c17782e70a7a1774038d3230d29014e028807100a60b5c069853502d1014e0388051009e05bc0b9816d141221b452d886b0046294c029856b0ae215cc532807394ce134c2e08aee80a705bc027816d00a205cc504802314a602a40128a5b00a6119c03883d117b600640398c5714ae079c5e6914f178e16242f08bcf0b2603645e2925b1b260e948a68bc881b30bbc17680d90e36491a06ccbcd02de05b4435886d07a2151c173853d0ffa1ef462e8a650b8617845358bcf239611e46368bbd179203441e6407382de05b452982ef05da067c38c871b23d21cac3de816f02da294c1e882ef05ce14f40b9914514ca171c2e18a5714d607ac34a859700e501c6038805382de05b4027805100a62c6c53140c98ad615cc53386350fa901c6233921f00a2013c0b7816d00ee296c52f8331178e2f6c0b9804f02da05bc06c886b10da08fc03886c90db21bbc0648bf5020a302a064c17102da03245fe40d983ce30a203bc05100a70b5c069880d02d101460b8804f02de05b4507807705ae01440b08b6f02d2153429a8053006e05c40b7883702da283c41c92e71425014e0b7817102e628145f491f680a3013c03b816f02e205b45078ae714360b5c41b8173140a20e406c800b00a628441098051016231c45bf854d083e286419d8a1502ce285c198803f023e31941c48a1c80a705c40b7804f106e20e40b68a0f01b201dc0058173140a042c211805317d202c41068a13023a14dc0b5405382de05c40b9804f140a20dc41c816d141e03645ed807700160b5c11f8bf500a600e40b38a170a5614d450e8a1907122f24606810d189a06c48ed410d83ce30aa085c17102de013c41b883902da283c06c807715ce286c0058173140a28540188217142604742a6852b0a6a02c450e8a190676014c01c8331142e0e24632407782de05c40278173140a05b45078a1300ee20dc41c800b023208ea027c113009e04340858138821b043409e8a9b02e205cc1578a0715362a7c089410d9536013c08982d702e205cc09e82fd055e281c058854d021a059a09ec1131536013c0b88aa7027a0436086883c954f043c09e4a9f80ee05c441e4a9b82260b5c54c404f82260b5c0278a9984fe28860698258901b034c2a591c4809f044c16b817102e6013c04f8035100e00ac402800b01b2042c0b285350f8e457a027c113101a425c02781711442042c41e4a2185ae05c40b080d9107b213c428800a901b044c16b817102e600ac13e8c5b140e043c2a78b5502ce08640b5c5350ba5044e0b68171101a28840b5816d02e2203441e883b0225282e10881d291470b54966480d914620340b68b7505720abc54d48ab8426074a451c27f23f6228c011816d14160abc4558a9e941720345ba48ab855e05b454c817d17a9228e406817302da2dd41578a0a901b05ac0b9816d1146202c40681131415228e0b5827f004a02a402b854f02da2a9c554803704fe228c55584cd01f603440e648a388920c6c1938bdc913f22ac454800a91272284451800a82d7) (ReplayFast.packedGroup 6 0x3b045be8007036e1c7c8a58189031a063c0c8823f1a8a393c7b9815d01c5393e7608b7d036e1c7c8aa90210aca001c0018e4f220a111c276852b0476261c06381cc9c9f4a2c0098343178236fa0afc15b00061494298808b03be057c2478e1b000e000c0948e4e891f3b045be824923b5057e001815b0a62022c2988525000e000c70d812902be3e8c7fa848f228213944c44e1b800e000c11d82cf14d5057e2988525000e000c0948c291e4a123c4c484e31fd9056e00380030ac2056c0af85250a6214bc70d85cd041e315c0f882cf0252451c8dd8c291fca126479251bba27212647d15147800e000c0948e4d1c9f443c6148fd09c9b09244b04e1b82be14bc6cac5610ba9057e0ad8ec10aca001c2b0921f1c72079c0af85d50a5244e4223892909c644c20afc15b243e43e42a5921302be097c7c4824912da3654295889b018603ec4264d958aca001c22389712262138c89c415b8aca001c8dd81df1b2a057c0ad8e1b07aa39344e18447228e11c4719d08f1e75386e70d80171c65365600380030ac21494298852f0b9a083c0f882cf025227141ea8982938b393c6148e0882b746ec0ef8565000e056c1ea89c31c9a111c4e2914709c611c47d1815f8ac2365429b815f238731e42e651479d822df48a38d95028201d28a3d10504be451c7cb4e4d87aa077c76084d7236d056e7608e291c36056c72390b708b24e14726415b9c52056c2958d9504be37ec124847112d9056e70d8ec116fa470c4e289e3066211c44d1815b1bf5470e2718e4ea3773b042b280070ac246ec0f38e290baa2b4c29785291b2a393c2238dfb1c8e138c5d751bb8aca001c2b0892107aa175429785291c9e111c49484e31c8d43562b2800721a9453619f8487141d451e1248966a26725b41988962a24f082c0f850d58992130c22150d1867e0cf42968cb987c20a6a5bec5991d811bc61e3832c82b7005c1a183d107aa056c3788d9508ce4a72378c14102ba054c3788e0882b70f541e8832f08522df46ca815b1c66434414d836f197143461b98cb9801e32e26cac0070ac2244606f80e30de609fc8e4825a8de7001c06f930b01c5056e1e8814102b6053c3788fd90de6132414d836f001e33f2379c007065a0e9420d829b099e1c5c1b8837304b60c0c17d827b21a20f1c0e986f3122207046ca46f389ca1bca868c561240e1a7c2e650cb9e76000c0428013001e4f5c6c850b78aca001c22185250889425e2b280070916487c2938446a11f005c7bd503d82823d8c2cc8565000e14ac0ab84471e4a3e5c378c4e502121bc42ad4fdf8032007400d893d1182160c0d54fdd8b0206aa62cc42b18b247d27ebc1ab0006008c14480f303520a6c108841300c13f0e00c819103562302788c41900bd3c264ff89dd0bfe2562781c56504720a149e94edf800e000c4c4810303993b3620d841d0b0939160d584d105124fc26cece851d1633047498355032a2332636c8e311ca15b44664c658422069a068c0d102cd3176003800302ae022c09182cf189b0ac41494c3997760b7c24a81649863001c0018fa9178a049a600cc011d21303600181d7055a3032615c5a103960ebc5e54c2989d22622606c05f04260752605c017213d1d763ae8eb48b5716ac85c4c078e4a1bc40834bfd84222fde15681d297bf0a24001806300be08445eec023034d2f5e781822d1d992f5615d85b3179f08540ea4bcd9dbe4d9477d4bc99d9e08b47844bc79daa08b47884bc5800e000c9f34bbd87fe0e241eb4bab855a049a5d0c59922f92e4e93590d497133f0c2718fc49707001c00182ab27cd2d765ae81c31b660ea46db4b5d9b3a0ea46d04b5b9562373a5a9c991131e17ec4c24b4991060c6c43f4b298052069a58dc0171f512bde021804511fd2bbe10a81d295d300640764ad1852620f2563c19111912ac655881c121960eac85b4ab1a0560eac8204aaf9cca3ab41248ed09557159412f825905b218ea488c1ab11722444482856511de18542ff8a651d2e065c7814aa99a4635841258d4084ef09dc2b7864a954f081c04d4aa58ebe175254fd21f17ce149c14d4a9b829e037a535c125055e0a4a534c249031a46ec0674a67857a04ea532ccc1198e08b46694a6388260db41944a618a5a0ca4209808e94bf49742234a5d8be611640b54a5b878a023a3a0c4e322cd19c633892550e8216448684a5983ce01d223bc83d08ee263a52bc84708ee24ba52ac3d5072505ae0b5844294a746bc0c44997932a265c2b4416b82d64f92451c16b114503660b580d8944305aca004a1d82d64fda50dc16b27d528660b58ac6942b05ac7eb4a1382d64fd2508c16b2079283e0b593ac941305ac8f04a0782d64c62502c16b1c8907460b581d088b705ac22d486d82d6301a435c16b170520e60b58b88901b05ac57b432b82d60caa3ffc16b15a11fc60b58ae88fdb05ac5a4408f82d6023a31bc16b0c6d18160b586048b7f05ac2df473582d64892187c16b061d0a6e0b5829a853305ac14c471986ba0edc19446eb807a30e2365c6a3058a1afa364c05917ed0bfe01e82fe8a8700ec0ab93068677037c13f80fe86130d8c9294305847224e20bdc4e3072105e640c8187102905ae19d816b060a05ec18481790056150c0d44681809a041a31cc599228d170601e8b5a872716541c9454783821cd22a2cb5d0289))))) (q (q (q (ReplayFast.packedGroup 6 0x17e4003828b050e0a04146826505f60bd41548329067a01dc1ec88e701c21cec426885310ae216c42f885906360cc47508f770492438a473c531093d1cee19e8329000e038439d878d0fe627040108cca8e770cf419493e10f1a1cec3418b7500aa22043ce88e71383231406288da8f3b240c19889088f1b258c466899f018a1d2c3c68d9c87b30cf4194800701ba12941ec8b7500aa1e743fa893184c24f8444088cd11f6239e0be8d9c9103239c19888d51102240a473c8db12122206010817d19b5098625287f50fe609823fac7f512da0304456479d800e037419e8329109a214c42b885b10be216441d831b0662031c7bb43d987b21dee149838487b30cf400380dd094a0ca43ce82610fe61fd43bd83d88feb030c062889a8fe73ddc7c1835519c909862528261119a267c3a58f31032233923cec33d094a0ca4341873b1b3a0984466899f0e961e360c88cbc8e771dec19888d5135e1cec4e0477b91b6273c4da873b80420c6c229468390fa221c198888087b30ca443e8b491dad0e16003800310790aa60ee865d0cbe17e400380030ac20a1c14682fb06060bd4211829b016a02cc1c183850082019c197921f06320cb429285310a5e182c1498129169604ec2d08991127220f415182a90ef60f6434187f30fea1dd411e923510fe22041ff83b487b314fc28483d9135d0aa6151923f238e1a0c91a850910fd0776329865d0cbe17e4003828b050e0a04146826505f60c0c00c802b0062108c14d850f0e76182c3c681dd06f60c641928459138a03841548ae50f3a27ac43388e7018a12cc3a580ed030e1b7c4988701242601ec03388b5058605323cec03100560bec18182a313861e7442b88590a120ffc57a8a310d060ed43ba87f2946316842d185a90bde07545184af58082074c5ba8843009a20da4e1c2fb0606270c4da850907fe2bd434187f30eea0ed402081d316ea2424026888695eb0bec18185a10b4616a42f781d515e91e760b8801904ca0bec18180c509661d2c07686e10dc648fc3ce85090a1a234443f818716ea247c04f92128f3b1a943ce86830b4217bc5b289af080626e25b2c3ff0812271a572c84d12ca25e44b6896702e214241ff86a5054612cc3cd923f0d0616842d185a90bde075457242a98a1e001c001856105f60bd429385350a660e84149812902763fb45b2884d1232259443c897912da25c444d850905520b1c0618b9a96cb001c001812916ca31827f6c07f2425318642388751262249c49488950552143406282c31737040c5cd41dd806200ac211829b212e077422f4c459f6a26225f7c8c51c7244644b84b659192061c7da89f310c231144f1478d806200ac211829b0032099449a8849118225643c6837b16ca245c5f7921f129614cc622895c97df15845bec52d0a5e17525b2c4230ac20bec181921300fe027c0ba834103a6482429785bd16951e36352884902e224d42878019000e0c941b184591282271428480e11296031425980ed0dc61d2c3ce818707fe102448b89450b8e254a3a5cf451ea211bc7a4473b8cbe0a34145802b0032194c32e82870502099417d82f516fa2d9404f92130e961e3439d4bd9907e061c423478d8082001c001829312720a8437e883c8e7717e439d829312711cee01580190f1a231441f88bd10de05c425c82c100aa03bc45c86e124b20a7c0fa873b05e208bc5ec824b17dd1e363c6884d106e211c0c38055108605f4742478d82e212e407786e124b21cec3c6829f18c238e40c38e9f04523a123c6c23102fa31840fb878d1c7323cc02a887898c323ac02a88748f1b061c160878c8e970104015801912d2251c46b885b1362248c0b881f7030e0b04630888300aa24140be829f182a1d2a630c2a10a1604d45ec91c718c12d9632e828d051600c401584230cbe0a04143865316fa0cb41bd829b216e159430b85f90ac2099417d830305ea2dfc0e98b7516ca0fd490f8c5d0a4a0a447f688891c72251c48288d71fea2742444c87310ee21bc4448ff582fa30c271cc0191192005471c4fed865a3eac4c44b7d800e00c40158423053642dc00c85f904ca0bec1818fed16fe074c5ba8ff506320d8c5be89c501c240f44e78969128e2414865885aa07b001c070903d08a621e44398877110e432e0be80c51ca540f6424884310be05f474c92831d213fd62b0837b02ea0f2a7f6c02b003217e413282fb05ea010402c805705263fb446b883f118222e4437829f0df93fb64c2887b1c73141c72786fd1c71393e15282a115c138e6424884302fa1f825bec8d7107e114c43749c58a62037425247278c121a2a247c219098e0a2414d85e70351057e28e852313d9056e2ff82730c91045608a83f9022a149c29a852d1d82001c001815b01c6037c0af827f03ce096c16681291389056e0ad8e6682bf001c12f80df0de609fc12d82cd1235056e08a8ec102b6057c393848f07e643e2393c1e707e638e20afc15b017e097c2b28007022a14b429384471d82057c124848f12da079c2388e4682bf056c2b28007022a14b4293844707a23b045be8e29220a079c39392ae82b70fe408ace4f1fda14dc0ad82491d822df42b081150ba9056e0ad8fed02ba057c81e4fed82be056c001808b0de6432c001815b0116077c2478e4f82b6393c001856103be2b4c0454e4f82be487c87c902102b6) (ReplayFast.packedGroup 6 0x61c4cf84470e9547de03380070006099417d830300f61784449868903aa05344d588fb0e020a8c0fe8746a28b000c29b85c501153f7e2b2800712ea432c90f80e113ce0314417862313f614a4223874b0322092c79647bb8032091c66c81dd050e0a04146830310923f7c0108817127a02cc267829b0ef615ac3dd857d12a51eee2878945109224d42b085d7040a100c865894b018a1744033807b112e177416187bb02991dee267866327560e0a123c77b051a0a2c8f0855119b207740018561050e3fd44a291f7067a24f41238425083e254c2c4839f065225042b88d4d1aaa356418d93e10712251c998894e848f0a34143828b23c23fd442491f7127a12f44a28281126a15441fe8cd903ba099440b91f50406484c03391c90136198c39d86cd0da21b5430d91e90dc61f0c0769145048e254c8e685c512b947de1468287051647847fa8849050224d42a883fd19b2077400385610846108440b8953040647d421685cd0ad6198c31880e1129603147bb51f5902e25140018917010e061c0368ca4885b484c033842ca3c300ac21180308ef71dec211828d19b2001c00182fb05ea0a4c40d801b10791dee1468cd905f60bd43bd51c98bce16223bdc77b00420a4c4be51c590b200844cc51bb908e006c40a5147909a24c400d8423103144664ba932d103143462b085e70ba1349e68c8d27045a3402865c56120e314bc2e6503d806229927c7cf8f1e6608b47b54ff583ba2992676c80f0056235441f88c5000e000c06e888f010a03040358c9e99b7336c670822d19d93de62b085cc99cf3da42378f6c999f15f42e64bb186920d447bc4b658c4620be7b98f3b045a3e820eec28b05f60bd40ee8cce8cbf106420a865d901e0fd600e88cc85532344471880f0006158403088b90b76011c2d38c9a83bb20bc15481dd0ca6197432f828b050e0a04146826505f60c0c5b283f507fa106420a841719ce1b245d886c91032258c4ba8203097a15c4687817d11e64a0402081d29f8709341248d2887eb001c14d85350a5a03741fa884d1076217c0638d9c87eb0a6c29685350fea36747bb801b126220641c183f501653dde7bb8ce89b3b36745548f7799b6064c66e4d9d9d262e347948c31832e3d2a5c6c1911eed2d96003893510922d9414d85350a5a037450f894b0c463d4479d8fc319dd2d9620c8415082e1b2449e8b8d12a520be15481dd0ca6197432f828b050e0a041468265105e2d942b2800705361cd429385350a5a21a44bd80dd088e1fd44f683f307061d2c4d680210e76092c6774b658cbe0aa420a90d116c92e362b88aa896cb19740ee8265051a0a04143828b0cbe194c154882f19ce194c154841508260ca420c81dd0cba0a043648bb116ca258a417c8c5107e230447481710e6a172c20c841507c2105c20988bd101e23344718329058207e425e801d16921aa45548c3104522e32154c65305160bd4154850f105e235428f869f11d120be17a828d0502197432981dd0552367432f850f053620bc81e851f1fe940f65d889669feb0aa4140865d0ca6197c287829b05ea0a340ee8d9d105e2ec434f897a905f008400d8ff50a3e144c4178423135a268c63a897c905f20d44178c7510353fd64cc8423104d3dde0ca824b209d3a4e98f8191032e41c26cec50f10b2147c34f88689a77007c42942a98552339a5d8cbb10e75342e74281951d25339e14682fb05ea1dea154c2a919b30a2c17d82f5199f0a4c46442a9999e0aa417d82f500360a4c40d4cd58326342a667c1dd0ca61974145828118c223145d88cc698c3330c668819319812ec65d88cc2986334ec1a38d3c9763092c66a4b9b8326346c1a38d1c96cb1b245a48cd10326330a5a4cd092642341a39dc73b1a092cf617d8b3b85ea0a4a572c8d5119a0cc446d46c98036008440f430d99e2339c6148cd88553001c001828d05f60bd4568865f0cba077415486c9067a194c2b28007050e099417d830305ea2b940ea81d300aa4c740208293061a182c85b8443088a129c27c80bf020224e457a80eb0dc2471c43d812d854204b257ac4b9097a266a186c5a10bf22644186887a95cb0aa432f865d03ba1b24329828b050e0a0417d82f50f2928c690985d08f2b0a4c49c87951191286e3f08d3b1a7a0d1c6a047e196760d441aa90e28f2b23dc4b0897d02fa00846828d130496340239dcd1903263502364c4230706425c14d43d9917a05f447542a983ba194c32e865f000e000c2b0828b050e0a04146826505f60c0c17a82a9083e1b2414d80b50166010402b83d90e76487c07083830fc214ac03d815707460a444448e4f0f2a249c490891d1252270619880508f2b31143ca8931030e270c4e08e58938709241258e669263231401089628f2b32fc37e8cc719aa333c3ca8cd68fc3077432f82a9083e197417a8303051a0a0432980b501661cec90f8383000e038417d828705161b2402b83d900820a6c2fc80030ac209943fa89c30a52286c0928293111224c4900860b13221f844a793e100a11f8628692ab0fc124c63fa921f1261270e20f85650ac22d2c54883c70b622ec239dc29b000e1584298852f01ba129419e8b3d16950f6614d80030ac2212441f884302fa0f6429283a3186221821ecc859109a001c90f80e110be0e0c429833120723cc4126901485530774329865d0cbe)) (q (ReplayFast.packedGroup 6 0x270422386410cc6091c2ee884d126215f423245dd8aca19042ee87f51076031c42f45dd8bba198400d884910d22d9442f4661906a20b45b288168bbb00641818fed0166283c2ee8191030e3cec4998623124d17763a58f291e823d3c116894a88cb00642b08303109a006c40c8a910165091e0ce854b03ba0a0402c85330aca14b43208663051a270429a856105160a1c123802b00623fb42be85ce848f091c11e8d27143e3372123c84d126a1fd466d419d80b20a2c140828d033a21342168931048d10b626784150535091e1438281033a24d414681dd051640f20cec05919b207741458287051a067414d83fd0832105420b91e10b12067c532881712a6091c2b8893c848f080c691842d0343061c48b419f8d9234ec402419d99b2001c1458281051a196426284cf0cc203840188d9d01ce3a4c08dc24d23f1039e7e1873a80b333640038281051a091c0ce8059033e039c39d811b053619642628fc301c23dda08dc19d00b23364073873b033e091c0ee828705020a342a589c113e63ddc19e82491a4e347442493e1018214c444b40e7833e01640ce824719b20774145828705020a3417d8303005600c426793ff0536186c287836b0bae481c34c8add242601ec033809f03a6046c0738859139a240c45386a3053e07f460440e784ca039c148817101820682148c869108620ec35182c5239a0a7c0fe816d23d5039e033829b0a1e0994365817101ce068645b88910d460b140d040e78586053438286e301cd046e424894512ba225c16291cd0182046a0cfc28d050221340b88287126a01641238cd903ba0a2c0cf802b0062133c9ff829b05220dae2b086990b990a4630d896704ca0bec18192070d322b744bd921300f61a8c04f889b03a60b2c47981a1a39a0a7c0fe91ea833f0a041438935033a3fd202cc19d048e0774145828705020a343308657053627040cf80590afa00c411e817994ca24d202cc19f051a0a041238661053627040bc8657033a33640ee828b050e068402c823d8f764b1c67740598606091c0bc828d05020a1c14581dd19b206743308657034202cc05a829b0ad6099417d884d126a259c4ba805900f61dea0d0d2c5053627042878565000e000c2b082fb06060bd41ba85d10b9a484c29785290a6e019c04f844707461a2c14981d3079604a409d8889070a264472787f50d4a08f40d0893512e225947c7838912cd08f610281fd121d06863448c091161016649a89751232081460b87c30f8a08f438e81a102fa23cc0e98059008238e44b282a10a1604d20cfc56b033a33640ee828b050e0a041468265052224d44b38d27006215f44ba82050806067c38d87bd0bb90a460bc82470cc20a6c32b819d03ba001c1458281051a0bec18182f5052200c41ba836b0afa28c44e28465216d28c614d8a310aca001c00185610b9a14a41d18447052611740948fb525ea2742568c5610ba128c62b08ad09383001c06e853101c10a4600380b31a323f0c66e815d01b905e612386610536195c0ce8cd903ba000c145828705020a3401581791a32349c49a91f51f86484c9bf8cdc82f30a34145802b048e198414d8657033a159400380030ac20a0417d82f502f202145c6853102ba055c295857d243e0a441d18447061a1eec4b3896312da27044b847bb9f8609446a2417999b20a0490981790502336490987bb051a0a2c015819d03ba0a1c5188935123201b465b8ca3045a32a2518ca6523e91eee4b3818712410a8e5ec884c833b091c66c81dd051a0064151829b033a1eec402801f10a627cc2be8a31171b000c2b0808515a314dc2e64a318ac228c23ddc24705460a6c0ce87bb003233640ee856105020a3436489f30cae15f4838801b103215940038003243e038441680c5105e188c41a85290a6e111c042874b2426061c8dd49f38cc61f261c187c1892e487a151c01919b207742b2800705160a041468659098a133c2658661243e0384900844305461e36010878c85473a4c426885b171a4bd20cec00700060a3417d82f515a20c0c1238019016606742eb90cb19b2081405a87bb03ba159400380030ac20a2c140826505f60bd40b8877b0a6e055c295807b05220e8c223868b05461f043e489e30fde27ca3e4cfb503223ea23e0c04112f624644bc8bef05921f023bdc5d72196336410286a90a1e019c02081dd0aca001c001856105160a0417d82f50b9a14a434582930746111c09482a30d12259c4b6889b12e22fbc20184b30f911a263548007000630240e642a3854626420cec54b0606091c00c80b300ce33640ee800700060a2c140828d05f60bd40ce86630ef6186c8e286cb004224c44d39207228a25f456e89ad052201ec16291cd02021a2444946cb80ce001c00182fb05ea21344319145107a21a48fb8291058a473441d81010d1320043848b8a833b143c1818247003202cc03387bb19b207741458281051a099417d856b1fbe213442c8863228a21a435182c523ee20ec0b685e10d1207544338843054605f40fe86cb0e8e1c6c8f48701033a4734128814ca3ef159400380030ac214c40ab852b00f60e8c223886117b23ed27efc6570606091c00c80b30f7633640ee828b05020a340b880211fbe15f449891f7018a03044cf8531114147de8a289ad058a1a8c19e850f0aca001c00191f701162474298815d0a56) (ReplayFast.packedGroup 6 0x1dd43cc41af8322064c69a416f8eba16ac86941358c12186c321860d0b5a17c42fa862d0c5618bc35c92fd0b4216c42d98da10d160a7417d82b1057a19ac25584cb099e0c9c0b781af038e04d459786fd166110c67658ed1089a3b1209acbe10862136409a86fd86363b147708edb045a49b2301ccc906a23b5a09ac507026a2bac5248b2b009a40f49554135963a141c34b87fb0ffa471c37181352556013451544d9966a2c7c34b87fd0dc64aac5224431950210c45458a17247629fa218c503080e2a14351851b0d860b1453e41c797c20af4158829d15c2071c3e584d9162a28fc5838b0f009a4aac9db8798838f2c4c53c8b0b0a0601343cc91cf026906be0d781c7162d06be5418b37148e2adc0d78b6324762cb20d7c2710a1601346018019035d05be19382bd053a19dc0b7860315e22c5c56c8a8d149609bc0be84308c070ac43018a2d1589180e15e829d15c22c4c55f8b0514f228f43018b0a82df0af4158829d0cee05bc57081c717c21bf43e5ca7b14ea29cc351851b15fe2aea37ec4d9162a2b0451f8b07161e180e026826900421bf226cc5070d46146c57f91cb0ff61ff48e386e309b24aac09a804d1601136651c8a37009a4e3a0e3ca3b162229dc5818b19161205c428582c50d46146c55c416f82de2a0c5f08a2d14de29c453685030d46146c5618ab882df288c26c8c010a0e28b4565816f04ce09c4512416f82de1a8c28d8ac323961fec40191c724e6071c09a44d989b22b5c56d8acd0a160134351851b273913660b781fd04de05f42188a4d0fde2902218d1f71d363a5c74586030f961e1c008843116d6136412e4a2382de288c5148ab7145b30045eb819325e928a65148a33145a28bc51586a30a360b1455dc5031573101c3614ab795c648ec5794a23957a2adc55d8a23157212b491dc69724764aaa8fbce911dfa08b47654697858a1a5a6dbd1f708f5368617e868a8e4f36dc6e681c31b41182639386650c1216b62b485ad240e0bf4a07472786060bec90385ad0e4e15a262cc40706363162561c2c51585317e18d8c5e95ff0b1457f4c5f8a361a8c162862318be1b0a9c7c40717c21e64281938e8fef1a8c3fb540f8d161a3430493368b5f16bc3464a5b901a149452d540d89861314986540b8a9a15442505405876e0a6a698cd310632340c74e8d3503560dfc0c99403868e2332a00c5270a56022a9fbc45928050bfe17f803d08b60f7c3ab53f589160a6a8efd1df00bd4fc620a842301094fae1ef839ea7cf0cfc19e8a6325054f9605c848301e603829edc4ed0d111d062ca8740a7af133414d42478072091a9e9c7550c7d32e61f98cb8a75b16541ea8740a463106491853ab88fe0a6a9cbc4e90ff14dfe29284f8a6cb165c8ba533189e2111a991c2cd05ae048a650ccb1193e32a41908ca0a643165c13151579916455c902531fa5524c6600a801119254aa6664800d1afd431e27384e9218d445699d9114a2cb0ebc8b247298aa21ca2143d21f25520a1a985c20903aa4c740e953078a564c3a975c14108ce038a973c491088e110c90f8be70a4e2da414d52e3a5ea064460052cd83fa0a7c17852c789a213342a8920107954aae13580c501d54a7e16787fe96af00945ab4a118556284294ec52708260a6a945c4cf0ccd4a0e296808ea503453c95681db098214b4531829aa4d70d84248833ea4c7132c9cb5255878e496a923c2f305fa07c291fc5f50886120414d523596d24802918c07f235530b6612931d0a4e0f041778c2d065a4896264829aa423082c90881a689330cf490f835f09320a6a8fcc41b070547de3c887fca3eb016412a863ea3bb00c4015842306f5471609282d1024d46ee2e88db50b99437e2ca90de968f121c5a3512da3763e44249912ca377124424a8f7e943b28742225145814a0212865d21f17ce1cd2861c52709e541c62ea921f0d1e4b8a5abc20d16ad40f69288134943f0b7c50f4afb81a605a236bc21904fa0a6229fc5070dae04c229cc069058e14e429f8afa9feb009407e410b8802042a369c1710a0e1b4a139c5ff04e53f7e03e8b6e9f1f148c03793ca8e5f472c39781ea9c9f0b0c290814c9b93007413584bd01d9046e4e1811b1ca936d616e869e97c716dc5f185ba9b3b130c14d4d3b85620a62693c317062a336e29484f28403103c25e8200808b01146494889970a1bdc4444cd9801214d429680de93b70a2c14c495792ae25242fe89da92af18042fd8956982f12d418d91f2981315f48f3464d843647721b8c371240109ce139864c97df182c3354ae185760adc1588ae080ef10d403b4bd98d3e308c3434b8d8caa1a7a5b2c60b0ccd12de060826b01d9056e25b815a8a2310ac2888c0e954f0a3426991d685a30b440b44a3181a6287e29b816480cb0abc03249f389a60a34333410b8a32042a4e2c2d30d3d22262088aa68fdb22243f690c3039636d2444d0371b3e071480347ed838607046e447bb84e203ba3bdc4c705351c7606180ec8d97103c100c27104011a262fa848d088d156620985588ce70aac16782988cc745c43c287e7044210c430086728cc3178498a45dd8eae06b42df82ee88cb115414d4287a33e284c1ce42478b3e0efc3f641dda4c64bfa0cec675036e1a3c0ef8adc80b30a2c1438281051a001c2b281dd19b201640ce854d0a96149c29a85330a5a))) (q (q (ReplayFast.packedGroup 6 0x1afe01981050536080469386be8d8b0c5c18a85ad09f6262a2d6c31706220c4c18a85ac8d87080401981050b8a0a6c35fc3110626182426c91dd1196065c5cd4609862e002418885630626001418a86410a621494094898b0b5b3eac1a380508b570c441898a1a840300cc1898311020a0dec4bf41058066133c4bf85ad0b56080401984cf09a6132c262854b062e0c4418a865d006218241ec86bf240e16c42d9810509e6232c362817d1216240462c890c8d7f0f6400480e1042a083c465817d11ea2114476890b018a061c72a43d986220c4c3dd8b4907b22102082c3110626241c08288d88c13182401945ad8b5608042d6865d84320c9a2d6c03309a6183442584cf127e131418883130062230c0108b490b5a1826262800927de097a2d6c84b118600844a6800906220c4c0708937018a2e6c67445ab840218340198009099e134c26584c5062e0c4433292fd05160a042d8803101c2126c49f894d1292212c4a1893711860c6c06292e319c5126e0188a6509360f64428449b862e0c444ce8a2d119d0f6601088ca8403183401984cf09a6132c3288659000a4bf42d985b1062e0c4434582bd00c6066c01883d90e920114600816f038206ec4bf88511276080440e4045806222144ce885d13662364415802100890f6618b8311120e23c445d92e314c908be35186c280671834019413587da2d2a04ac5b1079100ce09a805903362f540198095045e131426584d3099e2124421883f067e48044298031020908be02c822e812b016404a822f8cd21a6414d409580b2066c5ea854b098a132c2678095045e19444e288c8812b0394267803109964804262833f012a266c4828947020b05f43dd409581ca133c01884cb2402131419f80070aca110c02c80950cca4fbc12f878d18c1025607284cf0062132c90080070aca131422186330ca20384516829125ea3ddc49a82490e7500ce09a8059033615940038033012a03941ec81050996133c3288443067e4804018822f052229944a3893d18022e6c6a6933b1ab90a46900802125c6266a117d201000e15942218bd51172230446b88cd180205bc0e186fd179a16c446841058aca00cc1ec864101ca016400385610cd62fbc14d8105041e08bc63541058aca0a6c320817101ca066c5ea8561240e1cf42d085b1274a0b5419681050baa477457a83f917f20a4445c88c111ae203c46d88d1119a07fc2d643d981ca00cc02c819b098a18d43358bef053614b424b853104c216c4196810523ba179439e8add03de2fe408c82918d92318208cc0e50cba33b204ac1350066046426986b90e2a0a6c24d8094823304d4019805903362f544248843107e05f408c820f043600ac1488635012a19ac53284cf033d0a46015883f00b2159459c864105461944680829b033e125c1c14119826a212402c819b107e09bc019861b17aa15941ec8119167219044268651053614b4298829110b10466434861b0c6a046428d885e87b304d401983d900b215944e08b390ca20a6a1ecc03300b2095c14c82b10709066e10c81a8812b159401986410c362f5402c86510c160a6c2878119017e095c39e821b041e025440b894b128e25744248917095a1d9c164889716f23e3c38289450f22149c23d842b129d025639e820f0432086c0f980bf0536143c5ea8003012a24544748933106a21a414f817d04de05cc3b38083116e0b1c5bc80690e022f0c3a340958d461cf410c821b05fa07cc05f829b0a1e08fc5ea809507b223ac49388bd12462054423829f095a09bc0b9876701fe225400c802f05960d0c17886bf0c121d9438d814d08fa066c0358b3e812b1a8c39e821b05fa07cc05f829b0a1e2f5416485ab0ece03fc00c804f012a09bc30491ed11222de4409460984de1a8c38492cd052623da04ac21904360bf40f988b90c12203c447870700d21af404a804100862dd4437473da40e1a1414c4609843608644078b79111d16ae003829b0ac208be56980de8233016438a825918d621244348843057e0b5416b81a90d460a7c423883b107e07d40b691cb04de47aa019cbd500b2159400384d90b561f543348665181204642a584ab27de17e412f80330b8e0e24117885f109221344348843108e188c14f81f517da1fba117c25f17aa05c41178969120a273c4a389e112460a7c0fa87ee845f05c412f833f17aa1e6c4f6890912da252c493829f04d607d4304811b0e7a08ba3cdc17104be2f543e580c511e6246449a897b053e07d416482710d46146c178862b24b225943cd85b125ee086449847cb82e2097c3a5879511e6246449a897b053e07d416482710d462e3a3cac9c31cb10e2612f89ad12c6214c4cf80c50c46399a019c25f0aca000c2b082610b620e7c27980331346265c4cd89631332214c4cf8389085603147c540338006158413085b1073e0cfc900803310b6217c430885710b20e2418d8331222109862b08b4a8067097c5ea868504c20bdc10d821900661e52130c25f067e06a414c8add00620b6c13087f511024f823ddc6cb16920d541a490348f3712e43dd475d83ee006c98146cb9a0e40a40ca8ff88c5f05f4660462d992a32640c98c968c57101c2818c168c131a8c16486be8b5b011c28184070d961e6451387730d46146c3cd45ab8c16378a26cc4d3051a19a2193c28b0351071e28184b50a92) (ReplayFast.packedGroup 6 0x26635e877f0f7e02641eb83af188528965de84ff2509288e00c888894370f940018561010e10942e840a787ca000c0f680a7010d285e124902103264422501d0f908e244124fcc5e70b0e16141bb81a693a71c543b349c58006082c0d3914503e1202e4e2889500da202a4e2c06f00d620524dbcf451e62064c7c149a5823220fa4d0c0591341268e2128059133a2b540cd49a18afe066a4cec425084200ba4bfce4b21ae079c48c495da002065c84c494f918a031c44749439ec63d440f38dfa927f000c0418419011518b600f862c8a03140427f887e9277158420984170b6d24ae10681f0921b40cc00b911292031594269863f000e043419f8901045d242e1a488cc920313349008901120f1cf481c4901899a48042b28007021a11c447ed04b11f3005c88f474b8e9623e48458471212923e62398479210d23c6125825119cd23b608a8e4091c33e5c1258f6c91a70da486548cf9eee234c46747678ece1fd441d48d3832230c2467cf771e52065479b43559e06480472286150b1611b447288c111ae23345328c010bfe2f5c1aa8ee0835f06bc68181952015232e2c584210b0d231e4638195032e3832463ce1503223872461ce9d04963d8a45dcf1704963c92457d2f3139d17b61bb81a30bda1622449c9930c3a263a442ce8d045a3bb21e1c36f07860ca2440c61d0c4225ea438ca030c4625da430c33f099e2a7a42ec4250b9921568108017002643b46c98dbe90a304547c84845818e261a420c33f09a22a7a415c0e325221e4225ac4ad096a267a412c4af066210049ee874e8b53169c2d489f890432f2474a481d883200ba25ac4b5095e273a408c3e50535201e1d88b5d0c5a007c40947fb8d521a9c4fb47ef9e0618523e5c7bb0f96065c0c8907c8f9735343cdcb9b16911e46166825a8f1b067c7bb446d98c211b468547678282119c3fa80c710991d96291862a8ea3149414d4749899e0dea39ec017222d1c6e269871501c614ac14d46fd9f123e441ea8dfa8df3188c6db83068d930084362c6cb1a9a064c68d46c38f1612fc35fd26901d51ae66b681c51c2d1a5e1de82ef09920cb2332cd89045a35da329c63316a118be9a98ea08c1315c49af41358a9a167c09a4603806a027c9b945b386c2161426582e88b5b0d849f345ab810a4a640434509862e17d499b449b80022972236c191032e3aa2117ce5d045e399a22ece6507b23982229c19717ad0f662268e5a860f188c34b42818a964c9a133c27105421be4098422f88de398210ac03f09ed0806300846c820b146c1174045808a04142828507151104160228a870a1a2d82022c5030a12142c54740338cba183401980090402133c26984cb098a041418a8311012a085418b80050062011410d8bf9016a018c5338aed021e2a6c133893f11fa233c4ce885513422694449817d018610ac79a42678066080426984cf0062132c18a8311012a183410a831307b20804019831109a6133c01883130c063b72022c20109a6133c01980310c1a132c08283150622025410a800500c216ac9438045060e099c22e828084cf00c418b831104ce16b42fc88c30dfa234a140c2810cca17e42d688c310222104438827108a5117615886510d15080608282b100660c5418880950c1a085418b8313000a0dec32e845d0d1617e4100802f00c2126c3a89287008a0c1c13385b32621099e2d688c31022231c420887104ce114e00e84528b670414158868b0ca61a3416685e50e7916b618883130f7616b45cd8d4c8b5b007c0108806893700bc158868b06220c5c22e849b0ca603fc2d5c00500c200bc1888313250e011418386bf0d8a0c6c5a4801f1049126e0178311062e117418984d9060e0f6635f86c50f750c1e017893f11fa233c410862f00362152100c1050562080459d86688403086c14d810505621a2c34680330ac6194c34c873d059a0b3c320852d15b90416082829b00660c541888095062e041422e83d90cba08543068201205223e449d817d1195080624d81050cba00cc189831106f616ac017821b0b6619a434c873d062e11741008315012a08543068009000a157c30482d505ae175429381290b5a24ac4a888e1136e24344e988af13ea07dc14f826f080e140c25a83068b57041424d85f900660c541888095062e11741ec865d04020c4c2d586c9047e1ae438d86c316911c6e28783110e3634bc1998d528e370c44189819706a223644698c5318aa18aa364c033062a0c4404a8317020a11741ec865d0c121ae66a6800f205116ce01983150622025418b810508ba0f6432e82810c123b7224dc033062a0c4404a8317020a11741ec865d06260dec30686b90cd64774140849b0c12252446192e31a991176305845c87b3041432e820100660c4c188837b0c1a085435f86c507b219ac2d9821b005e1eea1ecc28d07b116ce082920705361a14019860d0402197410a86c5062e0024002855f062a19a439e86990b66288416b85d50a4e04a47d489b70636274a2d9c65d00660c5c2b183150c12190481f904720a21494271898a842b08542d992068d8b1afc362817d12920c6c4a146c5920e0c6c48046bf91b20c6c469460980660804082829b0d7e0f6426c86990c111b0e188831306a20d5481243d986220c4c8ee83d88d7f041414d820100660024002855f0d861b1435f8ad30251)) (q (ReplayFast.packedGroup 6 0x2a6a64ac527281131e61fb833c98ef0ac43464c6d899218da630c64f0be2184415b93ce98b318fc297863c98ab02dc06f4c5383ae084496840278846009c8c54c3183ce0f540c491d1071d30ae12690809833190431e940b0a62305e262829a980f149c1ca84f301765022601c2db05aa0372147c239051d2fbe63f8a518b8e1612434c019003a0084918899b101d20ee14182328ecb2cdc41d885310b62944434876510ad2fb6135827912ed06fe0df927281cf097c41d80e710992f8607388a097bb301c0db4bc3a42608ca4d7c9af114a01ac41147278fda1584001839f0e4e072c0e28bc320112246448890300d6204a393c56100060e7c3f68b5d0e4e0f544d74bc38b2245923eac0590fa92ef61678c788d731ae45bc81c31ae11b8645c88fb0dc2231c3cd4b9b846618525c7cd311a5d2de60e081cb1c452cde0b68171107517ee59b8f090bf625525b1d2bd03512d861ca83c894db000c2b0829b10ba2cec536485d87ca21745884b3b859e449a583c239160e3aca59cc44509451efe35286a713fd039e46780e701823a4c4328853049a09243df4b378c023c2259ac8f302fa24d2598c02f133a2cbe052860894db173c20b85d4920b1064209841714d922a6291814c853f241449188a912d2216c4ec89e1053e07d4161861f0d4e306244bc00701ba225c49a894710922cb6060845c8ef700bc41c84190ef52cae261842305352c7e26284c70c7a03742514b1d8356319402c8584963334d40f38cb2962f292c6364b15923a24bc2b988bc9627130c26281ab18ca50342c282fb179d2c4604283f910212c16242829a9243023c1e5489d94961b82441c30301fd21fe0098d0e9017202c453882700d2248243ec89d103601a448d46e1918e32ca139c1d7160a16da097c6e124b2471c3ee812f10ee222c139888281d3011410080e90dc2471c3b9812f10fa21fc3cc8882961f0a6c26380b1015e085c41c4b0b84922c2622e8984960f3a1c0b7935d128d2c1615d88aa9607368c6de822d1b9d1b3e01780f8812f025c99686cf134e27544dc87730f312c0640b932d12a52bfe31884a695ef4f8c9f94af380062f542d8806095e316144894a6d805a161421381ab0cbe292c53641a1834224d2575c5650c2208e2147c1ab051d2b8e00b8ea095c33a7468081c1192d2b6e124824b27052b664bb857312c52b5e016858503562314466883f101e31b4471801d248a348c6a087c3049249646e44ad597c61742566c4bf0a262892565c1fb040e2052562c58b0aca13042428481141b185423684531181221644290f7141a4052561c23910be2194424885310ce21642fe8331110a43da35fc2790d7e2dc24cdc1a7035608642c246478c8e09e49c040cd85be134c31980cc88a706ac11c920114ca1f844428ac31336114c46b4ac398024b8c5eb835111992b06810801721d92af655e874a957f05cc0b88804957b23c455dcd91049236fa55cc24914052ade001856103da4b92288c4fd0a210c8e460832310412a7e30a8a848863487c2b2800701c21c5c26984cd01e648047228f030b16185423688db1182233446a88d7066222142184a8f8c36134c44088708f772a3c1fac19f101e0fd441f445380421eec2298848951f299449c47e18fc23a4c4664a8da5ea2612332c6651af90a964aa8849118223bc4a3887725c60a9429d4a8b83ce31dc7174a898b0e2a2446b89d9124627542b78bd71ffe402c0f38e14951330040b792f517ae46940c98a8783ce22f2100c84910b620dc1008866950b001c07085650c7e2a1c54488651092216c542884c95132a244bb893512d217fc7874a89818a1e547a84a87800e03844f4896d139e252c542c5ff155d2a0e7c4882f27c12a0690f874b018a1e5253fc9e90ade279a53dcd4d002e343a53cc0171929169643188430b4a219a53bc07d17f129d631d825e94e7481c2e74a71929624d4537c8f10e95013617993a88087010c02688fe94db105401685610b76000c03081ab0cbe067c5368a488d8f01645f385510a9a05042b280030ac2173c2e683e507ba077c16d83d10826105420c81f118c605a403085bb0416162401786690c82034c32f819f14921b1c536cd0f193230ac6af46c7833e15842dd83290d8e1e6c4d3465f882a1064017865f107d1b1e00180610aca15842b8881f132e23ec3f686c70b4d220616b930890e3220443889e8910322044f6861f12d9293616b8e7c9497292c4fb85711351292e2b78573134d1b0e13c86c29493356466a8d1e8cbf104c32f82a8948f15bc14a4477800e000c23b479d8f3a23ea522c01b095121ce2d48820809b010c0268872921f38fc71883ab1ae1202640788cd118220fc00e8a6480872024021890e90132024023887e921f013441146e9831e00bc2c48a410b521ba431688228b5316a44874a419b5a368c0c88c9a809b2bdc026881282672bdc0994a3f842e2f72029c4af00a528f62b291f4947701045f945a7808e169c5f94a3991aa042c4664913851200b40d5490f921e168c4894a29884a28a251bc82d1026209c40f83310fd928ce4c0841b12f928be00380e1105a20644078805018a233a516c5e70b0e1614105841521a128ae10585d09453158420c860900f61742513c02f01fd1efe2b99098875f081c0c38269075d18262b08419125617421d7c01f0c11) (q (ReplayFast.packedGroup 6 0x130414d84130652440c1858565000e320c52f86050a5a13e422284c10536104c1948fa708ce0f4476a83390eb21dac92080171f91320e76a8d8922ca0c2c1e88c8322cd0c2e8a3830b09f63b1a6c4c4fb04763622349c23b0aca001c83690f10d2630ec7b5825f21fe09444b0430b8616451c763c0171f4d320e2cb859521450c2e27c85290a56149484b90b71d9208ec4c384490a9a320c11d856522ea18ec1858749130625f41988ec6861708ec4c191471d8e0cc418580170cc240728bad175228e3b1c2b08479002e3cb437985d4a2eb045483a514799063b5411d85650ac23f248729069130630a427d84f90a5214942a6854b212e261c871833112fa17341bd857d112618ec08a4c839d92320c8ba914709f6003c7d3518ba4020cb42618636a28f320c2b2800702d611548a3823b000e13e42958525067603e48bbc007000607344c3883d018639628baced50476001c67b8d3f185213ec27c852527f20c165328304a2cb138c2748fcea2a308e411d8fcd910a24e2641cfcd22a214a46418ec8878f0f1c54b4c839daa16542b08eb31906454a7d3ced504763e9c6149016a2a3451c7644fcd8aca001c27c8fcd02d64fdc223845501b20dbc194841d083e00bc01682890272125496281a905ee082c34f85d29f9b13e411d91471b133f346c48988a28f39c476a823b1851451600185611b260efc1d383a10b7e0dcc1f751278aca001c086848301a2037a331c66323011fae11687eaa237054c14d51178c764e443205113892602e419d4d0d9a4235740c98d0ca223108414d51078bea48fc2758444977300e48ef44f581762ee427a439b8b3e0e6c1ee8dbea1ef105439a43ef87be0fba86bc08b011200d410d80b503b62d7a869c0b92359421e50a85bf0ba941ee22a9312a08f167c1cf83a107ba1f3219dc33b01c5370e0ea91b503ad34ce6578d1f03ce34ca220c29b098a132c2204d75883e46aa3bec7610ef934b622a87cc887f11642f9843e97cf01f4016435d891611fca028dc306ba0ca2582c6051b250d961b2829a94330d749004497892e2c12503c5ab016a4c1417b92fa8b3b16741dc875114311ea601e93ea8e331d7c5dd80dc8dff1bfc09846cb890e0a6a362c59b0d5617845f143e996de30621b3cbe706ce0cfa01fca07007e4ed41f487190f524f7c509832a87d300fc75a4197832e1b1210ad2bb1a0d00fe503803e832f1b2c696819720f900fe10a83e90b3e35d483d8bb5007e4f7c23387a91dca411c73947a987d24f7c19e859f07360ef43d4507ba7be41ec10a842924713306009800d198135d66ba907b807e28126bacd7507d2167c10a93df08ce41ec823c4e7208d41ee18c9368a08f165c92792270f061a3c39093c30ba9085610a9047140a00e49bb41358a5204d2828c69f03e217526e1c48b27551f36275829a842b1f348238215077a0fa498e8dc2842b0854823c3e90b3e0cf49ef84c30922122c828829aa07f0ee414d47cda07e1f341f4833d0f524f7a3e6c3e90b3e411c1cf839b007213ac19e93df098612443e69051884246ea823d3df07d20cf4245847f1412106c1e7503f87d20cf49ef8edb0f531ea43f8852f026908561f4859f07360e7c9ef8525042940f698e931e9f8b4c946a84d739ae6004c7294faf9d0a004c6bc4dc39b32370a3e6c29b079e14941cd45758f9a1e842ba4e0f9b3235ea0bbcfbf1e323f140bb8fae9a5b06443654ca99a5a32a40f38d189adf3374690832119e534be6718d2f26ae32aa5bcc6b91ade2de4707436786ce0a6a3d4c3e9254d0d861b08c7885ff0ef434b832d05fe1182303c58d0c76181c3d4503984f203b2819c20b0351276e10889da833312fc35d86e30f1606640775029830645d27ffc03d0dd60fc4645808b02ba13da7c7d08309c641ea7bbc5950f650b9e0c982e69e6f491c2e84ea989d21f92730c59723dd392e1ea91769c83165c8a84e3f84964f12718c471019d35b61168d6c861716441854e2f8a6203540b24e1d898e1d4269dc2cf1a751fde25787f6917f22fc45e800a9c2f0a2401191d69c2b008c424800a99b714840a44acf897a12cc56749fd8076022a436c4c309411a462cd8690879b0f042e041b1862a0f3202ec05d00be06e40d843999776336c0944287877e467c6c9828713fa2da41ae83e705350a1e4368399050d38368cf8d93074e13241f7c3ef0535378e22b8481087d0d7e1af847f067d373e8c792c88fd7164433c84e90fd537261df85c09b7f0fb414d4db786be4e526d1c4c70601368656481630a6a487a6c4cd89220e13a487e4d8989ca139c8804d7d98a600ba6b6c1c32641354e2cb8599223530ae1248c2a9a6314d406845e98bd2161a50ac4c914292bf657e84f880e301c46214bd9884215f40194b0797a20d8c96e928306791cbe164872e8da712e436945118a522f62256c4ad0a211cfe135873e945b118c5834905882a241232fc4170cbd285e1288a16917728b445d46f98a361be2685c26f259914fe25c853e99db0d7c91a4ce7831e451a66ac5951839150e2a6854280e7103c0394c978b364ff2516c0bf277517ee22485fa93f328b44fc475d880a1d7261cc53718711c76259871c91530b2c45444b5889212d2140c281253919762bf865c812b107404a45f18be24f1a57dc2d715f528c616b8a3096cb132c5b24a9b816e) (ReplayFast.packedGroup 6 0x2584028862318da31449ec914098db38241ea8fe898a330a4273913a943b15940038a1d01aa111a09ac561026a2e4c622cbaf0ba930ee29584f8975f001c2b08c0323852e4e0038b5501be2e263af80dc954b1754430c561248e484c51085cc826b04d411d8007000615844308429143a20f40e68aa5131213e49bf8529130e264c06184b30baa290c37cc6f912c12a9611d8983000e000c50e81cd1712246c037856509ae111c5d78aa512c203045c98c2f985237c2552c0070aca111c2b08aa4975f260c48d806f0ac237f40608aa512c12e2626b8007000608ec50e81cd248e290c4b080c117122e4e0b580071e4222ec6f483d518763c7a5c4cedf154304ec43d4a9d9eb23c642748f64948731ac62b4a1d8aca001c5508ac9088d218609a856110aa2d5454e816090ab0c2c27d816b0476001c0018989039a15fc2f7879d09d2139c7c593571c791e763ce84e51c92050c7cc479d9c86050c7c945ef847613ec4c4857f061605ac2f78f2726ae382a2f7c5ef1c0e4d5c79145ef89c63c849ab8e048aff0c845c48fc68643431c5c9430b89f608ec62241358476159400380030ac20e8c18584f7249614a4295921f01be0c84320813504c31d2c4c34135864204d400185610616492c00383a309ee14ac06f816b101a0982190c0030ac20c2c9258007074613dc29580df0a5231ac62b85d484c3000c2b0924b243e0e8c27b85290a9615341cf85651b2a077c92392130b9a083c51085ef0c8221c47b191fd1f4504d6001856106160e8c27b85290b9a000c2b0839f0f3a00b41d1830b09ee153409a821701620efc1e0924b000e14ac06f852902d61594130857f0c76097c4388855210242547a883211f75215600380df04be05ac719880d8fea09243b38a428f3b04d4001856106160e8c27b85292422175209ac0030ac20c2c1d184f70a520e7c01881351aea365209ac03100061584185924b000e0e8c27b852b01be487c29484d707ea04d42c5858900b2178442a880d1b26075c4308b790f3a32b2430c1d7243e15944058891248e28843f68ae10c8208f41ca485582d608ec2b28ca11ade202c9238a210c8208f44b041358062000c2b0830b074613dc09a85dd207920360b58d491a36338c5d78d4a826b1584001813507450c2e2b0800307460e7c275830b0536501431b8a09083e00b498f475188da3344665940319911a4e1fa8c9e8617158400183a309d6449c1854395a266259a185d0d5067a05ac11d897d13060e548a88331130e120418543958aa205ac11d800708ae441c185c25f0397046c4b0416b8476159400380030ac20c2c349816b03be072c1ca8751073e17442ea841d0a522d5414d84f7021a449c8bb4751872a072c349830b0476159400380030a4e325427b9047021a449c0689176872b0c2c1f881cb000e1594349816b03be0e5427b8443061615840ba823b00060e7c0438c6d083e25f44c1898705360cc422b9150872b000ca0041cb82d6077c349830b0006158429284f70ea20e540e5808b187217520e5c1cb02d51d46185816b0b82072e7598e9f03ce376a0c4c585005a06ac58b83f51a8105ae349830b0476000c2b081890a4a05ac1cf81cb098a16745048c82839708ec349818900060c2c2b0816b073e20344be8525131e21542ce87511412107476681d7131a23dc2b681cb203521560b586930312000c1858561073e203429284f70476246c24084831b6a097c4c989610c3e21520b5c23b0d26062429284f7086a26142b2800702d6119c48d830b07a232542e5860507ba26044c9897d0536441c18d847f098a41a487190ed185e263a0c4c69306161594003818910c2149c1ee84f70227044c14d486184762874349818910c20c2c0018561073e314420d8d89199e1d226c4c3bf077a320e0eb88f70396400c6cd901c8397320c85481cb1b61320e0e181c11b79314611d898300060c2c2b0839f130e1a4c0c488611daa25f41988fcb214240549e087250f0e31449008985063e438a628c44909962dac00b90f321c60edc3e64a1d8d260624430823b130e246c1858565000e000c2b085290b9613dc1cf8983088631b4265897d207e282419887ed0ee3075c47b41898476261c48d86930616159400380030ac2263c0c485290b96171427b839f243e260c4c6844318da25f42c283310ada43d20c4c23b130e246c349830b1daa1594003863b112642b49e0871f2296062429383dd09ee0a6c2218d2d21aa2da4876897d14a21dc487c4189a0ea40844c380030ac20e7c90f898321f20cc40c48c5112fa005c0c8910921da351419292ac8bdf15f41bd83bd0bdd1dae48f8923063624723acc41524491a4e11d89891daa0c2c19c876b186e0c2c19c876b0ac2000c1d18ed50476246c34984e720de079c1f88e248d2708ec48d8759130e0c2c19c876b27be1a4c7e78fb108e2079c78d8fff1c011dae76a8fbf09ce42923acc30b00061d6450286928eb31584001830b074618142968bd3011e119c19c83d11daa08ec3ac8fbf0b2e45623acc98909ce4064873469386160ce476a823b1f9643cc27389888673159400380030ac22874223430b9daa08ec2b2800706160ce4349925d1906297c3ac8c291f951d662b28007088a130465c4693867243c46c4909709f21a4a19cc30b0aca001c6418a5f0a5a181427c8fa7088a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1cd43948b69088a0c2c2e18ced02d608ec12481770ebe25820bbc565000e11140388b9300d614cc5aa816b04760cfc4068367085a234c0d58aab04f618545448938827701ac92e807102d61594003854d0aa2106420a813b02ee2e4c65c81bb0ca60c3457f8a5f101a0c2a186c02d0476001c001830d107a0c7e4be801d103506ee038806b08321054016841724ba05ac11d89050b0a2c741fa8b17061a348c65993571a6905de035841702c715842e7413b80d6105c2b08b550b9d01c6035856100e214d45aa930f0276167420b85ce827701c45aa856500d614d40b180d515f6190409d83dd053613342688a8f01e648047ec801119f901c609d806b00e20c7c0dd8fa502ee10542098329002e3f020bbc3b91b7e0ce426684d124023f040bb80f3002233d218fc071027601ac0b585650b960f742e383ed0536131c26884d30b0a18ec3798a43117625dc438897512c615b47f741bb80e204ec035831f0476246c43e81e708320ee41f6833913120a6c7db84c7099a06ea18fc13b00d608ec1f683dd07720a6c19c8989098e133470381bb930e10ac4c24071827601ac11d8565000e000c92e8071039a262448d816d0a2e0b1c18f8e051c16052c5df84e309b61c047ea816114be06ec2ce86051c060ff420c841712fa1d3c40d898d069e0d34444431f863e01c411d891b00d621f40f38419061605842ce431f847601ac92e898900e204ec6ff857f10fa058420c859c83770fcc1f0859c80e301ac2e385cb248e497411d8007000615840e68989132626340b68517059606ec1a283a509fe102418f8321103601c4621866d0f8626443bb868d076a01045f14345847601ac92e898903be04ec1e880071302104c2ce852d02c20c2c2f7857f01c618e411f8feb1c0a165c9d341bb847601ac92e8989000e000c0e681df02760f440b581bb1302104c2ce852d02c20c2c2f7857f01c618e411f939b1c0906ee11d806b0b96264c165816d0b8e263492e898909fe102419081bb10350c862e589932426491c20c8b57114616744be89610a5a1fdc4c341bb8476491c03585c7131a0c7c92e898909fe0e942e589930596145c909813b0aca001c0dd810d14be111465c860512fa293c038834506a612ec3368fe31fc2263c4c88c9718462d9218fc5a10b461a344c841bb847601ac92e8b1b131104ee035823b03760c7c92e859d08320c8476f887b077621f4923813a877708ec18f806b24ba06ec2ce8419082e2634209898106423b7c43d881b0b4e2a4c47b432180d606ec18f859d082e15845aa930f0b9d0c7e0dd806b0aca001c18f810d07ba0a6a18fc1bb0476159427b81bf13120a6c25584c7099a13442698987130a25f4900898f08560c8476f887b243224e430a85ff063e4472190c1bb04762d540b18afb132602fc37c41bb837601ac1f6823b02d601ac293898902c214cc296856506160c8461484e71c7a1f3c9cd8c8922750c8603581610616001c001823b02d614d40e68527131214b43ce80e3047e4e6c72184e51fa906ee035823b03760eec92e83211311167614d83fb098e134419f43bb80d606ec0df83b9047626246df81bb0476131c26684d1130e2614900897d08560c7c85a43b98a4e16720dfc0030ac2153427b8bd2837701ac2b28007021a058414d81bb07ba13e20ddc06b0aca001c08681610536000c2b08bd304763b0c4c484e91d7105862b28007161904d69238bc280d704d411d80030ac2260c0b0839f074601ac48d81bf0dfa16741dd83b903761dc237ec161000615841d1806b0a5217522cec565000e13dc086829a837706e490f80030ac20e7c1dd841f0772106c0dd8a36837f000c70e84c70b3a0eec20f81d7103623dc0ddc06d16f101ae2b0800302c20e8c1cf823b130604d4923930b11ee01ac2e681bb083a3872035c007000608ec98381cd0aca14a416e84f71256043440d8a09207e01ac5bc41bb8476261c00380030ac205841d19307039a05b4923930b11ee05ac2b2899310c21a8c16589610c82038c0638623060e230c7a88f3b100606ec12081be82c308ec4c181350aca001c0018161039a215427c937f108214a44c38993143a21844b0864101c6031c31186fc943b215427c85291b2921560038003047605840e68983026a21542638a1d0a5e0a6c628891b00de131c14d85610ba2123c868841d084223244ce88c706520cf44be879b196531462978007000607344c192130b8a36d416e898d0c6224ac4e2898f119631b440d4a1d826a2154263823b1312260c003800302c2073429089931b2a0b2c909886112c22a844008709143a03ea550c23b131205ac2b280070d2a472c336861b0496187c4c88fb5131e2d942224a1d817e491c165823b19b6040c5504855800e05842b2844710aa038c50e88611b29287650e823b1306261c0038565088e262490f8051066225f409a816110aa038c13f8003039a18cc4c78c51248e2d5c62b8a2118b6206c2f4898d18db232403588c70ade2222628ca1d026a08ec4c18987000e15942238989243e0144198897d09a215842e886992221287609a800702c21594223885501c609fc379825b05b236520b0c23b130604d40b58565187628741858c511b422b240b0898705ae25841f4824911e21bf2628c23b1876262409a8a1d16aa264c4c1856501aa034c90f89870c82) (ReplayFast.packedGroup 6 0x10744be839f130230ec4c484ff144a1fdc25e898701aa213a1a9c23b04c62eec4c9806b0aca001c00185310a5605744c38341088e2ed431188510e95098e0b5823b0aca001c00181cd04c6264c1a985cb1b6a0b742a5852f0a52432c4c3830d0de6111c5da89610e96031c125885086a708ec1318993000e000c0e6806b1236022c041893f07e20fe42e1873524ba2d4434f898d095626244b082f505ee07ec28b834501822114263884e868b08ec4b0891b058e01ac033816b000e000c0a687050e0e1b8c39681eb0482061c4648a3f034e2ba441e4263800e000c11d81cd00d6019c2b0868f0a460b2c131834512c2097c05f88a90e0a1c1c38486e30e5a200434a83531236022c49f85cf07e20fe492e829b131219b44c88bd511ee07d40f583ed130e037c269889287db01ac1fc829b095608ec1f8925d13120fdc05f8961000e000c23380d70c0a1314241883d011e263c7d4805104f203b430c8faa86a7001c001823b039a01ac0338263068a258412f80bf11521c14371870905961a8c0b682d50de607b412d8e7d01ae0bec02c827b119220f44c78939097e40e4685925f003623dc43d881b00aa074a1a2c007000608ec0e682cb0a461a3c035806702d6158412686230c3e22a44c3898f0e12131402c880102762c4442e807f053614945da8aa084c7001c001823b039a0b2c291806b00ce05ac8e588010e1222a405f825f12c203041248845109e3a7484e9001098e165c5888e17119205fc0c0826286731334781431d8d4e08b41149220861b001c949825e82cf097c2b28a1f05ae18ec02c82588277000c045893f0a5a0a6a068c0bf02d608ec25584870912120c26084c5098613dc8c5898f12fa262430f80d102ce04ec7ec912509ce447a0b3cfe52272139c898413b84d60d241a38ada81a31cfc8408349211501c68408017200101ae038823b0006001c41e816701a22b240e6830d12c20304035860512fa14b409d856507ba0a6c262831d1236484c2e58bef10d218f411e8cdc863b08ec068806b0a5a04ec1ee829b0982261426286052506000c5028071000e20f40b38ac9039a0c344b080c112fa05ac18e84a512860ce41258c951e860c6c4c0431d931e159430d863d0b8626340fd8408861b01c411d8003000e20f403580d10c0a25f425e816715920734296813b0ebe290c12f86351326246c30d898f0592148c13c83dd23960a6c3fe84c10d762614324815b0bf22d4c6338938835b0c6c4c240d1827601ac1f68167027601c4035816b04761594003800301a22cdc0d684290672110c26b8c950eb20ca441e8987039a26040df897d096614742038345063a3df478e8f431bde2fec2cb81e717ba1f3c186434582ce0c747ab430d8a16303a0d6c00700e2034411d81ad037f001c0018345107906b60b3806b00e2001c068830d027606fc14d835307b631ac5218561000613dc1d0823b1236136c1df81ad18e2075c43e88f70d7237aa26dc003000e20f430d856507c218ec4c785c30d36263412c81fb04f610244be8759130a185422e4409881a15b414a43e18996194458443db8aca498c31f8059085a1954328920118fe08e41ddc453112d0d4e27b830d000e01c4068816702d608ec12f834f131225844c388bb0e96238412584e71f450d3e3fa876710bd0c369ef813a82cf01c4035800706a604ec035852d02ce0f6c365416780e201ac29683bb10721814233813b07a2059c20c8417037e0fd42c484950faa2c5c6918d5516322aa463e4167877601ac2968071000e0d3c06e816705ee0bd43029283053629dc262830c877701ac2968071000e0d3c06e816705ee0bd41798605017e08ec2b281a7035200b42b58419053608cc26084c5077318543458b5308ed0d3e035860508ce04ec03883d1069e154420c841707b606fc0168495077209f40d382f71cf90ee6016823f0b120fd49888b171a46355458c8c7c869f01ac296860500e208ec2b2829b224e121c24484c1098a0d3c181827b04fa18545fc802b0f750d3e035852d053613142608605250608fc233807107a208ec2b2825b05e60bdc1868bf9031e08cc30a9151151a0c868d7818a861b01c401681a70b1606ee1fa8750827701c40358007027606ec2a6930f061a0c8406f430d80d6497403881bb082a1064016813b24220fd4186823b1a5633cc6148d1e8643484c0038c0301ba318c12d863512090c36035813b0376105420c925d00e205ac11d8a431c9a0c320ddc13b00d6171c2e5921324ba01c40b581bb06160ee45a186050a5a4a0c1a7829b0642290c2628bef0b0a266c91883f5162e0c3411e8d2f19424f2467d43b983760c2c035813b0b9601c40b5823b0aca001c1dc853501be290c4068641187e21421dcc1bb061601ac09d85cb00e205ac00383fb0642034419f86f304be10b4406817790e2399a09dc07100d6001c09d81bb061605dc1a783539a62037a1a7c52d0d960fea0ddc06b0aca001c0b08a5f27560fea0bbc177027601ac038816b047606ec1248007000620f44b0825f064214b429a8345930e030c0e643218aca0fec24b863b085a0cfa0ddc06b24ba08ec48d8989153a079c6f88de909d237f20bbc13b00d64974038823b0aca001c001873516aa2e4c3948b69088a0c2c0bb81cd123626242f7857f0f3a079c61741778aca01ac92e80070276)) (q (ReplayFast.packedGroup 6 0x25840b5806b003e15842eb85d107e21594068808f0d32286c14d9263000e4974222830b0492262435489850d36186c001808d02e610449b984ad0912261a00fc0d1011e1a6c34c823b01262584035806702d6159400380030ac2172c2e281ed131a1aa406f80c900b20a6414e814b019a087403d829b103605cc04c8165119209a43a68245003e15c44be841b073e30ec223830a803f05ac11d809312c201ac0f680d1011e1a6c34c856501be032402c8299053a02642e2898d0d52052c10e807b103605cc0338165119209a43a682451d3a001c066829b0ac22e1444487c30f8a007c36a87b112fa1b0420d804103822f8c3b841658352069c2b58a22813308ec035814b00f6206c068808f0d321594049869b01be032400380cd053608742e58983130e14642e2898d0806019c3bf8099021628ca0a5c23b011e172c4c180df130e146406886990aca024c34d80c912c201ac03380070006073416180c7029a1c1c3bf810b12fa133c9f8829a81bf08ec04785cb130617144c684030d52034434c809312c2186c0358067000e000c318898f04da037c0e6808502da14841618b2b12fa31a425d87d30fba1de438087a307ae052c1c384dd09f2262206fc23b01a2023c318898f0b96260c2e2898d08061a6c34c806b00ce001c0018561143e30e410e807b1c5e02fc27b924b103620f42548989001e3ea2047c23b01262584068861b00d6159400380030ac2264c320863d0d46023c1628059123607b40f78299053a037c03d8e2f0102206c41e89830b9a47344d088c9157e09ac401820324e5037e11d8993011e246c049856501a218f432084c512c20b1430d806b00ce05ac00380030ac20734588885d0a4601fc14d91cb13061234400924b0e120c2c1248e4e8127034430d806b00ce08ec003800301260b941758165131e037c3af8bff1326073404785231236472c0f787fd10021c2445480bf04b21f1c13f88c9033220f20b2c0d1047618cc0b2899281bf024c068823b0aca190c31d80df0b96170c48d81fb1319037e06885650c8618ec34d809300d608ec00180df02ce0964045827d0b8a2324102898c81bf08ec4c180d10aca190c31d8699130e12c4049861b00d6019c0038003017e0954131897d03e6087406f93f109a20a6a0f9c1f30ac2246c2e881f7119216040d4421d80d608ec2e2807b131a081c40d409381a2186c11d8007000608744c9875f0c66261c4c780931462287c41e82550456172c2e28983131a100c14a856b0ade40cc464422b84f205c450f80bf0d4e12c4068869b0d32186c03580670476246c50d829b0456260c55b851905320a74131897d21aa132427b8fff130a2624185842b0afe11ec0f292730f2d098e28c833102161e4c23e422b82e2287c05f86a701a2186c035823b07e2170c03e925d131a206c4c48411081212b44be84c91309024e11d80d1043a264c319898f0ebe261c258806b0d361a6400380030456096406f80931436022c041829b0b8628fc07988c90b0e11b2049c0d10c3601ac11d80030b9617144c18085131a28fc20188c904ee15bc049422b800e000c11d81cd01a208744c98633131e1d7c4c3861b00d6019c132827f04fa20f40df88c904560b1c48d85cb0b8a260c4c68403148d08ae28e814d0e0a1b8c3d2421d81a2186c035806702d608ec2b2800700061a3c351808f123607bc0b2898f0c762ffc0e6816d0a460b2c8e587fd100247a435d8709115202fc12c826504fe09ec3a3883d127208ac5b8416580d608ec047891b03de08fc068861b00ce001c00180590c6a09644c380bf0a3605940ae81cd05964f2a0b2c68f00d6159400380030ac20594223844309f2132c1f7839f0f9a10742e6416580d60d0411d8987011e1a3c001856109ee262437580511f6a0634389917102ca0a6c1f2885d0d8e260c210833112f90596068816b0476132c3288985085647dc10e408f8d1e034430d806b0476001c001856103be0b2450d85d50b9e0fc41fc925d0536262428a91cb0ffa1aec04784c5085a268422084d3099619543288987119200c441e8985052210ac686408f847601ac1f8925d13120fe414d83f701a2186c2b280070006263c31d8605098e023c240897d107a3eac02883470f150346035816b04761594003856104c62eec4c980d112362b4c50d85d505920a6c1f8807d0956497440d898902e607e40b2896117fe4fb44c38a5f04ca016413d8fa9131e224c18e893882cb08ec1318bbb1326158406885d500d60fc492e89890a2a246c03e881b03f205cc5698a1b053612ac16485cf0d4605ac0b2824b0482061c8e588c90ffa200c4d082190d7649cc4c7864b0c9215ac11581a9050624e20b2c23b04c62eec4c9856101a2175403583f124ba262428a891b00fa206c0fc8a1b15a6019c003872f0616187c220898e81a3098c035816b0476159400382db01a202fc12f816512c214c42958249130e0d04223874a81a308ec131806b0102260c03d881b080a019c003800301a222049f68a4d107a0164464898f04062912068c23b04c601ac040898300f62eec4c98067000e000c4b083530b560fb414d871712fa03444c383072636042a068c23b04c62eec4c982c5000e000c06a80d110790fb611d82631776264c162806b0102260c03d881b080a05cc28f85610b9a1a8c03380030842) (ReplayFast.packedGroup 6 0x204209dd2951a01039e4b188c50ae225d200ec13b00e6186c066801d03be159431e899b0b16039c2e18b171a46350469a8ce903c20a8c124896312ee10244ba41458e76348c6b18c8f1a69039e066899b0b1604ec039801d03be29841fa823d083201f424b80e701d6233444780c117621fca075c021119e030445040e78b16214c43282a3107e15cc83e8349211101ce066801d00ce14b40b2829b0956131426381751336162c039822b047a0b0407580e7107d03ae4cd823d0b16007c0808bed04d2223c06081450e0a1b8c075426980422f8211ec931109908ae2c58133118a2b6439d8d63066634d2039c0cd0a5a059414d84c502ea266c263801d00ce298403e83f504560cbc09988c503ee01ca099c23d02663462039c96312ee23140398818845713144cd858b0ea108160468232839704dc14c41758a5a059414d84c7098a033400e81df18fe2f9c2c2820502ea170c170417585e60a6c2638c7f0ad60c0400c82d304660a6c26084c7098a12ac033801f0202159400380030c2a2dd4345812502ea10a42788921049e2fb407781cb0dbe05343808b8b12f5081629681650536131c01880cd18fe068c2b5830117ce006426084c50956019c00f800700061a7c14c829d040a0aac15882af024a05d421484f112420114115824f90b617ec3b2422b803e04045f681cb04ba053443c4205819a14b40b2829b098e00c463f81a3053215ac5f38019098213142558067003e040400380032466048c15e81750852213c5f681cb029a25dc4b4845112f1072e00380031166227c22888b482eb1584252817509e5033600e81df0a5a007c003800305f62cf406681cb02ca0a6c263820397ce0c0414b41cb8a5a007c0038a1b07e20a6c263848117ce13cc91940cd967a0164066858b02d711b446441658a5a15441f184a6826708f47e18cdc819b2cf402c8565035616142e1863d019a04cc0a5c9c327661e52099cb3d12c103360e58e9e803b033400e814b0276211c0b28133167a246a0b2c91d0a5a001c00188bf02ca0084262829b082e24b42c485711a4504ce0d382f705fa04ca0b2c91d000e000c45f858b162a0084691414b819a2474033801f020200640a58be70062211c44a84bd029a24640b582cd04fa09620a6c2c30182151425b414b8a5a131c14d84190295007600e852d08ce0f44529818f0ef6119c1e8801d14a6063c63e80cd123a14b409d8847029a106403e829b112a1314060858b119d053601084bd02e209a4033801f0006020c40a8155081e080c04d86d10daa1b8c0768249049e2e64178829d02670a4c48d40cd803a14b423383d10aca172c03f80cd18fa294c11f818f005e04ec0cf823d0c7a131414d84170b121cec12488ce819b033426b807f003a119c1e8801f1d3a053409d80df07ea46dc68f84f12346348206fc1ab0416294402c81a6803b037c00e80cd07e2135c74e852d07a213cc09991b7210904ce23f8a0e819b020400f800702ca48ca00ec0df123a04cc06689190276211c1fb8f451a3a030400e889500fa205209dc52d098e2042099c13b0266246a09dc0df1d3a14b45f38301108e24fc09d8895250608148358f45211a3fec6d580c1043b07043d34205898215840ba847f124213cc3b589291f1e41e206fc3f701be053448d813317ce00c401683010276085c5fb88eb0fda2cf4a068c7e8267019c296801f0202131c14d813b082e104c20c81550242043c496802f102a0a4c49488750a020a243ff829d0265053603f802d029704e401740df87ca033429685610536131c0a5814d02ea11fc06f84f302ca24744238919047a008400e88bd102a085c59e81a682cb020470d414d8a5a0a6c260814b098e131494180cd029a06ac0b2807f0409059648e89190fe60944777414d8aca05320a5c52d0536130426384c5250603342b284970c7a172c48e89190296170c2c287f2819b097c51a863502ca125c06681f3859a0a4c0ccc2fb04b105961ef841707c610644828585163a0fd40b240cd82d631ac12f863502ce1d7c296829b09561304240819903e60334528820587ea171c0b241f384be186c00f8003123a24bc4238083102a09e40aa840f003a09643b1827d16290666033801f0202001c001807f00fa02d448e8933112a248c91981230082015c5c584f3123e1dac3818387080e140c3b983b282d731ac12f863502ce186c3af8067003e04040038be7006200b491987c704fa06a420c8a13125e211c49988950ad62bd413c8b8b0fbe192a0b3c52d098e28d413f829b014a105c5b6802e82cb2c5c6aa414b829601fc03e8847018222520a5c565005a052c1fa81ab029b2bdc52889170c2a22120a5cd3d0492339206fc52d003e001c2b08175141e0f8c23f849709e6131c12f9233010201f45f3891d108e246440a801d047903461448b28819b159431d863d09121f1a04cc5610b9a2e342c2409388464722047c00f19fd023615b8aea80d71584569401f80d608ec2b2800700060344049808f0d321a6c00f8a1b053602344c685c30116287c24480cd0191023611d80d10aca024c047869900d6007c50d829b24c62614255896112360b0430d806702d6001c00185610bae07ec2e883f124ba2624222830b0492061c464808d103601f410b81cd0a2e05341a2870500b20a0c35d898f02b624e2046c23b0126))) (q (q (ReplayFast.packedGroup 6 0x193c11a8a1b019a0a440978df71f1a3e147a68c311ebd059e2b0869f0b9d053607380190356001c00e8565088605844cd858504fa105c2e1863f053621c422b85e11d823a647858f0f1e2635b476940e7803a007c2b2800700061584018816701ce097c63581f301d60534221821507ea106403e80b50536044c091813708ae162c31d805500ae1a2c11c85c30b760c8c127c1bf119d085600e80070aca053422180e703e603ac0b3803107ca0a6c22b8304829b039c0f980eb04be059c018801d067e0f4400f8565000e08540a6923302aa096402c858b07ca18ec14d85c309aa2c5c2248d5519d2469c6ae414d82ce039c0f980eb02990856075801f000e000c1fa807d03cb04a40a6c3f109e5039e0b380670062007419f801f02021594073841900fa0d3c0f288cf107e23144478acf029a085431f864104da044c1ed8734842b007446d88cd067e085431088e5022629ba10acf9b06a23e220f2c01d02ce039c03e834f166e01fc20c806700620cfc00f81010b1607dc0f2823d022608043a582a311c223c413584b3180a3e247b98f3b08d609140c888cd111e0d2c5b98a948403236c42f8021133d044e2b2800702c2044a0f2c34f19ca33740f282a283ef159432086550e69079666e8cdf003e04040998cef118a24644b6889b08ea09d40f2936f0e39039e0b38031003a000c1fa80e70b1616241768417003e15940ab85c3052d039e1fa816700ce00c400e801f0aca000c51780e7010605540ab81f70c7e19042e18a1b0536194411c8a65126a230449e8917075e254a0fbc3f5157e00c40998bbb118a24644b1897b109a07dc13a840f0d460b2404d86d505e20a74149896081cf059c018801d0aca172c04085c70c820d3c09980e719d1059e018801d0aca059c1fa82150b96290c2e386410b1204cc0738200842b00c40b383f5003a085420b824f04ee162c14f834f19be33c466e8e41193d0a7e2b2853516de0a5e14d86410cb604cc11c817884ef093c10a84170062059c1fa801d067e080413b8291069e04cc29a88c515b2258c14d84cb24021e6a13bc3f500621e3466f8cdd150e327a127c215082e00c40b383f5003a159412f81f301d60a6c2e1863b0caa132c3289201047229944609325032d0856018816707ea007419f85610b120854100805904da093c2a884130cd20ca413b82910c66173a148c5650c822dbc1a7427787ea00c43c68ce52806338a136c0590aca152c29980eb0cd209a60f98640849f00c40b383f50b12080410a801d067e159400385610536132c2e7844316de194c1ed813301cd059e00e833f003e001c0018561083248c4059838105ee0bf4635829301d60a6c1fd81690b9e04a434f84f107b503ae00f80070006149c29a8128808b15942b080c90b9d007600f8565000e000c2b0852d003a01140b3829b098a131c260858b0062093c059838105ee0bf41098c6b188e2c5c0b48293070a185410081290d1608f413485b701d60c8a127c01d008a14b40b3829b098e00c4262858b14c20fd410a85c704022c54662813b8276079c6518017195508066598d230402350210ac3f50062162c0c48b171966348c100cd3526ae33a20b3c045083229842a886cf07ea00bc0b3821483c30ea46af4167805e4c9209cd319032d011609c8044825f2ac443988ee81df15842dd85a9137903366de8d711b7636b49ab8d8e808b0074296801f000e000c022829b082e104c20c802d03562c742c2806100b2069c17b82fd02d20a4c14b404582ce130426284ab0aa2033400e8a610a5a007c0808565000e000c0f0899b003231fc016856b0b0a2c3c020824f05a205a417982330c2a1a2c13691c504d2018c0228bcf025e1684077820084db159430a801f000e044402b8445094a2a34197814b070a258c4b28bed080e1552127c52d098a07844cd8c7f0b0a170c00e8551005a2c3c02081a30ad62fbc00c84c1019a29842b28007039609b417982330c2a1a2c1278aed173a111444b829f0bf64d42127c4c1098a12ac00f8101000e000c0928269008a093c09780ef97da03ba136c01f000e000c14c87ff055e04940318269970e11fc14041cb803e001c001812305c2072a0f0c167098a154400e8a610a5a007c003800305ea0c0c17d8b3d02d21a7c094812316ea078405981ab0b0a17845898b6100c1078617d84c1098a159414186150d16000c003801f167a048c5ba9213060615442b0802d034a2e7402b85bd14e5059e26084c50aa203340c7801d14c214b423383d1003e159400380030ac21204242863d07d2170c2c281ab18fe00b417d8b3d05062c3c091861500aa015c3458a8d112e16ec4428821064216a42d288a5165a26c2066c18f003a2984296846707a2007c2b38565000e000c11f8ae704be31ac31a81f304fa04a4091861b034e06a400c856b0b0a105c14d8497142612ac2638481170e00b49868b910c2247ec5468321110a24f470a89551282101c13c8762803b007c0038003003a097c635863503e6059c066827d034e09645f3830103c1033600e825f0c6a31ac0b3852d07ca0a6c039827b241e0962039c03115890076296801d0ef601cc2b280cd1342170c31e41e185e60a5a0bac3850fb2263a066c01d019a14b40ba829b098a131c2c28c7e82eb00740668551083230d20b2c24922310076296801d098a) (ReplayFast.packedGroup 6 0x3ac0d0ce1b0b9d057e00e860502be236c02285650d1e19044b684150006068406384d1053603ac29a8b3d1c3622b47fa8927105a020c0c380691c3d06864f1801f000e000c0938b83178a252c15682b1121227ac0be866d20ad057e0228565003a1814347864100fe056c43880c709a200a433f415b80b24f32063c98713c614544b682c5003e0404087834f115a2ccc0a4407f882a007c0038003024e2f140928b3d05fa14d40d381a906f20a6a022c565003a1814347864112da149c21688711da6270c757401d803e040400e804500fe06841448a3f03ca07dc1368bfd02b60ca4063899f105a27b44da890908161a8c14885270242045c456888702be2d142558a6c85230a2451f882d136a011c351840b02e6000c2b083a113c62d7428a81c7115d031e5fe85650c820a2451f833f000e0a444bd89bf135a20d448a8407095e011c06384471579031e00f81010242045c45b888d0a3a031c5d28b4485232ff42b28641051228fc19f801f0522188c4808297022e010c55d8dae852f188c5fe801f0aca001c0018561088e0e843a58abb0086043c5368ab902cd0a4628d86a30652007c08080030ac2258c40c896511e612bc2038173008e2d1443c8277022e071c1d08b5c82b70684022828902b509b602281a1051209b40adc0fb03ca01140d08289147e01fc00e8565000e12ac269810d099a21c41408f031202267c41689ed13d2273c4a589e3081e05cc351815b09fa145433e426d83ee01140d08289147e007419f801f000615845ef921b021e045c94f808307421ca407d41f783ee03ac0f2804500fe0074209829b09a621c4480898683ef01fc2b2801d03ca190402281a1051228fc19f8007065207dc1368449096a110c4c08503052e0a4440f8819080e317a14bc74b12f626b4478831b21da09247bd4291896a25844be82c50a361a8c5bb8761081605cc28185650c820c6c148887102090a4655384d9003215ac1ad426d808a0684144807f04da4bcc4f0426d83ca01140d0828904da09de979896884db07dc00e81e5008a06841448623120203ea0fbc01d130d0796022807f003a159412f87150c75068603f801d008a033407c801d008a01fc066802f0832039e14d80eb167a03ea066c56509a6162c31d825f10e2240446d89e9133e15cc782407f808a0074299807f019a0bcc17a82f705b20b7c169823301ce134c26692010a66001c00f80030252159408684f30502172c2b085c30c2a0fc434585b703aa159430a8a890646068454640e7803a0114299807f019a0bd414d881d23ad03362b280cd0192037e13f8258819b134c5538b31053501fe2998045003a1594144807f0e6a134c06682590191033617b8b6280ff0114144855101f5011600e80e7008a037c20c8217035201fc066853305a60792066c07f01ce011406f8217034e007c0038003019a149c29a8125055e07dc1808b7483ef01fc0f9801d019a14d41a785271c36000c00f8007024a159432080df01ce15849b580570742173c4d081cb90e2059e4288f50819b01fc0f98565003a190402280e701be085c0d481a70832033419f829b02ce0b441fd936b069e08548a288711c65059e03f81f30aca0074320804501ce037c10b81a9034e03341808be7069e08540b1c8711e76004c6c8407f808a039c06f82170352069c20c80cd003a03ac14d81f702c6097c03f8167039508560b1825f069e132c32d9201047208520e5c0eb042e05a49b581f10395058e2b28c8680ff0bcc0fb80df083203ac14d804501ce085c0d481a7019a007419f801f0aca097c03f8bef0b0a1354170815507f62fa42f091450d1a45ec231407f84be0bcc0fb80df083203ac14d804501ce085c0d480cd003a2684265865b240208d40b1807f23660d3c10ac89708ba20bc4e789690c4627820fbc0df083203ac14d804501ce085c0d480cd003a0cfc00f800700063f7c09482810652079417982d907b60d3c2e185850996196c11a845d151a225c4e7896911e220ba0f2c56504b203240fb869e81bf011406680e7003a007c0038003005a06ac06f81a713360bdc17e8c6b052603ac0f281f714360f740b490c30251079602280e7005a069c17b82fd052631ac0f2404581ce00742b2805904fa2cf431f804503cb00b40f28203826625820f2c31f109d0116073814d003a016413e82f5167a03ac2b2863f0d3e21c41818045034a02cc03e8179869e399a022c045003a016459e80eb01ce053413e82f50aca18fc34f88710606033419f81ab240e059c0b483fb069e0bbc719416781d6007c003800317ce0792022c01d00b22cf407580e704fa0bd42c289131fda01120a6c05902f10336073814d02ce03340bcc41708322bc2066c14d0aca0074073816704fa18fc14180cd000e111c00f84f10886058419f83fb0536115c101813302f1080e59e82fb003e001c001820282cf0534003801d0aca111c00f84f108860584073833f133631fc016858508320fec14d8be708ae17842e1863b04be0d3c4388fa11ec63dcc7d18f3b1ada3e7a0a6c0cd01ce0074001856100b22684089841308320ca401681a718ca0bf42dd80610d1a03bc98c8d4e819b001c00e8565088e007c278816101ce063c19f80030ac200640d580df029a01644d08113034e3194209841914c60bdc17e8c6b0b76018434680ef02ce)) (q (ReplayFast.packedGroup 6 0x7400f8565000e000c31f825702c21ca40bc803117f2315405782fd04260a4c0d08b8700ae049a0d0c01f000615841d0811100c505e62c28565000e03cc08684cd0672480430a846d151223020b0c54b003a007c2b28007000601f454d83f1021a13cc0afca6b025105362b08a91005200742b0815f01e605320afc01d004e00a409580f50b0a158463f814da462173a07ac551060603d45fc412b804e1614014801d000e15840d580f3005a31fc7f6827d01ba03842448bbb0b9d00a6013801d07a2007c2b28029028205440a781530536105c20984190652019406a80d3067e032431f887102560a2400e8027003e00a40a9829b082e16141e88141029e106403284130652035419f856501a618fc0a880c910e204ac0d485610416173a095c585162e00bc8279099224644d46b08191121501962c2802d03562c5c1fa8d231ac634d46598b190b2e01d2014c027003a007c2b28007000600a418182fb167a03ac09181290536156420b8419029a04ac13f828501c62dd403b861500c21a2c49d81d48053009c00e801f000e000c01480eb024604a414d8559082e10642c28065005e03fc095c02f162e16141948007003e000c09484d718aa03740c483f508ce08fc6a6918d1aba25f44c0843503590196013801d133606a463f82fd1fae2dd2014c027003a001c014852d0536105c20984190b0a019406e8a270352035e17b82fd052501fe5fb82f7052501962c280d7059a00b414981ab055e0ab40328b1707ea010c64c4029804e00742b280070006038c16687910526039c31d82fd055e0ab415887350b8624ec3098413083227e402f8043035203bc3748b031181009e00e801f0aca001c3028415004e1cd414d863b02a620ac07540278c0a007405f801f0aca001c26884c90e2e2a6c62a8151005209f473e80270c3618ec55f85c300fe2764095812102c101fe00f801d0c0a134454d8029017e132462a80070e2e09f401381511cfa186c2b290d5000605e403f82810242017c0af837903520844623816100861854332894682bf132426881ab02be15ac361885a82f3132400f810f130a058626484d1095615940af801906f206a417e8c470c2a1a2c2fd817482bf132426885650356069c2b582fd188e185434585fb08ed04ae3fd89e913b227dc4f88833082212b2014c01d000e1c5c264802901fb09ec10240e785560a4a014c605000e007438b801f09a22a6c62a8151008a435426481010aca158430a8029167a043c1498791055a0ac431d85c30b0e16e4191846d06e62a2415240458aca172c909863b04b500a626485650c2a007400f860509a2315400387170052170c31d93ed05f61a2c49c804501a317ec78485fd13b101162b2863b0c2a261c4498f0e805313242b2861509a2007c00e8605153643542c388c900522a2448b894718024bd40b78193151500a61b9846c803b159400e86050052097c0f980eb085a18ec16c825904fa01144644081835e3a72022c0450052097c2b2801d0c0a07cc075842d0c760b6412c8415053613442e1827d0b0e11b40158fdf037d0116014825f0aca007430281f301d610b431d82d904b20bec20a829b099209ec30a868b0b8609f42c390d5008a233c1b98b08808b159430a88d70bf63992014c01d0c0a159401486410c7e14cc2164029808a007420a8605003e001c00185610052063c04080d10a96134486a84cf10e21a7c2e18bbb05ee0b4c2c3834f024604a41cc88cf02560a049ef83f100561d2c4db879f173a23c42378e390b763cd47ad81c31f290346040801d082a18142b08735053621c4293853501d6016460481a0810300a4022801d0c0a020402c842d23ce14d44e98f3b01fa0dd484740818052011400e8605010203442a590d501ce07941b38369142e257409940e79ea23cec07e819306f23e6a068c01d082a181414d853502f2007420a80e68103011400e8415000602040af829b0a4e14d40b080eb01a225c470d889b167a009448c8083103209dc034842b1c8d057e014818f003a152c26890d506f20da40158e67008a1d2c014801d0c0a1d9c8f8807d032646cc4bf40818052011400e84150c0a0204068829b099203f43b3896102b7007c2b28121021e2e0c54f40fd9ea23cec0c88cee81a30074302853502f1020600e841509a203f414d8b3d01d500a600e84150c0a0344462815b03ee21c47338081053614d4075834f167a00a407e4081803a181406888c502b607dc4388e6712f601144bb84b10a96134486a815f109a1d9c0b88bed02d2019c03e8081103224640fc82c904da00641bc83690e9647c4501831d126a087c14187310336452c4ba91890aa509b60fc81ab1fba15ac4ba8411052907de20a85330e6a057c34f40d1808a007420a860501a214d45dd829b03ee399c86a84d1018a20fc0f2836706d206aa0f2cab90e950346022801d0c0a007c003800303ca149c29980eb024a0abc14982f701a2399c0fbc8710c46056c47440d1869e03444a741e5808a007420a8605085a0a6c26887671cce21c4310869f11ca057e17a82f703c9011600e84150c0a15944b6804513da14cc2e58735085a249c268863f0192217c2e18bbb05ea0bdc3fa815f11b607960d383790351057e0c7818714fe161c7a54045803a18142b285610d1e1904022815f10e201642168c090a6a) (q (ReplayFast.packedGroup 6 0xcfc54d8c5501c248040a893ed0c660744631865517ca31fc0d581ba812f01940748045008e009c02c801d003e001c2b081d7009a01f414d84c5153631540708c6327da18cc32a93630b9d01f6032800308263c4203bc07d127601da03ec06501d20114023802700b2007400f8101000e0a6c25584c509960cfc62a80e102264fb432a865118fe06ac2298239127a2124477895910ee251c460827500420a9c282825c80ef01940228047004e016400e83d1003e001c20b84130832486c016804301de1ba46e88dbb1b5a197c2cb807d034e315406e82f70c6a39f2032c06500ed01fe64d8d4f0756356a032c045008e01942968027098a0a6c20c802d0826105c02c801f0ac20bf409b82b9057a069c2dd80ef0b1201140238419005a06ac1fa865f1a4a34440c98d5e80ef011402380650a5a009c262829b083200b4209841714c2016400e801f0aca001c0018b750466018458e85890cd219ac31a849501ba117c0a8861703a21a32032c045008e009c02c801d003e159400380030ac20cfc62a80e102a6043c08893ed088e01945e9829b0caa132c328807718fe114c11a893880ef0114013801f003a011c62a81530222000c2b0806517a60a6c2658059000e03849f686510caa1594223810f15360cfc17e8137056a31c4016806988a624e2032c02700b20114023801d003e315400380e127da18cc0a98a9b067e0fec20b86c6808b009c30280450859011e01384d3003a007c00380030ac203ac29680d50536105c2098419008e017c0918065127616ec158807e80cb000c00e80eb01aa007c00380470246009c269852d0536104c20c8c0d18ee010c001852d0536104c20c805f082e04aa023c02709a603ac296829b0832104c20b801d01aa007c2b280070006158407e812900ca04dc15c82bd056a03bc03b85bb0c2e361c410804680cb009c26980eb0a5a0a6c20c841300b2000c0328b7500c235f407f406596ea158401384d301d614b414d8417082616ec03285a1003a035407e841907fa016402081cf01fe006401781a90ad6206c0b980690b96025c10385df0dee027204bc9d513f6269c45889b90d46148c0e34069812e05e44588069125903f601384d301d614b414d8417003a035400f8561055e045c1498e1b05a6173a075c02709a603f414d804581d6011415780e881fb007407e802709a6016400f8565000e000c20b841308320ca40178161034a2e44629921b209a2dd407782f305fa0c9c6c380471042185c5d6845f04b6111c08880e2808f205c4778047128106960b080fd083200bc2098329082e15341fe801d0032009c26980bf003e04042b280070ac2168449d85bb00ca0af4943860d08861a2c4ed80411fae0be415f81510ad61bcc07182d9009e05e44f389fb134e22c44968831095e1a8c28d80690a722a520bccacb0bbe1f0c36a8777013a207c41487991045058607e8419005e104c20b80030ac2017c0b0893b0b760aec5054161803a03f400184130832017c0178417004e007c003856103ae010c095868d05e60bf415883270246049c0a78511248e173a095c1d701de361a07ec755004d03a600e801f000e000c0a98527024901f60a0814f14b235c2032c413082e009c2b0893b0c164fea022c01d003e001c0a980eb01c600a61668292804f04ac0328045043600a4255854b0aa2009c00e80bf003e04042b2800700fa00640188b4701fa0bec13e8283034a03740709207029e130458785a10e52185402083c1184a1a2c08880e881fb00a400e807d168e009c0188065008a086c05f801f0aca001c0d48bef0ad603f40a8814f0b860a64394936b1b264c340b080e127ca13040468615145a1a1c0bc81a18bf603444a3417994ae37940f38eac82c31594573863b149903f600e802700fa00c40c78029168e0f4400f8565000e315406e846714c213042448483047e39f43c882f30466185454689390642221203ec04500ca00a4013801d003e001c1c0807d229a2a6c06e84c10906051407e8160828b09f44cd40458052009c00e80bf0aca011426384c1005a05140d5899b0ad64f8c17d8b3d0771051600e8029008a122424180650b86009c263802d090e13045308467095602fc1e8858b07ea171c0b0808d02f2065c0408145034234249998d14828b348c6aa8aa9028a31f20d0c73b01021e6c0c989a9135a34ac694861f066505e61fa858b005a2334472883f101e22f447487d7169240e420781f905921b945a686bd013a01040e48aef117105862c5856514190116032802909561544013801d017e007c2b2800700060cfc095802d1536315407084d50e52054402284490b8618ec52693ed0b160fd41818b3d04f6481c2ee9331029b162c2b2863b067e05346918d411aaa35842178d5c829b2c54654814d194634040f38d02829b162c19f814d0f3625f20a6c8db11ca20fc46088e9045a187435f412b8052009c00e8565000e03cc08684cd06a9019601480270aca001c2c2812b162e05340178065021a133419c92010c2a11b446b88c117ae3002032c161029a009c00e83d1003e2a6c62a814100c90586013812b029a00bc58b858500520074263848903120fd46b18d3515520cca0a6c029003a001c0a68161098e122438c4161829a00a42a5801d000e05845a88bbb01c50586013833f029a172c09580290aa2) (ReplayFast.packedGroup 6 0x5840d285310536130c2638071029e3112038c01d067a14c48c585650c7a313400f80070946111426b811100e218bc0be808d046605cc9f18031045608f412587e082fb007419e85650c7a007c08086150d16052c14e82bb12ce21344bb897b12d2258c49a887911e610045f686a70a3e17fc44285070da6099c29d817d09be3b820b9c08d107501c633b8071035a40840b98960835b005c77141a582c2159401380f50c7a037403b8c4d000e110c43881a5035e06b4075811510a106b60d280f5004e21c40b080070aca110c00e921f0c7a037403b8c4d003e0a6c0d681bf0c2a071c0888e67018e07944b040c7818e27b20e3c08d0d1a007400f80070006158409384f3073e16c498a41bf98ce2a120d6c06509a21a2c34380cd05fa0bec98681a8834b05840038565088603d406e801d003e054c218829a82c303d406e801f000e06940b0815327ae03820b0c0f5004e03740d288710aca18f473380f5004e03740d28871003a487c30785650c7a01dc6268115053606b4264814d02c24f840a59075200208b484d4115803e159400380eb0a56055c22381af11da045487f9357219d06be00e921f04c106b600e921f0892001c14d84c908ae1334070814d02363dcc882910f215a280c73041619f12422c12490f8829b007490f83951ddd03d606e8077189a009c00e801f0aca058417d827d04fe09ec0a4868b0892069431d825f017e054c0a78baf0536116c25584c908ae00c407a83f50299069629880d882c3159412d825901b618ea0a4c56505f609ec30a868a81bb01dc6268027003e1594003800302460af434581610536052406c861501ba09ec12d848904b103760018007003e313409182bd0d1615940a4918b098e130c233801d0ac22c7c3dc80dd034a263c30f8992834b31344b040dd800e03742b2863d0006007c6268123057a1a2c30a8b9101d2135c33b807112c2007419e801f000605cc7b990f921da443c85690ff0b2e2ad4714808513fa08349868299142e4424141940282e709247d18f630b2e1a820a4c5f9003a007c0808565000e000c31d830d01c621c4032834f1ee63d444c7884f130e25840e6898316e2146412287df029105860018007003e01dc6268123057a1a2c5c880e9004e15942b0854b0a4a13b431d816b061a038c03c8615023e4a1c979845f0d62009404e9213210d03a600f80070006049409482bd052501de013807701d2058414d817902e505ae00f856518aa18ec12f816a82f3007c00380030a520b4c094417385ee0bd4179801f0aca001c0018173059a04a42928c5514e905ce346801d003e001c001816b0a4a04a469d8adc82d7159462c89c101d60d3c0e5416181d20bcc345868d05ee0bd400e801f000e000c2a5816108ae05ac98e84f3025234ec1698d9482d701dc074801f02c2130462a82f305ee0bd4013801d0aca001c0018b75024634ec16682d30116498c1a788710162202c6fd416185e61a2c17a80270aca2e6a074c2df003a0bcc34682db15b901de179868b004e007c03b815900ca0a6a03bc2f30d161a3417a8027003a007c003800300ca0a6c03b92f301d204a4292852901c60b5456e40e985ea0bcc34682f7003a34ec1698adc80ef0bcc34585650fdd01962b28045899a1fba019c01f02a6001c0018076804f03a4013860b008a1a3401984cf053603ac85b8bd9003a007c003800300ca0a4c1cc931480cb00cc02c80e923ce0114032868c80ef0a4c12d81290a4a038a032c01d0d5d011e00e836a8067009c00e804709a60a6c032864f0065019602380450d1a1364032807721b9044e00f80070006044a03bc4d900b2007403b411385a60e62075c01d003e000c2b08b5880cb1d54023c0450d1a009c0328b75008e196c14d80eb00ae015434840fd803a0cf4099839519c903ae00e868d0ac200b4579809d0b1248442e8404781d2009c3058059008e19a2074c027003a1944327829b006700cc1b5409d803a007c001809782ae021203ec56100ae01542dd40658c1a009c3059201003a0cf402c801f00ca1944327829b18fe06ac019846d0a1e31743a888d5107e21bc46b88c1119a238c1fa8401097a141c15086a9015e01043f14065804e182c00e80450d1a0164023866900ca00c403bc1a30d5e0a62032c01f003a009c30580470536317402c8669000e4804022868d0006158403281a7042e268463282f715be16ec14983cb09de049a032c0030b120e045ea85b100be010c0754047800e016400e8565098a196c9f7844318fe06ac236825f11b620fc54088c4808b009c02c801f000e000c15e82b10246049c295829b099e134c32d8c7f035605aa013c059003a007c2b2800700061584345868705e60bf415e82b10246049c295829b099e131426984cb08864804279839f263a16c404c801d067a31fc0d580b50375007600f80070ac200740138059008a011c03280e900ee01f414d84c5012e2a6c62a80e10d161a1c92393ed0c6630f401985ce80fb0274022804700ca009c03b80590ac2105c209841900fa16ec01680430d1a0bf40d380eb87ea324a04ec045008e0194013807701d2016400e8bd5057616d43458329012e0a6c20c802d163a16241fa866922921d4204bc027003a001c262865127dd01de03280e9008a011c0138059003a007c0038077012e24ec14d84c50996))))) (q (q (q (ReplayFast.packedGroup 6 0x2fb44f489eb13da221c4a589e30bfa024208dc077003e1594087811b0a6e3164038411b80ee007c08780270aca184c14d84ab0236186c31f9263092e120423381a123162a347768aaf1d2e3b8430c817480ab0ae402a88aa8237007c0878565000e2eec03e844710e2045606380dd0992034206ec01d243e15943098ac31502053203bc01d003e001c001856100ee04940948e1b055e0a4c16985d480ef009c03b8a130aca1844195823903424d42068c5650c7a03440a5896081a315943088b531d5901de00f856518aa01dc068834f0c7e058c2b2863f003e001c0018c750a52048c06482f316e9034600f8565000e000c06e4077804e01dc00f8c550aca001c00180d103e6097c63581230c764fa409b82d9142a0a6413e858b0062093c07ac239003a487c4608ae51109034600f8c550aca001c001834f0c7e03440918c7502ed03462b2863f069e009c03b801f18aa007490f8117026e03442948a1501920bd411986131f9a03a600e83950236396206cc01d243e2a0a068c5650c7e0d3c00f8c55003a487c0b5887105363e24264898312fa0cc44c34077803e31542b280070c22110c11c807701a20d3c31f80d901d205ac43884f31f2e20bc7d0919f07b2251a074c01f022e08e400e80070006158429483991b6a0e7c8cf808b00ae225c40591a51ca503462b286110472001c221801d003e000c2b081f304be31ac091863b026e14a416c84f305320e7c02b80852426202c49c80d1234a386203bc01f18aa1594003800300ee03760f9825f024618ec5ba82d9033101de00f8c550aca0d3c31f80d916ea045c17982b900ed03662b2863f0472007c003800302462a1463a887080ef01dc57c8870815f14946ce40959922004c651408d803a007c057930513f901f600e8565000e130459c40779ec63cec6c881c111ed01c612f8007003e000c0948561003a0e8c2988871022a059a022c01f000e000c9d04027804e01dc038808d05361a7c0018007189a007c022812300fa186c255856501d2498c06c84c9012a05a412c806705f6099413e868d0d1631bc01885f908da04fa04ac07700e2023414d80e909922da406c85650d3e498c0138003000e313400f8045024601f409380dd0632007451e814f012a03d427981490d1a4c3498e8c7f015e05140dd4149800600742b0807700e202340038c4d003e0114093802705361a7c06e812300fa03a426480d9147a053c04a80f509e60e7c2da85f9017e0c6430d84ab05fa491c34285d1240e0f3c2b5817d2445025618c801d003e000c2b0868b0d0e118c17e82bb248e4c343dc85d118fe06a404a83812446010c1fa8a7881d3009c03b8071011a0a6c34f8003000e313400f80450246049c00e85650ac203a43db8489147a053c279839f040a18543458687248e16c42e840e9804e01dc038808d05361a7c0018007189a007c022812300fa049c00e85650ac205a455b80e905f60524346868b0192503407a8615098613cc0b9839f079a20e42d880b5162e0fd443f8c9881d3023434f85650532096415b80c90c2a130c0d6407d8aca131c54c863e808b01dc038808d0536009c2b282bd0d160114013807700e2023414d869f057a1a2c07a8b9101ba19dc00e856501d2112493184c9261a4a1c98e8161053231fc2f2814500fa2c5c1fa8d631ab22ecc6ae416184fa00c4992413f803a235447288cd11b61924085877f0fb503a6013807700e2023414d869f057a1a2c07a8b9101ba313400e801f0aca001c001861501d212243af84c3281a311c14c8283027e20e498e84f3025205a4033816100ae11b446b88cd063623420b0c0410b422bcc1fa818915ae2c5c3c681651a4503a62b2934d0c7d03760388077011a0a6c6268027003e001c00180e9024e0af45c8868b0bf2037430782330d3e186c255801d0aca0994141828504f631bc064918b098620e40cb88d511ca20fc46b88cd11be1004353864902e213f4289867c81bb001c03b8c4d003e000c0748127057a1a2c5c8802700e2023414d869f01ba159430a84c908b64a1c0b09263099a4c341808145032e23220b0c01d0aca15840b484890c7e28f457d82990bca174404c807d18b60582074c1a500ee01c404680e909e50696013807700e2023414d869f01ba007c2b2800721aa120408680f509aa18fc345868718ce115417e82fb261a09640d48c7f029e2fe40cb880881d3009c03b8071011a0a6c34f80dd003e159407482fd05f60adc0d2814f04b2032493184c3098e18540d6c0730d0e50340d441a581d20adc17e8003003a15841cf807700e20234013829b0d3e037430d84ab189a15940b481f1017e12242e8863f0b622bec34392070bf218542b58a150b1605140bec019070a191c4c740e980ee01c40468003140a00742b0839f004e0a6c34f80dd0aca1a3434586970b621744074816903e224ac9098489188e082c2f4863f0c2a2bec50a816198fe0582074c01d00ee01c404685610ba21a342d0868b004e0a6c34f80dd003e15940a78ab700f60a64074861524c6285426687c7261a00b40b0c3f5162e3532074c283050a09ec2c3802b06fe065c56b40dd989a007c003800301d2048c15e868b01ea037427940f58aca001c86a8481021a115c26a40dd857a2e4400e931d16e9023629b852901d101c603b8027003a007c2b080dd01ea) (ReplayFast.packedGroup 6 0x164003801f000604a414d805b0cd2055c0ac81270b06068c0168299026e02c206dc007003e000c0948059003a15842678c7f006219544d08bbb0b9901a62b0801d009e016403489a11456069a034c007003e000c0488129009e0164034829b02a605640ab853700b609640638c0907020fd410140c7803a3de2034c007003e000c0488129024e00a402780270aca131422380c700b247ec26784cb2402007419e84c50aca185c0348bbb04be0e2406d888514ca0e540748349185643aa06dc25f003a0cf453893e11ddd01a600e84cf067a132c32a8068818f001c262801d0a96007c2b087ab01c2194c55240918052013c02c8027003a0344048852b0536133c265807d018e10c49f686510caa08e463f81ab0169031e048804f0a560a6c0688029004e031a05ac5650c2e02d407a8ead03223a5a063c4cf003a487c2b080db0baa17445dd89a10ca2195406340db8996133c9008059003a46cc03d8ab7005a069c1fa80b50472196c3a840b58aca185c6694091809e034402c801d003e159400380030ac2048c62a80db04b202d429486410baa17344d0820f181200c414c8091026e150a05ac04f01a2007c62a805901b609641a7801d0006158414d84cf099601f427980dd073e1a7c2ea85cd042a268410792f718fe233c98e80b51349036e00f801d01b607bc4fe40db85ee007c02780d118aa00742b080db0a520b6416e829b069e133c2e889a117f200c4405869281bb133c265920107c1036e17b801f009e034462a801d0ac201ac16a80910b9903462928c168123013c4d080590aca19041a78c0917f200c41fa80fc80d700746ca4029809e17e4035802880b701dc00e87c1003e159402d4077803e001c9ed405b82a605640ab825907d100a62fc804f004e007c080807d047202444ac8849128e12e428280d11e023a9c76586790cf63bec49c805b005221dc09886f50f1e036c03b826b049214fa06dc01d128a016450081f30f22252c05f861b0a3211ea014c239003e043c1578029112d016e11c8959128e141400f81010632016c22786ff10ed03462fc8239004e25640688947003a000c22680dd0cf2036c7678eb31d8a1d5c2cb832d1d920e9460e40db8bf208e4013895900fa03444a3844d01ba19e400e800301b605bc75e832d0eae0e9466a8eb881bb08e402c8ee51d62480426787530cd62304956819119ad036e64680d19d0e3a6c9b28e888123013c03e80590bf2009c00e809101a23a2c90084cf25160a6c335857d06d503462fc807d23ee08b45e38eb31d8a165c900832d099e0e9414d80eb183a3b22048c5f923ee0c642268a2d13ba005c74d8597232e3a6c00e80030ac20e8c4e884e31d1d016e02c856124020cb4267805b0cd615f42dc407d803e1594003844509da305c2214077926a25e4300896880d7016400384cb00d60a6c23086890ccd01ae00f84cb053613b4230404f804e007c2b2807700d60b5c02781f304be096413e827b0c2601f40ab829b0122068426084c90b16031e018809988da03d2048c4ab0aca184c30d8ead1d2e263c42788c903221f6203ec25f0aca01ce573807196de18ea027c06b004e15940388255009e184410281a100e6334c0078e9680e7013c013806b00e2095410281a1003e01dc0a9829b01b613542b2861106e64d42027c07700d6007c0a980db00e2095430d829b0956007490f814f017e009c3df8561099201cc11c8c47026a47ec15985f908b6174403e8019009e31fc2b580990c8e217c42c885310ce024441b40998f7e00744e4888b13d226a44ff80918a321434412407d9422000c0a28af70702488c1fa809514f62e3c58a81e715c223da039c06b00e2095430d801f00ee054c14d84ab003a036c90f814f05ae009c2b28613158601f4923892b1442316c01683f5162e2994039407d803a01ac03b80db243e009c2b286131586007c0a9829b0956053c05f85610ba201f401880f5070209d40cf80ed14ca1b944a28917102e1af43ae407d803a01ac03b80db243e009c2b28613158601c412a861b003e054c14d84ab029e02fc16b8101028a1b5c10c819b003200b42b580b1008204dc039888504e21a0c0769251025901ce00e93e1128a255449e827908021d8a038c01f00ee053c00e856100e101ae03b801d003e001c2b0806b02a6053c070829b091201c65dd8c4480d701dc013856500d6135c295829b00e2184c039863f24c6120423381a1155e3b448c68efc80e701c403b806b0a560a6c5598027177601cc50980d080e71594309801d243e21c454284c9158603640a680c5130d01c603b806b0a560a6c55980270aca08e4575845b08ae284c5b49263177621c44b08e3303ca261a035c077004e007c2b28007000601ac11c861100e20a6c22d8457098213245b49263177621c471980731706049a039c871018e47ec0f2828327c625dc4b18031047a23142b98d6080e3007c2b281590a6e3164073807080d701dc0138565000e184c035854b0a6e14c462c844710e201c4230815a80d701dc03582db004e1594309801f000e0a6c8d9807b00e62eec03e8091088e21c4087811480e700742b2863d0c7e130c2e28073005a0264147899a80d7009c2b2861300ee046c035829b012218fc93181a123164d42048c4ab0aca184c00e8007177601f490f844710e22a149058ac301ba)) (q (ReplayFast.packedGroup 6 0x15842e880270aa2484c07f40558052009c2a880070675013e5bc86e0808b2c5c00e921f113a2b9471b4029804e1544014888300520354069856527a6007c0a780548053035400f815101a6053c2b280290c820154013801d0ac217ac2e640338bda009a014c01d004e153400f85650ac203244d18a290ba2491c0f88c6304162cc420d921b0b762dd4346805c804f007c0038029009e00cc02d802701c603cc88d402780b60074027921f008a00a400f8565000e000c2b087150c7e01dc0358b6f00c60a6c34f810d099a1344032802705e60b4c0898f03240229c4091839f110a2dd402b8395151a202c95c40638a964ebc031406b80ee01aa013c04f0aca016c01487150c7e009c26684d100ca3c0c0d080d9029a426c124910c80ef013c2b2805b00521c5431f8045004e001c909813501f64bcc08e86130a9613440d08db5019a48044388b3b035e0534585910c80d3092c1248f9080c7007c003800302f214a4917405b803a158402d804515490176021812a80b700a413f8033003e001c00182d904b203cc069829b0a5204a409280d70a9d00ce02780290aca00cc02d8aa70c7618fc16c80de80b700cc0278029147a03fc027856500b600a401384d309a2017202dc04f006628f45cb80288067013c014801f000e00cc266829b00b6047a019c029006603dc2b28027005200cc553861104be013c17a8b3d050a0a2403b81a110e2359c82a8ac7213500ce02780070052007c01984d10536016e0a9833a8067013c2b28029004e016c17b82fd060600cc14d84d300bb39142c586110131016e0278045003a001c2b0891100ab007400f856102a60544828404f8052007400f800700061584263829b0a62149429781291c361752022c029003a007c0038003008a131c14d85310a4a27f4023ce1b02510116014801f000e0114268829b02ae0274012833b01f101160148027003a007c0038003008e017402c84d30536143c0228157013a04a44fe8a3f0a52013c3798714809f007400f89fd00aa019c2b2861b0c820b544518259053a0ad405f805b0d4a018c034804f12f901760238029003a007c2b280070006017431f863b04fe0b6412c87ab029e322c37385290246228c14d813701e6023202ec01d003e000c03c805d02aa022a02ec07905aa0b7402e4079808e00a403b805d04fe4fb4186405d90e2017203bc01f000e000c5dd869f0a5204a202ec047130e007c9028047003a487c01480070006240414d80eb008a055c04e816700aa01e40948e1709da253c0f28b3523e1011e02380d7167a00a4013801d003e1594001856100ba07cc31f80770baa21c416786730526184c15782ad00fa04840ab807b07460a6c56f84cd258e06840218dd280fb00742b2804700ba07cc31f8077167a00a40018085147e033407d4077803a007c5dd8c751c3627f202ec04701ae2cf400e8029004e007c2b29205029e322c37986e71422386c31d8a3f0c2614a42e28589053603cc04c404781ae2cf40338029004e007400f810109a60a6c28780b102ae26844fe82cf1c3617143398293053a0ab402381f30f2202fc30d805b0d4a018c034804f127a22844d688cd00ba23ea034c01d003e04044e688a7128a235402e890280c7007c08088ad13da252c48488db00bb05b40a382cb04de07f4951405b803a272c4d589eb009f12bc13140478052001c38d4029804e007400f8561009e01640148069008e268406b81a70352160c0ed805b060202c45fb829b0b721314265865b06e2195454d807d242e0f3c3c880ef104229c48a1405b809e011c034801d1342158459d85d0808f01a4014804f00b2009c00e801f0006018c19e8031008e0a6c26284cb00fa480402e807718aa022c0f9805b0ca2195490b83ba80ef00c416780e701690176018801f021e04845c180b480b7001c02780470536131403480590f220384265807d00c600c400e833d05a20d3c07e83f5040208f4059874b041a2a04151404780c600c400e833d00d2013c02c85610a96011c3c886691382162402d8bbd07020fd40998967103224640368cad16fa0e5202dc069009e01640238791138203ac0318031003a0cf400f815713fa386c06884ed069e03f40b3820114de08f2023c069009e016400e801f0aca016c02389fd0162386c2e280d118aa09a2023c04f00b2016c03b80eb00c600c40348029003a007c0018047177a0e041fa880b196e32bc65d8ca719463294658864f09c632cc04a819300ba045c46f406380d2013c267829b00c602442be80a30163007400f80030ac2055c04289fd1c3614a454840a3809e01a403180910afa00742b080a31e6e0a4a051c069003a02c2048c4cf0536016400e87c90cd1018e02784cf053601a402c8027003a00ac04886690cd61f043a480a300c602c616982cf1b29018e2b280030526039c17e82af055a185c5bf832500c5028e0278059099e0a6c048866900b619ac0758069004e007400f85650ac227f404f80a30ce6386c5fb86170a522d2c90485bc8123013c267829b00d2007400f85610afa0dd4048815713fa45ac70d4091809e15f4267829b01d601a400e856101220a4c16985cc8123009c001856105fa0abc1568b7f0b7247fa034c04f00b2007c0038003012204a403480db053614dc02d8669016200c42be80c68163013c048806901b6) (q (ReplayFast.packedGroup 6 0x6c013801f0b76011c213804306de2ac40278085021e23da027c02511d6000c00e8561074a0e7c01180270a9a243c8d98890808f15841d285bb000e000c00e839f003600940138423015a02941948ab111d600a635681f0800f010400d8023004e153400f8007000616840eb80ef0d1a2e4415882f30086048c05281688037009c001801b0842109420e85e30bd60ca402e80610052011c02783b12551013e0238029004e006c212841d0bd6178c02e85e70356234447f81c50101011e013801b084a000c20e85eb0bc6017403085e7035610842b28561008e208c468862d132d011e014802700361094001841d0bd6178c02e80610bce06ac2108329003a15841cf833d16ba23ec45c88070f9500a6013801b084a000c20e85eb0bc60174030801d0ac20e7c2f381ab08420ca419e804e8037009c2a683fd003a007c00185610ba217346da861b003606ac908820b0ad6015403381a705f6016459e82831d9a161421193f1157e00a4020921b00be314c08885a1008e018c2ec8bf30f7a20149be883280c71fec01383fd003a218c4e389f7159a27ba023c9b917e6208a014c0270b0a0db42118003003a1584766839f0ad6186c1fe81d317c61a340778bad005204bc47b88571372208c4dd81ff052900a65818b00803700742b085cd0ba20b740138003003628a4211841f0c12024c19e839f065202840148be3008e03bc027c139119a234445c807f15621fb41a48dc4808f007c003800317223134091401b804e008c2a880f9003a15842e685d105ba008c013854d003646cc5218c63009e011c41f811908360aa2027c01d0ac2174401180270a9a46cc1fa841b009d011e00e85610b9a174416e801b18c6491c0118027003e019420d921b0b761a340778cb51a8633ac69b93571a49006e013801d00061584031801b073e106c1fa80648037018c00e8003010a009c053854d0ac217442e68db505ba01ac1fa841b0036307c2c38fdb00b20a648da86c503ae1a1c02380ef1482010c55882b51042250200dc01d0ac217342e882dd0046007c00188cf1d2601b4124801b021e0a4c62682ad00be010c2db80ef1b5901b6011802719ce07cc00dc81b0036213a035c063004e019420d806b149202042cc8081004a454a035c027014e153400e85610ba217346da82dd0046000c60f858700b20a648da86c503ae1a1c0778d4319d634dc6b28d251a222904124821c80cb00742b085cd004a008c2c488cf0e7601949168d2280cb007419e8023004e15442a68a4b00ca2bfc329886312ea03144f34065803a0cf401180270aa21534525857115fe194c4298963018a267a031c027014e019c00e85610b9a174401185510a9a0ff4471880f040e018c444809b0d9a1b543bc87c30bb61684032841b067a2c5c51c8aff11b5019602e82a880c7203c47180270ac20fd420d88d10b4e011c02e85a114762f8a02ec0031b85009601381df1436077c013801d21a2009202dc027003a4b5202ac023004e15448eb8aa70512232a012c1df003a158401285d1009b009c2108425133a00b4144819a808b31cc016402583be00940d58023004e154400e85610ba2108421280f907e900960ef8027003a15842e88421083a007419e832902762e3a011c027003a007c01180250842109420e833d065200b437385e703560fd4026804500aa016c466880f11aa01b465683471955016e02a8027004a10940118421005a007400f86e70006158420e839f0bce06ac1fa804d008a34cc2f18329067a065c3cd8999103e2654036924c80ab01340228027004a10940118421005a179c0d583f5003a007c3738b191a45013600e801f004e009421286e7004617145d74045804e00942128023084200b42f381ab07ea178c001801d0ac210741cf8329067a211c45e891f123a1b24524879b03c100a6013841f0ac209ca012c023004e153400e801f000e000c2b085cd0ba2077c6da82dd0df60094014814f14520e7c92381f118c6109c149820b243616ec1a191e10d1a03bc02280e1092a13cca0340479086204c00d88b8808b009c2a6823f0ca6232c022809516f2231c45c4045808a355c0079036808b19c402291531d39011659f83d52082004c6e64029803a009c2a685610b9a1744011801f000e106c20f86e7005a48442c483f50052038411f8653162e06240228d231ac634d42cb93c48053009c20f80230836007400f86e70ac21744016921107ea16242e682dd248e0a4c631854d1b6a18c458b81891a1e358c69a8597205223da012c023003e001c5c48c548047009c00e85610052011c07880230836107420f802f0b9a174416e89c4804700a402380f1009a000c013802327e20094027c01d003e001c00185610b9a174492382dd0526318c091921b16e9008e00e8561004e109c01185cd0ba20b74598404d804e26742f3819a808f00a401385510a9a007400f80070006158402a8047083a0e7c026849509e6016a026c003003a1584013841d073e0174212808508420ca419e84670a9a007c2b285e30bce17ac247905109b20bcc026868d24364ef45d481a1009e22444d7872716b5013e00e833d009d0176013854d169e009c2a8801f000e000c02dc129167a03fa023c0550052009c2a6801d003e001c00185610b9a174416e869f092a016c373841f073e13cc023405b803a) (ReplayFast.packedGroup 6 0x44c012805f00ee04b409090232042406c80f859504a248748f18467032a2f446824121804a017c00780f91a8a351c0908d40825b04b4097905724f2461a097c02500be09242ca935701f2402c6e78d02825b009402f800f01f204b46b191851ad104b612485950e1d01de08980771fee003c07c8cc680ef044c03b9279025a4b3c82b412d9d320e1c126812d005201ec07c80c480ef044c012800f00ee03e46b5824d1a7235a42cc8c1a80ef004c0078113070e01dc6c5807b005208ec6d0814309d22d9c5564077870e09340968029017601dc5838c92822718bc0898ec526ae3ad2089c62f002e3a2400b9279022638fc743412d828613a49ad412ba15217cc03041278b32165485e41238b2a4362090c2510b2a49ba089cf3b26ae403a07ed22b01fa494a085c54b08fe0d9a02fc05f05d2042c2f381128217017c2f3810a823f16642ca9066823b13a4920876d22e21f9c642411b8b321654857411987a2490208bc2cf052504569928ddc822711549fa411189e213d2001c3170005043e2ca93be821b165c0ce410ba3820fcc23282e881ff09349a440fd86120d7c8898535061d03e65e880f786be4b749fa40f58aea46f2049c09f25b20bd417d937301264982077cdb900ca42d2076c07d1afd03ae87e8f6b003e43c2074c4e51866313c8bc935a8087139402140e7813e4b6206fc0131b61037677482271db5036e87980b91ed103661a0912d1f16127489d40d79d6a01946bd40b183ce02c2019c3d50bc2079c2cc83350e3e1da40d98033071d002e01b800a81ab3ad41848eb681a7164402140d18b3201fa066d16922ce46f48ca83ff07a64554281862b066e11a48f940b1816246fa064c00f1989002e189800a818f16fc6c940c5998235da05fcdf900d637ea05ac0171d6902ce009800f192502c60bf8bea815b004c6bd40a7877e1ea470640078386001a052c0131b01028e0098d84813b005c0098db2813311c48c94095a46e156a049c1b903be476203fc7b30d6e40a40da404380864652014c0291cd9013e188806a805301fc014404789c643a4021c44922da0cb2017c4e3027900a673c802f008e010c0148e6b1cf6024c73b85f5009e0252049c5f50f6e125405c8455088e024c27c40959ce2064c8f182491ca100a602185f5012a00bc02383111cee126c22c80630f6e163473a92cb06860264014836f256e002c1d282e3011e026c21f84d715fa301c94d8ba31c15026e246829a805300a404cc5f50a9613e46f140959cf200bc02380430bea1244012835f067e487c87b9116812714a488b402f805e01fe0238e7700b23a0a017c047008639e47358e770bea01fc02780911cfe46048b88e71045a0df472885f50f6e125405c802e812317d403f845918c24d842d7832c805f112401784468007000c91e408f80061422046c003172902060018c4080ff000c8ea407d8006456a03dc0030e1501e6001922880ef000c924406d80064792035c003046d019e0018bf480cb000c93d400b8006002a031c0030ad1010e7368e81008e39ac0218e7700ca018c033859524ae39d2033cfd31fce3fc4125846f0c4e064c1908781071646f2031ce77160e003c67d8cff00c633da032c0651d0601ac237806680d716548c94067801e013467c4065a502003c65f405586c6015202cccd5251a43a2026c0592559010e7358047008639dc02691bd229639c4125818b032639ea027c05d009d018e2ca92708087010c73b806506ea018a032ce831eee46c40318e710496062c0c7858b13e600c2021ce7900060c442f9849b08b24754956858d197e000c021824b04a24dd40054063811e32fc2ca8043049639c2030c003266d017e0ec91910b664b0a02ec0030b36475202dd0dd257e4c32012c025004d011e0238e7280b3112487440538b2a014a02ac33f08ce4ca2029c46f2325013e2ca85911fe501362ca85991f8d011e00b8e6a80670e9401940438322478a019c1b90d2100be303852909f100b621f92cb256e17c429486368053116495b91f92401009e21f92b706be4a7490f4025891611fc22c8a190535008e2fa92e6803f124c1a0401d8006490a00dc0030361001e2c98bea8007006c01380030836107c01680230aa231ca001c01b0046009c00e8003003e0094213800706ee16840148ab700ba0184077868d05f606a493f91e08053009400385a1003a007c2b085d10b9a0b74001924718c61a3403080ee804b007400f85610ba2173416e801b165e009a003c01d003e15842e885cd05ba0094104805d0b6e31346318067000e26345f9881a804b007c0018561000e009401180610b7636f46c7922d1b59007e00d80270bce0132003c027003e00a42f380068053006c013801f06ee016c2b58019004615442a683fd003a158420e841f1d9a00a403385cd15fe00cc444881f104e00bc41640338036009c1bb856b00320ff400e89a7138e279c017c10b0efa014a014c027083a006c00f8033003a15840148027083a0074568401f8036009c00e8561009a001c20d841f005a00bc1448a2b0351001e003804100360094013801d0ac2247c5f1801f015a0294014401f8082075c00e801f0006010c0238085021e2602023cbcb004a247c01180270a9a00748d989af16f1001e020801d0ac20e940038ad503ad001e1d28007000600742b0839f0082)))) (q (q (ReplayFast.packedGroup 6 0x88c8d48674819f03cc2448a9a811b01f498f4089847e4baa043d19f08922daa033c00105fe1772013c07d1b3d009683d904680474b041c8401f801e0e1c01380d11989002e583801f0046002c2258ec48047008c0128028803f002c00890e7003e002e583800a805f004c6c1400b8046009c73b8011005e409c113800a805f3b64013cb070046021c01780271dba453c0ed846707a20e4c772402f811a022409380270262156c8de914b0626019c067802f205d033e5a08e5a811b008c01440899d42022400a83130022089c0468d788113008c7364087805200441138313011a4d9a012c313011a04c2011cb07004a008c7644025810e008c01280172012165c8224025804a42ca043c02300220c4c04480cf01aa089c3d986b7010d03560448023204d033e04480231ff9022600b802300fe42ca043d009026a46e403e813280472c1c011407783ce4f02011c02300ee2fc4640407780224d3a01dd3d511c23d22011c0231d15009e0088eda8047008c0938b7a8047004487380112242165403f90b4803f4064008c023003e008c9d88010804b00fc6a940118046009403b801106c24e7c089401180ee0094011802706c24e7c7b3801119c1009e03b80250076008c1b0939f1d8a009c0128077010e008c1b0834107ee122c044803b0ce23b14011939f019e008c1a0846725ae0fdc1288f7723c6485436e91b1031e190c952858703be4bbc86b40cf8022351a043c02500ee16b4011939f25f101de011802506c24e7c03b808700460d04245802507ee022401d8671230d021e0118025273e0d840a28023004a4e7c1b080871e86004466e40898d5636d43304087804a00ec0438ea500464e7c1b083f700f2166412692ff23b61cdc39981df0ede1aac04480111a5633cc0a48d2481133ecc841907f09d2155c087408780464e7c1b080d48077008c08583eb27460cf42458364804b008c012803b1eaa01e47ba842900460cbc01f80eb0b320fdc78d80871ece13a48a987f90fca077c07e8f6e8077008c03c8025007e008c1fb803b010e02247e890ed21fe443c2cc84e923021ecc3fc87e70d6e0434885408980460fdc01f80250076021c07a80cf2202165c04440cf80460fdc01f80250076021c07a8599011309441a0846707ee03648c087b30b361b643e891b1019e18a495281410d1e077c04485d30c9a2d7a07ad0691f6241b483b859923021ecc27487e70d6e1fe4086907281b309448c087b30fa246c49a1907080770094011834108ce00fc1899059214e42b48518fbf04a242bc043811b09d2427c90e87f9025642aa012c0ff004a00ec07a8143004600fc1fb8429065e03dc06c8fa31e4a3e842cc84e923fa1ad43f281df1f3e03f63478adc81ef092c07b83331f2503de2cc918681eb03fc01f80f501ee16642cb913e81ef458401d40f58076008c1a0846707ee03d42c6811e81eb461c01d4087804603dc1a0403b804601e401280ff00460d042338c79068600fc1fb803b1e2e3d1c7a78f5309d21ad407a859b1e9900ee011803b2136051c800403b807e093497f8ba101f9009607f80230682122c233803f18f20fdc18985f300c219c4091802500762cac043808503be050453487b323621adc0c6824b27823e8a012c03f062617cc0308671024600940118429065e052c8c09171230603647bd8fa31e4a4e5c7cf414b807e19c48b04123804a008c03c8e55259e420400a8011024505261d4810e81eb00fc7a88f4b1e8e3d3c2cc80f4828f00fc84885990a8e003c091cdaf182634a207fc02300f203fa08fc24903ba49f435940ff80460d04233803f01fe047c0918f591ec23d8c7ae913d04964872091c03f00460d04233825f01fe047c63c93ff0492048c87092b3219d048e8c38147024643220a3c2490476461c0a386451645051e86f90cc823f41748318f3f20be419408f843c81ff00fc18985f300c219c407f8147230e3d8a0a3c249230e43849a490da81ff419c79f906501fe41820a2cd29002242020a1c079004504f6605900281fb41741999092804f004469f4023828603f401f813d0046009c82140fd827a03f41ae814481fb050c09e802301fa411480b8f33049a0ccc8044143807e050a0a2c33f243e0f9c3f84143827a008c5838ccc827f165c03f400b801604d209ec023027a00fc747413d804600fc76c413b8bea018a09cc0171dc904d69bc8dc10026409a099ce2d002e384a097c4e90d6904869bd8eb4823b331c0078e88818b02cc0624115a6da396a02fcee3002e3a62011c31300be12442fa80270046487c03183d10b1a02ec2fa838700520454762811d1dc9045600b9355023a3a6a06ad3251d69009e2fa8491062649ac0138db7243e018c2e4911680eb4b8496f405f80be0354184807518f5035602f838701fa045403ac05f065e0484184812f01aa166403a93551d8901d60f386b3047e434c0a0807507a248aa06ad37b01a904c69b38d991afd04be184862e8243017c1c380fd252e03e40908eb50f9e40b40078d508243005c0088d130f9e340a02fc121160e017a096c76f021d017e02f8dd500be4a22090c05f193a003c6ea4113a1da00446a240f9a64a3b1203bcfc500223b8a02fc05f1cb201dc07c8f3d1e7616548c340f9802e003c089859519e203e47be4113a4ea399a03bcf29272603e40078cdc80bf) (ReplayFast.packedGroup 6 0xc4c00280a9027a01140a9809f22be020c0aa82591832096400480050296015a022c13d01520c5c004856306260014022809f22be020c0aa82590296306402bc13707ca170c18885630abe0c5414c80e70466084439a87af26b20f242dc81670d15011600c813d062e00242b18005062a049411f825926460b6417982cd05ae04a427982330a9a152c29280fb0c76011402b8b9d24ca006418b831108be0c4c2af803123ba193c2be868b0b7605240b7917301f1049609e83170012158c189800507d204940af814b862e158c18a84f31a4e1494320412580320c5c2b1831307d204f40548009062200142af831505e60bdc0b582d30c7a1904262940b173e049438a845f008a015c5ce814b006247740be864f0afa11740b785bb01f22f3412481c311e9052e00c8233062e0c442af81a90cba193c2dd868b02922f3422e816f038603e412488f4829325244d989df13ae168c5e4404586220c4c02292d90b061d2209ec0a9027a045c0a9413d862e158c1898005013e180c041810b143e306208bc315062e13ec014823b13160c5c1888315027902a60a59247022e05240a881f10152082c96c4151862e00242b18313000a0b5434d82db02ee190409484c5173d052e0a483170012001418a81ed03de00dc14c8137826e2eac0ca4149862a00a418b831109f6050e11d898b1f7a04f600b8fac826b0c4407c813c825709fc13e933e8217001416a82d701050416188862e81af00648de405b8032156a01ec019268200e200cc05b001e016c00c815301ae1d0c1e6803d07e21d5c98f40f7803201d206bc05b001e052202dc05b1d0e005c02d817300b63ad40a58c2d0159016e07b81910b2e016c00b8153079a369202dc0f701ae06442cb805b0b2e051c77240d781ae03de2cc812a81af06442cb80d701ee40bc17f815281ef165c06b8105185a03da082c5971dc9035e2cb8c8080b704d468a4035813e00d40a78b10808f4ab41ba930d0996016a020c0ad1d0e0324023878925e2010421483191bb2035c05082492719011e75d8789008d03be0ad869f1879025600f80ef032605848df926f002e003c0098095026903be0c98161237e49bc12480190216005c00980958f661ce4082811d237a1e842ad87870e1a09041228249032602540f181fb03ea15dc2bc81850976192475b87d323d2050c9948e21271a03ba0a1c30706623aa43a08e6f01de3882082c229044102565ed91bd0f424a842ad876f0eb61d1c17892730e561e3c3a287c503d2050c082817b0af2101c25d8357275a02540a884e108f505ee2b68c26820b2f6c8c087e7237a1e842bb857b081a1ed41d685a31d6e19bc04a834d0209050e0bd92ed2181042e0c991bf24de08fc00b81df0ab61dbc3ad83871e0239a40c481430052042c93b41899dca379c9788ef082c30e1c2cc81728287455c77841098b2e461c0844015802e005208ec13f0213165c07c40d589d2043c3b780d481f33a2400b8109007203e40ab816081f303e4084c03902860a1c091402780fa377a00ac153002a009a01cd3550071033603e9366807300e40668108807303346ed4025877e00e4012410d816231ea084c0b102a5033674480931d8a37249b840939d12024c08480cd21c5042608680931d95033687290ef18963124873855b0f0e33542718013232a4ca428184690312033201bc4fb006e13ca050d1bd23c645548a5818f031a2f040ef8343086d02660078ccd013232f2049c1971d8a024c05080b90176000437583f10b8210ec27583b70211024e05d80b90002050c08e80931d91044e2f983170225065e18b8e8900fa4dc20acc23f02b105fe07b8e9a82f716540bd417785aa480a016c02d091a049a04bca5d256e116405d83c502ee480201bc037013e0fe404b410982fe281a050d19f08aa04241df83ef073a34b40508bb8832b00d499e40938b321eb43908a9701260e940c78c21268e46fa0c8c5970b263c32006cccb001a36020c4c4e30b32460466a87410fce0ffc1e985490eea48341da40998132335a0c3d3251dad011e0238ec282ff0cb49008373280905f646c896b030e24920bbc177070505e60ef8ffe82ef152c26184f9087d05d601f8eb682e73b0c2ca8eb882e3167c09dc317027505b60088f89011e3e120b5c2e102521a7427941698b3245ba0b3c6510c29059603e8e3682c743749458c6e82c300fc872415b8d5614cc61e415983be455a0a2d2dd19da0512017c02f1d1d02b60568e86818f029474640a7814e031a0abc3870015054e6ea8e851d0e390474d415187aa459a030c31700c1053679a80111e6102662ca809882973af42c78ec280bb0ef402e8697065a10e41cd4149a0a640442c7900c828f0f0c34b83bd0f9a0e6a089c59f00c5022637791710111044622c919e81bb044c06e4109877e13c40888b05073902263c284e7249e088c0448108828b32e424c40c780020e9c1df80c70741050e9b88e88826b003c66b413380223ada07ac4e901e904ae2cb8ef6824f2edc14d41238016047208fd19d09ca4a3a07fc4710ab647bc3ad80fe8237004c6c34119801601d2089c44b1dad043676a80471d91042e99780f6804708848cc873708921dbc01140ff88924cac90040fd8b2e0d6207bc0131b1903d608c810c81d7004c6c540d983823842069c4e301a503562ae87370fd2)) (q (ReplayFast.packedGroup 6 0x2f4080809b008e3c5479980d31e79011e04d81c302d2397a019ce63003f024c0a9859b0b42002405f8033008e395406d80630bee186c0268095009e007c7c1404f808e16b472e404d813603c2023c09b1cbe026c0498153008e023c30d80bf1caa028c04a80ab1bea37f46f9804d0131011e019809302a602bc03b804702c6069c90882f701dd00ce00184330b36013c05f809302a6026c0198e5501e2007c02b9338817f03e47a040338b3617e404980090066375c07d80be8067024c0a9859b009e000c057809b00663d1c7a98f491c963d42019c59b009e026c07d80a30066412207dc09300ae054a057c09b01f6030c6eb8df51bf64ae405740fb81e23a92049ce551ca6024c07cc0e11ea9024e0498e550136397400f80f19f2604747ac40db88520044001816d01b605347c38037849600da049ce551ca6026c18c832f1ae6024c02b8e670de21ac42648009011e020423040a380823d62049c0931ea9026e04d859f014e35ca04dce5b04a6395404d934b1e59026e9e8938b00561ce48c180171e6a05c479d4097814e028a048c1070dda1bbc3c1876d0161021601f8ea480f7055c94b407785ea0c0c0f880ee807300e4801406981aa3a92016c011018d000e07992b7074a044c00180910be6116401692ad14ba480405c80bb0686130c20d802900ee3a94233801100d21cc48aa914b066e3dfc8948b41206101a6111809b00d100b695b83a50226000c04885f308b20044062807b14ba0f1452d8097047600a405c8127176e00b4297853104be01dc752806916422a8c59381030cda29f45338b2480ef13a407c400388b210fc196800308b217cc196843f09ae02449fc8c07017602e424d84f90a5603ec75280f1010a1c8c07f807700a6077c0458de081ff027c7ac40fba7f202ec04884590be60cb421f83a509ae03cc01480f9821e02143b640f381ce3a7a078c0e12145039e0708eb281233ac40088ef101223a6c76a80571e250246078809101cd03c677b811102fd039e22c87b71cd2039c07090ae81cf3c1c74d8b410e22023c3908f0d27320102001c3970005038e070906a81ab030c6eb401980320352070c01901f1024e00c80928073006401c40cf803245ba061c01925e1030600c83588047006401140b18032047a021c019008502be00c926e81570064058407f803201fa054c01905cd028600c8662813f00648b0408580320892041c019036901f600c917e80e700648c0407180321eb202fc0192371014e00c81b680a300648c34045803203fa01bc019183500d600c917c805700643d9400580fa041400c8135000a0114015831706220c5401b8035028600a201ac0cf00690016022809f00560c5c189805301e203cc0398005029e239c02f8019062e0c5402891872275014618a8ef5062a0c5c27d8313049625bc4b9846f00a1017e18b814f062a0c440388bbb09f63eac4f289f512e6188c02f407180320c54014831709f6005c7d489730496474c8254005862e00241898005010a038c296849e80a7027c004933f060201c45c080e100a601ce085825a80e300140ae8cd90109015e00c927480a70024078827d01c10116022801902a60c4408640458622048201dc01922e500ae0158311022900ae01d80450106014c0a982f5062e00242b18313000a0c5401583e918b213cc0af81168057006401d80450106014c0a98563047e09ec13f827d0062015c01583790992130c30a80a924de2f5a015c03b04fe09f40188343047e00ac18b83130abe01c423384a10a7a077c5be4071807609fc13e804500a6020c02b827b005602a40a98317062201c423892d280e3060446e40578ac601ca015c03b008a020c029815305f6158c02b823f04f609fc13e802b006202ac06080a100e202ba060c019062e0c442b1831306f2132430a88851dd249bc88a8948815f014c02b827f04fa00ac055803104f6020c17d831706220c4c1bd80a105f22214054c94d1132030c42540a186220c4c1bd875f015e0c5c188831324ce0be4345888512b625444af89570cda44da02bc083062e158c18983e900ad020e188831305160a3432c865723b9015e18182f5062e158c189863f18b2128426384c1107221ac1418885126e2264060884a80a70c5c2b1831300a604ac31f8c59094221b46d1405385160a3499f4045862e0c4c252825f008a015c022831704be014c7cc81091eb5014e18b8313094a014a022ce67062e097c18984a5008a02a47774045862e0c4447e403b80320c5c1898045094a097c01d80831cce039c898910504920282073c3110626241c054c31108e225bc1248ac081070c5c022825f0626129402b808300a7014c7b4824b045e25ba029c31508de25bc1258f6b00a63dd2041c01900760c5c02283131f0223840504057862e0c44189825112de11e4239890c80770c5c022825f062612940a9803b12de020c02b80a908f211cc87940a9862e0c4c18a8ded1ed6039c7b64083803249d418b8311010623e4188831308e21cf2041c31706260c547c48dfb1f463e5c9d68f9080770c5c1898315010602a41258069049200ec7c48dfb14aa3e8a054c31706260c540548251257223847b580e79ed2392c7ba40a9862e0c4c18a910521f2443c71493ad21fd020e18b8311062623c402b82491c65015e18b831314063dca022c3170ac6) (q (ReplayFast.packedGroup 6 0xe1c0c38001800e3a8c7738eb7062a002c81a80ab00020082005c00b023a006a005d03b0026002c05480051c75001e751801f02a6001c00a80170047054c0558e2a802b001c85f83150029007e0028007003e0274803401f800a007400f40218182360200fcdc7206203f48974007800e0074773400782a6007c010838d000d00860528152800f42fc7528e35000e44aa00fd25b077a4954017400f808a054a001c00f1d66003c001802702423b0c98b8022801f00ac001c0210006009c0078e2700fe388a007c0031d7a003c0558026801f009c010803f0026003c00f802d0056416c6d38d1701aa0092016c0031d5500ae9a28026804b0094752402782a6008601080ad004e4d140138021260235da013c0031d2a000c08d8021862e0024002803280230014707400b9b5604746e540038016000c0088ed7007a002e013800b0042000c00d8e8700e600ac02d91710fce1adc3ad876f0092409c027902e804f008400880391fed0086010802701c2000c60540278042000c013801700c217cc2fa90b9006e42ea013c021023a000c09c402195c6000e010802d004e4164001807d1d59009e0168eb1004200c40a38ea5004e00ec061802b1bae1adc00280d91b5100ee0018ead191a3ac2016c021008e009c0188eb3028e010475c402780223adc008800300ae221400f82210e661c8402f8011062e009c01640318042004402680311d46004409980ab1bbd00c6029804d00420144018803a80a7013402b80e700a30174034404d8042002405940218022013401c81530012166c09d80510041013602681471d4a3ac40a98e87001201e46cb802900e6033c2748ba70dde1a02027c15301ea088c9e08159005101360a98009018900ee6ec8003234a003c9b28cd6806302ac064400b809a027c0058fae803700740a9400b803600c40088ea3007600c4026804f00220c5c0058026803300640a9404f806200b201dc133006300c474e809f009900c6026809f00620134756862f1d4a030c039917100e21c84068808300a600ec1108c15182207d416081eb04861892026ce571ca604fc734403180620134001804f002e018c09f8ee480c70384834404f80f2054a026c003024100fe00b80488063000c018804f009a054c001803f002e02ac0688e2c809f00c40a98003002e013a00ac0152161015e00880e3214100f60088317002900c601e8029000600c48098ff9204e3cbc124805700a240b202bc003200a0c5c040902b205e088c27487370e66155c09640318006013c0608003062e00c2027d05b213e027c7ab404d81c218ba024c153007b0c5c01e4045800a4ad200cc0050031010e0028130807f000c31740018002059201ec001019900560008014804f0004013403580020222019c001011900c600080ec803b000400e40058002001200dc001003500860758e9880334ac4746400ba6ae0382004c065000300d40008085000200d403d8009001600d47d7400b806a002c0004009806a3a12000c0351d46002401e8000801300f4317400180660024124803f031a062c02d818f03be002400c84710066092422580010eb61b6c19b92af1c62032c1a183d1028201bc0728021011600c4655403fa296035a01ac03500124574019403d8012011400c40339d3e0064225800901c200cc022909e806700642258033007a43ec871805921e100f609180338032038422590032142427c14380de80330064073803500324574004402380063afa00cce851d3e3a7400c80231f5e00cc0268ea4806700cc06a862e806700cc31780031d564d047564033817618bc00783c71985008e00c801f80223a8a00ccecb0012027c75340098012008c9c580232771002600c8009003e02e4011859f012d006600f80b900463a42004c023003e02e4748800900464e22004c02322c600cc011801f016e02e40148009007a3c0402b8eff00fa3bf4035864f00320e9492d92e8807b008c00f80b91de500ce011801f017200cc7798023003e02e477c8057012900ce8b18023803e008c0a280328017003c143800b198500ce0118119007e008e01980231d3900ce0118eb3004600f475c802308963ad40118041006500f60118e87004600f42258eb5002601cc3c28ec3010e35ea01ece6f004700cc225801f016e02e401e804300463ecc0248067268a3ee2024c01f016e00a2011c043006600f40248ea5009e018c392802280c71dbc3c380b10c5d008e272803d010618bc0c18022809f00cc01e8e9e809b18bc2cf80a68093010c019803d0c5e00f400f80b900ce4d14755404380663a1401ec04702a6007c05c803d1d1e3ffc61b8e9a807b007c01e8043009a011c0a980e10012000427280e9233609041228e991d36024405082a11d2e05a41188081009215040de8e94809b011c0a980e10172088439b87330ede1e1c39080b100a605e4747404780fe0382021c01f016e4cd408e8e82807b0384225807f1d1500ce2258ed7006646840218ee680673adc071801f017203747468067268a3baa00fc1150136011c21480030066007c7b593751ee204bc7ba401f9cae00cc00f804700063ca49a08e64803f011c0018429003e026c05f803d1f1a3ce47af93851f3900f6023800300220134729803d1cc90136023809b017600a405f800308523d649c38f2b0fd63d92023ce570066) (ReplayFast.packedGroup 3 0xf3000201fc0008e8501c2027c729800502a60c44036801d000200140a98009005e00a40bf80030eda1c8c0878e11009635da001c00100063a1407080351d210016003815300ea00149b3400781ee341c02181528003002c0038319000200440a9400ba64a001e75a800102a600240564001815a000c75d80b5000e000400580c3048e3ae2005cdd9001202d2003c0b5065e3b0c039878502ea3ae402a80c88003031c00180070016430400080592189002e7518019023a3bc2003c007001e4092003cea31d6e005c011800525b500067738007070e0004123800c800f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35466 : (runProg 6 (evenMask 217) (s35466,get4 s35466 0) p35466).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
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
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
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
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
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
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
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
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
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
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 24] [63] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6039 := (m.poolC false [5, 10] [63] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 10] [15] 0 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 51] [15] 0 0 (by decide))
  have Z6149 := (m.poolC false [6, 53] [15] 0 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6183 := (m.poolC false [9, 18] [63] 0 0 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 58] [15] 0 0 (by decide))
  have Z6227 := (m.poolC false [9, 58] [63] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6255 := (m.poolC false [10, 33] [63] 0 0 (by decide))
  have Z6257 := (m.poolC false [10, 34] [15] 0 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6287 := (m.poolC false [10, 58] [63] 0 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6429 := (m.poolC false [18, 53] [15] 0 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6495 := (m.poolC false [24, 33] [63] 0 0 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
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
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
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
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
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
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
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
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h2 h3 h9 h10 h29 h50 h51 h57 h67 h74 h82 h83 h85 h89 h110 h114 h115 h119 h125
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u2 (R u1 Z4 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u119 Z2787 119)
  have good : Claims4 f s35466 := ⟨⟨⟨⟨⟨⟨(R u65 Z28 65),Z3885,(R (R Z7499 u82 82) u83 83),(R u65 Z28 65)⟩,⟨(R u32 Z1216 32),Z4724,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2035 48),Z6272,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2965,(R Z7071 u89 89),Z2965,Z2965⟩⟩,⟨⟨Z346,Z4158,(R Z7595 u83 83),Z346⟩,⟨(R u96 Z1446 96),(R Z5138 u29 29),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2218,Z6656,Z2218,Z2218⟩,⟨Z3181,(R (R Z7200 u10 10) u74 74),Z3181,Z3181⟩⟩,⟨⟨Z618,Z4336,(R (R Z7711 u89 89) u125 125),Z618⟩,⟨(R u96 Z1651 96),Z5589,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2352 48),(R (R Z6793 u82 82) u83 83),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3460,(R (R (R Z7277 u10 10) u74 74) u125 125),Z3460,Z3460⟩⟩,⟨⟨(R u2 Z897 2),(R Z4518 u29 29),(R u2 Z897 2),(R u2 Z897 2)⟩,⟨Z1868,Z5866,Z1868,Z1868⟩,⟨Z2673,(R (R Z6908 u10 10) u74 74),Z2673,Z2673⟩,⟨Z3699,Z7363,Z3699,Z3699⟩⟩⟩,⟨⟨⟨Z161,Z4012,(R (R Z7520 u82 82) u89 89),Z161⟩,⟨(R (R (R (R Z1279 u9 9) u17 17) u29 29) u57 57),(R Z4926 u29 29),(R (R (R (R Z1279 u9 9) u17 17) u29 29) u57 57),(R (R (R (R Z1279 u9 9) u17 17) u29 29) u57 57)⟩,⟨(R u112 Z2073 112),(R Z6380 u82 82),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3009,(R Z7111 u85 85),Z3009,Z3009⟩⟩,⟨⟨Z383,Z4214,(R (R Z7634 u85 85) u89 89),Z383⟩,⟨(R u32 Z1531 32),Z5241,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2237,Z6733,Z2237,Z2237⟩,⟨Z3264,(R (R (R Z7217 u10 10) u74 74) u83 83),Z3264,Z3264⟩⟩,⟨⟨Z660,Z4390,(R Z7753 u125 125),Z660⟩,⟨(R u2 Z1730 2),(R Z5658 u29 29),(R u2 Z1730 2),(R u2 Z1730 2)⟩,⟨(R u48 Z2410 48),(R Z6811 u83 83),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3521,Z7299,Z3521,Z3521⟩⟩,⟨⟨Z1015,Z4568,Z1015,Z1015⟩,⟨Z1922,Z6029,Z1922,Z1922⟩,⟨Z2734,(R Z6951 u82 82),Z2734,Z2734⟩,⟨Z3761,Z7395,Z3761,Z3761⟩⟩⟩,⟨⟨⟨Z247,Z4060,(R Z7541 u82 82),Z247⟩,⟨Z1362,Z4995,Z1362,Z1362⟩,⟨Z2131,(R Z6476 u85 85),Z2131,Z2131⟩,⟨(R Z3051 u115 115),Z7150,(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z518,Z4262,(R Z7653 u85 85),Z518⟩,⟨(R u32 Z1577 32),Z5351,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2269 112),(R (R (R Z6750 u10 10) u74 74) u82 82),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3339,(R (R (R Z7236 u10 10) u74 74) u85 85),Z3339,Z3339⟩⟩,⟨⟨Z724,Z4434,(R Z7832 u125 125),Z724⟩,⟨(R (R Z1817 u67 67) u115 115),(R Z5742 u29 29),(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u48 Z2463 48),(R Z6833 u89 89),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3575,(R (R Z7321 u83 83) u89 89),Z3575,Z3575⟩⟩,⟨⟨Z1101,Z4622,Z1101,Z1101⟩,⟨Z1960,(R Z6114 u82 82),Z1960,Z1960⟩,⟨(R u119 Z2816 119),Z6993,(R u119 Z2816 119),(R u119 Z2816 119)⟩,⟨Z3830,(R Z7424 u85 85),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4102,(R (R Z7573 u83 83) u85 85),(R Z296 u66 66)⟩,⟨(R Z1411 u83 83),Z5066,(R Z1411 u83 83),(R Z1411 u83 83)⟩,⟨(R (R Z2185 u74 74) u110 110),Z6564,(R (R Z2185 u74 74) u110 110),(R (R Z2185 u74 74) u110 110)⟩,⟨Z3098,(R (R Z7181 u10 10) u74 74),Z3098,Z3098⟩⟩,⟨⟨(R Z562 u67 67),Z4296,(R (R Z7687 u85 85) u125 125),(R Z562 u67 67)⟩,⟨Z1624,(R Z5432 u29 29),Z1624,Z1624⟩,⟨Z2309,(R Z6768 u89 89),Z2309,Z2309⟩,⟨Z3433,(R (R Z7254 u10 10) u74 74),Z3433,Z3433⟩⟩,⟨⟨Z771,(R Z4470 u29 29),Z771,Z771⟩,⟨Z1847,Z5800,Z1847,Z1847⟩,⟨(R u113 Z2517 113),Z6872,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3654,(R Z7340 u85 85),Z3654,Z3654⟩⟩,⟨⟨Z1149,Z4670,Z1149,Z1149⟩,⟨(R u119 Z2009 119),(R (R Z6205 u10 10) u74 74),(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨(R u119 Z2867 119),(R (R Z7045 u10 10) u74 74),(R u119 Z2867 119),(R u119 Z2867 119)⟩,⟨Z3866,Z7455,Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3978,(R (R Z7504 u82 82) u85 85),(R u65 Z32 65)⟩,⟨(R u96 Z1229 96),Z4751,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2044 48),Z6312,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2973,Z7080,Z2973,Z2973⟩⟩,⟨⟨(R Z351 u67 67),Z4170,(R Z7599 u83 83),(R Z351 u67 67)⟩,⟨(R u96 Z1456 96),Z5163,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2225,(R Z6688 u125 125),Z2225,Z2225⟩,⟨(R Z3206 u125 125),(R (R (R (R Z7204 u10 10) u74 74) u82 82) u89 89),(R Z3206 u125 125),(R Z3206 u125 125)⟩⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u29 29),Z4346,(R Z7721 u89 89),(R (R (R Z644 u5 5) u9 9) u29 29)⟩,⟨(R u96 Z1655 96),Z5610,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2362 48),(R Z6797 u82 82),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3465,(R (R Z7284 u10 10) u74 74),Z3465,Z3465⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R Z4534 u29 29),(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1873,Z5872,Z1873,Z1873⟩,⟨(R (R Z2677 u114 114) u115 115),(R (R Z6914 u10 10) u74 74),(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩,⟨Z3706,Z7368,Z3706,Z3706⟩⟩⟩,⟨⟨⟨Z187,Z4022,(R Z7525 u82 82),Z187⟩,⟨Z1312,Z4954,Z1312,Z1312⟩,⟨Z2083,(R Z6413 u83 83),Z2083,Z2083⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z7126 u89 89),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z391,Z4226,(R (R Z7638 u85 85) u89 89),Z391⟩,⟨(R u32 Z1535 32),(R Z5259 u29 29),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2241,(R Z6737 u89 89),Z2241,Z2241⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R (R Z7221 u10 10) u74 74) u83 83),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z670,Z4402,Z7770,Z670⟩,⟨(R (R Z1761 u66 66) u114 114),Z5666,(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,⟨(R u112 Z2430 112),(R Z6816 u83 83),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3533,(R (R Z7307 u82 82) u83 83),Z3533,Z3533⟩⟩,⟨⟨(R (R Z1037 u82 82) u83 83),Z4578,(R (R Z1037 u82 82) u83 83),(R (R Z1037 u82 82) u83 83)⟩,⟨Z1930,(R Z6046 u82 82),Z1930,Z1930⟩,⟨Z2754,(R (R Z6960 u83 83) u89 89),Z2754,Z2754⟩,⟨Z3765,(R Z7403 u82 82),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u2 Z264 2),Z4070,(R Z7547 u82 82),(R u2 Z264 2)⟩,⟨Z1374,Z5020,Z1374,Z1374⟩,⟨Z2136,(R Z6493 u89 89),Z2136,Z2136⟩,⟨Z3075,(R Z7157 u125 125),Z3075,Z3075⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),(R Z4270 u29 29),(R Z7661 u85 85),(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1581 32),(R Z5371 u29 29),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2279 112),(R (R Z6754 u10 10) u74 74),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3386,(R (R (R Z7240 u10 10) u74 74) u89 89),Z3386,Z3386⟩⟩,⟨⟨Z747,Z4444,Z747,Z747⟩,⟨Z1822,(R Z5747 u29 29),Z1822,Z1822⟩,⟨(R u48 Z2471 48),Z6839,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3615,(R Z7325 u83 83),Z3615,Z3615⟩⟩,⟨⟨Z1112,Z4638,Z1112,Z1112⟩,⟨(R Z1971 u110 110),Z6137,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u119 Z2827 119),Z7004,(R u119 Z2827 119),(R u119 Z2827 119)⟩,⟨Z3847,(R Z7434 u89 89),Z3847,Z3847⟩⟩⟩,⟨⟨⟨Z308,Z4118,(R (R Z7578 u83 83) u89 89),Z308⟩,⟨(R u32 Z1418 32),Z5071,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2191,Z6584,Z2191,Z2191⟩,⟨Z3103,(R (R (R Z7187 u10 10) u74 74) u125 125),Z3103,Z3103⟩⟩,⟨⟨(R Z587 u10 10),Z4310,(R Z7691 u89 89),(R Z587 u10 10)⟩,⟨(R u32 Z1634 32),Z5464,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨Z2315,Z6773,Z2315,Z2315⟩,⟨Z3439,(R (R Z7258 u10 10) u74 74),Z3439,Z3439⟩⟩,⟨⟨Z775,Z4486,Z775,Z775⟩,⟨Z1853,Z5807,Z1853,Z1853⟩,⟨(R (R (R u113 Z2521 113) u114 114) u115 115),(R Z6882 u125 125),(R (R (R u113 Z2521 113) u114 114) u115 115),(R (R (R u113 Z2521 113) u114 114) u115 115)⟩,⟨Z3663,(R Z7344 u89 89),Z3663,Z3663⟩⟩,⟨⟨(R Z1172 u55 55),Z4682,(R Z1172 u55 55),(R Z1172 u55 55)⟩,⟨(R u119 Z2015 119),(R (R Z6221 u10 10) u74 74),(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨(R u119 Z2873 119),Z7053,(R u119 Z2873 119),(R u119 Z2873 119)⟩,⟨Z3871,Z7466,Z3871,Z3871⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z39 1) 2),Z3988,(R (R (R Z7511 u82 82) u85 85) u125 125),(R u2 (R u1 Z39 1) 2)⟩,⟨(R u96 Z1238 96),Z4906,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2050 48),(R (R Z6349 u82 82) u83 83),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z2993 u114 114),(R Z7086 u82 82),(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨Z359,Z4194,(R Z7610 u83 83),Z359⟩,⟨(R (R Z1513 u85 85) u89 89),Z5179,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨Z2229,Z6713,Z2229,Z2229⟩,⟨Z3223,(R (R (R Z7208 u10 10) u74 74) u82 82),Z3223,Z3223⟩⟩,⟨⟨Z648,Z4358,Z7733,Z648⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5618,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2402 48),(R Z6801 u82 82),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3501,(R (R (R Z7291 u10 10) u74 74) u125 125),Z3501,Z3501⟩⟩,⟨⟨Z992,(R Z4546 u29 29),Z992,Z992⟩,⟨(R (R Z1896 u5 5) u33 33),Z5956,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨(R u49 Z2687 49),Z6930,(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3719,Z7375,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4034,(R Z7531 u82 82),(R (R Z191 u66 66) u67 67)⟩,⟨(R Z1333 u10 10),Z4962,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z6429 u83 83),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3031,Z7132,Z3031,Z3031⟩⟩,⟨⟨Z403,Z4238,(R Z7643 u85 85),Z403⟩,⟨(R u96 Z1549 96),Z5271,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2248 48),Z6741,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R (R (R Z7226 u10 10) u74 74) u83 83) u125 125),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R Z694 u10 10),Z4414,Z7780,(R Z694 u10 10)⟩,⟨Z1770,(R Z5719 u29 29),Z1770,Z1770⟩,⟨(R u112 Z2434 112),(R Z6820 u85 85),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3555,(R Z7311 u82 82),Z3555,Z3555⟩⟩,⟨⟨Z1046,Z4594,Z1046,Z1046⟩,⟨Z1943,Z6064,Z1943,Z1943⟩,⟨Z2774,(R (R Z6971 u85 85) u89 89),Z2774,Z2774⟩,⟨Z3773,(R (R Z7412 u83 83) u89 89),Z3773,Z3773⟩⟩⟩,⟨⟨⟨Z276,(R Z4080 u29 29),(R (R Z7556 u82 82) u125 125),Z276⟩,⟨Z1380,Z5055,Z1380,Z1380⟩,⟨(R Z2159 u10 10),(R (R Z6532 u89 89) u125 125),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z3081,(R (R Z7173 u10 10) u74 74),Z3081,Z3081⟩⟩,⟨⟨Z541,Z4278,(R (R Z7666 u85 85) u125 125),Z541⟩,⟨(R u96 Z1601 96),Z5378,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2286 112),(R (R Z6758 u10 10) u74 74),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3394,(R (R (R Z7245 u10 10) u74 74) u89 89),Z3394,Z3394⟩⟩,⟨⟨Z762,Z4452,Z762,Z762⟩,⟨Z1828,(R Z5751 u29 29),Z1828,Z1828⟩,⟨(R u112 Z2481 112),Z6846,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3619,(R Z7330 u83 83),Z3619,Z3619⟩⟩,⟨⟨Z1141,Z4654,Z1141,Z1141⟩,⟨Z1977,Z6152,Z1977,Z1977⟩,⟨(R u119 (R Z2836 u115 115) 119),(R Z7030 u125 125),(R u119 (R Z2836 u115 115) 119),(R u119 (R Z2836 u115 115) 119)⟩,⟨Z3855,(R Z7442 u89 89),Z3855,Z3855⟩⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z4128,(R (R Z7582 u83 83) u89 89),(R (R Z321 u3 3) u5 5)⟩,⟨(R u32 Z1425 32),Z5087,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2204,Z6608,Z2204,Z2204⟩,⟨(R (R Z3128 u29 29) u57 57),(R (R (R Z7191 u10 10) u74 74) u89 89),(R (R Z3128 u29 29) u57 57),(R (R Z3128 u29 29) u57 57)⟩⟩,⟨⟨Z599,Z4320,(R Z7697 u89 89),Z599⟩,⟨(R u32 Z1642 32),Z5488,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2339,(R Z6778 u125 125),Z2339,Z2339⟩,⟨Z3447,(R (R (R Z7264 u10 10) u74 74) u125 125),Z3447,Z3447⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4494,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1858,Z5816,Z1858,Z1858⟩,⟨Z2647,Z6896,Z2647,Z2647⟩,⟨Z3670,(R Z7350 u89 89),Z3670,Z3670⟩⟩,⟨⟨(R (R Z1195 u83 83) u85 85),Z4698,(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨(R u119 Z2019 119),(R (R (R Z6230 u10 10) u74 74) u125 125),(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨(R u113 Z2921 113),Z7060,(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z3876,(R Z7478 u125 125),Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z4002,(R (R Z7515 u82 82) u89 89),Z141⟩,⟨(R u96 Z1245 96),Z4913,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2065 112),(R (R Z6356 u82 82) u85 85),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z2998 u114 114),(R Z7092 u82 82),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z377,Z4204,(R Z7621 u83 83),Z377⟩,⟨(R (R (R Z1517 u85 85) u89 89) u125 125),(R Z5197 u29 29),(R (R (R Z1517 u85 85) u89 89) u125 125),(R (R (R Z1517 u85 85) u89 89) u125 125)⟩,⟨Z2233,Z6725,Z2233,Z2233⟩,⟨(R u119 Z3254 119),(R (R (R Z7213 u10 10) u74 74) u82 82),(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩,⟨⟨Z656,Z4374,Z7741,Z656⟩,⟨Z1712,Z5637,Z1712,Z1712⟩,⟨(R u48 Z2406 48),(R (R Z6807 u83 83) u89 89),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3508,(R Z7295 u85 85),Z3508,Z3508⟩⟩,⟨⟨Z1008,Z4558,Z1008,Z1008⟩,⟨Z1911,(R Z5987 u89 89),Z1911,Z1911⟩,⟨(R u49 Z2700 49),(R (R Z6947 u82 82) u85 85),(R u49 Z2700 49),(R u49 Z2700 49)⟩,⟨Z3756,(R Z7382 u125 125),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4052,(R Z7537 u82 82),(R u65 Z227 65)⟩,⟨(R (R (R Z1357 u74 74) u82 82) u89 89),Z4982,(R (R (R Z1357 u74 74) u82 82) u89 89),(R (R (R Z1357 u74 74) u82 82) u89 89)⟩,⟨Z2115,(R Z6460 u85 85),Z2115,Z2115⟩,⟨Z3044,Z7143,Z3044,Z3044⟩⟩,⟨⟨(R u65 Z447 65),Z4254,(R Z7649 u85 85),(R u65 Z447 65)⟩,⟨(R u96 Z1559 96),Z5320,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2255 48),Z6746,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3331,(R (R (R Z7230 u10 10) u74 74) u85 85),Z3331,Z3331⟩⟩,⟨⟨(R (R Z719 u74 74) u110 110),(R Z4426 u29 29),(R Z7796 u125 125),(R (R Z719 u74 74) u110 110)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R Z5734 u29 29),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2456 48),(R (R Z6828 u85 85) u125 125),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3561,(R Z7315 u82 82),Z3561,Z3561⟩⟩,⟨⟨Z1095,Z4606,Z1095,Z1095⟩,⟨Z1953,Z6092,Z1953,Z1953⟩,⟨(R Z2782 u114 114),(R Z6975 u85 85),(R Z2782 u114 114),(R Z2782 u114 114)⟩,⟨Z3823,(R Z7418 u83 83),Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z289,Z4090,(R (R (R Z7567 u83 83) u85 85) u89 89),Z289⟩,⟨(R (R Z1407 u83 83) u89 89),(R Z5062 u29 29),(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨Z2170,Z6543,Z2170,Z2170⟩,⟨Z3088,(R (R (R Z7177 u10 10) u74 74) u89 89),Z3088,Z3088⟩⟩,⟨⟨Z550,Z4288,(R (R Z7677 u85 85) u125 125),Z550⟩,⟨(R u96 Z1605 96),Z5397,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2301,Z6764,Z2301,Z2301⟩,⟨Z3427,(R (R Z7249 u10 10) u74 74),Z3427,Z3427⟩⟩,⟨⟨Z766,Z4462,Z766,Z766⟩,⟨Z1843,Z5781,Z1843,Z1843⟩,⟨(R u112 (R Z2487 u110 110) 112),Z6857,(R u112 (R Z2487 u110 110) 112),(R u112 (R Z2487 u110 110) 112)⟩,⟨Z3645,(R Z7335 u85 85),Z3645,Z3645⟩⟩,⟨⟨(R Z1145 u85 85),Z4662,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R Z2002 u55 55),(R (R (R Z6183 u10 10) u74 74) u83 83),(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R Z2861 u55 55),(R (R (R Z7041 u10 10) u74 74) u85 85),(R Z2861 u55 55),(R Z2861 u55 55)⟩,⟨Z3861,Z7451,Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z330,Z4142,(R Z7589 u83 83),Z330⟩,⟨(R u32 Z1432 32),Z5121,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2209,(R Z6628 u125 125),Z2209,Z2209⟩,⟨Z3163,(R (R Z7195 u10 10) u74 74),Z3163,Z3163⟩⟩,⟨⟨(R Z613 u74 74),(R Z4328 u29 29),(R Z7703 u89 89),(R Z613 u74 74)⟩,⟨(R u96 Z1647 96),Z5506,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R (R Z2345 u110 110) u125 125),Z6784,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3454,(R (R Z7272 u10 10) u74 74),Z3454,Z3454⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4506,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1864,Z5858,Z1864,Z1864⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R (R Z6904 u10 10) u74 74) u83 83),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3680,Z7356,Z3680,Z3680⟩⟩,⟨⟨(R u32 Z1209 32),Z4714,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u119 Z2023 119),(R Z6248 u85 85),(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨Z2946,Z7065,Z2946,Z2946⟩,⟨Z3881,(R (R Z7491 u82 82) u83 83),Z3881,Z3881⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),Z3886,(R (R (R Z7501 u82 82) u85 85) u89 89),(R u65 Z29 65)⟩,⟨(R u32 Z1218 32),Z4726,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2038 48),Z6284,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R (R Z2967 u50 50) u57 57),Z7073,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨(R Z347 u67 67),Z4162,(R (R Z7596 u83 83) u125 125),(R Z347 u67 67)⟩,⟨(R u96 Z1450 96),(R Z5141 u29 29),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2219,(R Z6672 u125 125),Z2219,Z2219⟩,⟨Z3184,(R (R (R Z7201 u10 10) u74 74) u125 125),Z3184,Z3184⟩⟩,⟨⟨Z622,Z4338,(R Z7715 u89 89),Z622⟩,⟨(R u96 Z1652 96),Z5591,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2359 48),(R (R Z6794 u82 82) u85 85),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3462,(R (R Z7280 u10 10) u74 74),Z3462,Z3462⟩⟩,⟨⟨(R u2 Z900 2),(R Z4522 u29 29),(R u2 Z900 2),(R u2 Z900 2)⟩,⟨Z1869,Z5867,Z1869,Z1869⟩,⟨Z2674,(R (R Z6909 u10 10) u74 74),Z2674,Z2674⟩,⟨Z3701,Z7364,Z3701,Z3701⟩⟩⟩,⟨⟨⟨Z184,Z4014,(R (R (R Z7521 u82 82) u89 89) u125 125),Z184⟩,⟨(R (R (R (R Z1280 u9 9) u17 17) u29 29) u57 57),Z4937,(R (R (R (R Z1280 u9 9) u17 17) u29 29) u57 57),(R (R (R (R Z1280 u9 9) u17 17) u29 29) u57 57)⟩,⟨(R u112 Z2074 112),(R Z6384 u82 82),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3018,(R Z7113 u85 85),Z3018,Z3018⟩⟩,⟨⟨Z385,Z4216,(R (R Z7635 u85 85) u89 89),Z385⟩,⟨(R u32 Z1532 32),(R Z5247 u29 29),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2238,(R Z6734 u82 82),Z2238,Z2238⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R (R Z7218 u10 10) u74 74) u83 83),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z665,Z4394,Z7757,Z665⟩,⟨(R (R Z1733 u33 33) u50 50),(R Z5660 u29 29),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2411 48),(R Z6812 u83 83),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3522,Z7300,Z3522,Z3522⟩⟩,⟨⟨Z1034,Z4570,Z1034,Z1034⟩,⟨Z1923,(R (R Z6036 u10 10) u74 74),Z1923,Z1923⟩,⟨Z2748,(R Z6954 u82 82),Z2748,Z2748⟩,⟨Z3762,(R Z7397 u125 125),Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z261,Z4062,(R Z7544 u82 82),Z261⟩,⟨Z1363,Z4996,Z1363,Z1363⟩,⟨Z2133,(R Z6484 u85 85),Z2133,Z2133⟩,⟨Z3052,(R Z7151 u125 125),Z3052,Z3052⟩⟩,⟨⟨Z519,Z4264,(R Z7655 u85 85),Z519⟩,⟨(R u32 Z1578 32),(R Z5352 u29 29),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2273 112),(R (R (R Z6751 u10 10) u74 74) u83 83),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3341,(R (R (R (R Z7237 u10 10) u74 74) u85 85) u125 125),Z3341,Z3341⟩⟩,⟨⟨Z735,Z4436,Z7846,Z735⟩,⟨Z1818,(R Z5743 u29 29),Z1818,Z1818⟩,⟨(R u48 Z2464 48),(R Z6834 u89 89),(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3578,(R Z7322 u83 83),Z3578,Z3578⟩⟩,⟨⟨Z1102,Z4626,Z1102,Z1102⟩,⟨Z1962,(R Z6115 u82 82),Z1962,Z1962⟩,⟨(R u119 Z2821 119),Z6994,(R u119 Z2821 119),(R u119 Z2821 119)⟩,⟨Z3831,(R Z7426 u85 85),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4106,(R (R Z7575 u83 83) u85 85),(R Z298 u66 66)⟩,⟨(R (R Z1412 u83 83) u89 89),Z5067,(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,⟨(R (R Z2187 u74 74) u110 110),(R Z6568 u125 125),(R (R Z2187 u74 74) u110 110),(R (R Z2187 u74 74) u110 110)⟩,⟨Z3099,(R (R Z7183 u10 10) u74 74),Z3099,Z3099⟩⟩,⟨⟨(R Z564 u67 67),Z4298,(R Z7688 u89 89),(R Z564 u67 67)⟩,⟨(R u32 Z1628 32),Z5447,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2312,Z6769,Z2312,Z2312⟩,⟨Z3434,(R (R Z7255 u10 10) u74 74),Z3434,Z3434⟩⟩,⟨⟨Z772,Z4474,Z772,Z772⟩,⟨Z1848,Z5801,Z1848,Z1848⟩,⟨(R u113 Z2518 113),(R Z6873 u125 125),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3656,(R Z7341 u85 85),Z3656,Z3656⟩⟩,⟨⟨Z1154,Z4674,Z1154,Z1154⟩,⟨Z2010,(R (R Z6208 u10 10) u74 74),Z2010,Z2010⟩,⟨(R u119 Z2869 119),(R (R Z7046 u10 10) u74 74),(R u119 Z2869 119),(R u119 Z2869 119)⟩,⟨Z3868,Z7456,Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),Z3982,(R (R Z7506 u82 82) u85 85),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨(R u96 Z1232 96),(R Z4773 u29 29),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2045 48),Z6313,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2984,(R Z7081 u125 125),Z2984,Z2984⟩⟩,⟨⟨(R Z352 u67 67),Z4178,(R Z7603 u83 83),(R Z352 u67 67)⟩,⟨(R u96 Z1457 96),Z5164,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2226,Z6704,Z2226,Z2226⟩,⟨(R (R Z3207 u110 110) u125 125),(R (R (R Z7205 u10 10) u74 74) u82 82),(R (R Z3207 u110 110) u125 125),(R (R Z3207 u110 110) u125 125)⟩⟩,⟨⟨Z645,Z4348,(R Z7725 u89 89),Z645⟩,⟨(R u96 Z1656 96),Z5611,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2363 48),(R Z6798 u82 82),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3467,(R (R Z7285 u10 10) u74 74),Z3467,Z3467⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R Z4536 u29 29),(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1885,Z5914,Z1885,Z1885⟩,⟨(R (R Z2678 u114 114) u115 115),(R (R Z6915 u10 10) u74 74),(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩,⟨Z3708,Z7370,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z4024,(R Z7526 u82 82),(R (R Z188 u66 66) u67 67)⟩,⟨Z1314,Z4956,Z1314,Z1314⟩,⟨Z2084,(R Z6417 u83 83),Z2084,Z2084⟩,⟨Z3026,Z7128,Z3026,Z3026⟩⟩,⟨⟨Z392,Z4228,(R (R Z7640 u85 85) u89 89),Z392⟩,⟨(R u96 Z1546 96),(R Z5261 u29 29),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2242,Z6738,Z2242,Z2242⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R (R Z7222 u10 10) u74 74) u83 83),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z671,Z4404,Z7771,Z671⟩,⟨(R (R Z1762 u66 66) u114 114),Z5671,(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,⟨(R u112 Z2431 112),(R (R Z6817 u83 83) u125 125),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3536,(R (R Z7308 u82 82) u85 85),Z3536,Z3536⟩⟩,⟨⟨(R (R Z1038 u82 82) u83 83),Z4582,(R (R Z1038 u82 82) u83 83),(R (R Z1038 u82 82) u83 83)⟩,⟨Z1931,(R Z6048 u82 82),Z1931,Z1931⟩,⟨(R Z2759 u50 50),(R Z6962 u83 83),(R Z2759 u50 50),(R Z2759 u50 50)⟩,⟨Z3767,(R Z7404 u82 82),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u2 Z266 2),Z4072,(R Z7550 u82 82),(R u2 Z266 2)⟩,⟨Z1375,Z5036,Z1375,Z1375⟩,⟨Z2141,(R Z6495 u89 89),Z2141,Z2141⟩,⟨Z3077,Z7161,Z3077,Z3077⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),(R Z4272 u29 29),(R Z7662 u85 85),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1582 32),(R Z5372 u29 29),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2280 112),(R (R Z6755 u10 10) u74 74),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3388,(R (R (R Z7241 u10 10) u74 74) u89 89),Z3388,Z3388⟩⟩,⟨⟨Z748,Z4446,Z748,Z748⟩,⟨Z1825,(R Z5748 u29 29),Z1825,Z1825⟩,⟨(R u112 Z2473 112),Z6841,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3616,(R Z7326 u83 83),Z3616,Z3616⟩⟩,⟨⟨Z1114,Z4642,Z1114,Z1114⟩,⟨(R Z1972 u110 110),Z6140,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u119 Z2833 119),(R Z7008 u125 125),(R u119 Z2833 119),(R u119 Z2833 119)⟩,⟨Z3848,(R Z7435 u89 89),Z3848,Z3848⟩⟩⟩,⟨⟨⟨Z309,Z4122,(R (R Z7579 u83 83) u89 89),Z309⟩,⟨(R u32 Z1419 32),Z5072,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2200,Z6592,Z2200,Z2200⟩,⟨Z3104,(R (R (R Z7188 u10 10) u74 74) u82 82),Z3104,Z3104⟩⟩,⟨⟨(R Z588 u10 10),Z4314,(R Z7694 u89 89),(R Z588 u10 10)⟩,⟨(R u32 Z1636 32),Z5472,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2332,Z6774,Z2332,Z2332⟩,⟨Z3443,(R (R Z7260 u10 10) u74 74),Z3443,Z3443⟩⟩,⟨⟨Z777,Z4488,Z777,Z777⟩,⟨Z1854,Z5811,Z1854,Z1854⟩,⟨Z2628,(R Z6883 u125 125),Z2628,Z2628⟩,⟨Z3665,(R Z7345 u89 89),Z3665,Z3665⟩⟩,⟨⟨(R Z1173 u55 55),Z4686,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨Z2016,(R (R Z6224 u10 10) u74 74),Z2016,Z2016⟩,⟨(R u119 Z2876 119),(R Z7056 u85 85),(R u119 Z2876 119),(R u119 Z2876 119)⟩,⟨Z3872,(R Z7467 u125 125),Z3872,Z3872⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z41 1) 2),Z3990,(R (R Z7512 u82 82) u89 89),(R u2 (R u1 Z41 1) 2)⟩,⟨(R u96 Z1241 96),(R Z4910 u29 29),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2058 112),(R (R Z6350 u82 82) u83 83),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z2994 u114 114),(R Z7087 u82 82),(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨Z366,Z4196,(R (R Z7611 u83 83) u125 125),Z366⟩,⟨(R (R (R Z1514 u85 85) u89 89) u125 125),Z5183,(R (R (R Z1514 u85 85) u89 89) u125 125),(R (R (R Z1514 u85 85) u89 89) u125 125)⟩,⟨Z2230,(R (R Z6714 u10 10) u74 74),Z2230,Z2230⟩,⟨Z3224,(R (R (R Z7209 u10 10) u74 74) u82 82),Z3224,Z3224⟩⟩,⟨⟨Z650,Z4362,Z7734,Z650⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5619,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2403 48),(R Z6804 u82 82),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3503,(R (R (R Z7292 u10 10) u74 74) u125 125),Z3503,Z3503⟩⟩,⟨⟨Z993,(R Z4550 u29 29),Z993,Z993⟩,⟨(R (R Z1897 u5 5) u33 33),(R (R Z5962 u10 10) u74 74),(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R u49 Z2688 49),(R Z6932 u82 82),(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3721,(R Z7376 u125 125),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4038,(R Z7532 u82 82),(R Z193 u66 66)⟩,⟨(R (R (R Z1354 u74 74) u82 82) u89 89),Z4965,(R (R (R Z1354 u74 74) u82 82) u89 89),(R (R (R Z1354 u74 74) u82 82) u89 89)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z6440 u83 83),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3032,Z7135,Z3032,Z3032⟩⟩,⟨⟨Z404,Z4242,(R Z7644 u85 85),Z404⟩,⟨(R u96 Z1556 96),Z5303,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2249 48),Z6742,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3320,(R (R (R (R Z7227 u10 10) u74 74) u85 85) u89 89),Z3320,Z3320⟩⟩,⟨⟨Z695,Z4418,(R Z7781 u125 125),Z695⟩,⟨(R (R Z1787 u3 3) u33 33),(R Z5722 u29 29),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u112 Z2435 112),(R Z6821 u85 85),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3557,(R Z7312 u82 82),Z3557,Z3557⟩⟩,⟨⟨(R (R Z1065 u5 5) u17 17),Z4596,(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨Z1946,Z6068,Z1946,Z1946⟩,⟨Z2775,(R Z6972 u85 85),Z2775,Z2775⟩,⟨Z3774,(R Z7413 u83 83),Z3774,Z3774⟩⟩⟩,⟨⟨⟨Z277,Z4082,(R (R Z7560 u82 82) u125 125),Z277⟩,⟨Z1385,Z5057,Z1385,Z1385⟩,⟨(R Z2162 u10 10),Z6533,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z3082,(R (R (R Z7174 u10 10) u74 74) u82 82),Z3082,Z3082⟩⟩,⟨⟨Z544,Z4280,(R Z7670 u85 85),Z544⟩,⟨(R u96 Z1602 96),Z5380,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2287 112),(R (R Z6761 u10 10) u74 74),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3395,(R (R (R Z7246 u10 10) u74 74) u89 89),Z3395,Z3395⟩⟩,⟨⟨Z763,Z4454,Z763,Z763⟩,⟨Z1832,Z5757,Z1832,Z1832⟩,⟨(R u112 Z2482 112),(R Z6847 u125 125),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3620,(R (R Z7331 u83 83) u125 125),Z3620,Z3620⟩⟩,⟨⟨(R (R Z1142 u82 82) u85 85),Z4656,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨Z1988,Z6160,Z1988,Z1988⟩,⟨(R u119 (R Z2838 u115 115) 119),Z7034,(R u119 (R Z2838 u115 115) 119),(R u119 (R Z2838 u115 115) 119)⟩,⟨Z3858,(R (R Z7443 u89 89) u125 125),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),Z4130,(R (R Z7583 u83 83) u89 89),(R (R Z322 u3 3) u5 5)⟩,⟨(R u32 Z1426 32),Z5117,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2205,Z6612,Z2205,Z2205⟩,⟨(R (R Z3130 u29 29) u57 57),(R (R Z7192 u10 10) u74 74),(R (R Z3130 u29 29) u57 57),(R (R Z3130 u29 29) u57 57)⟩⟩,⟨⟨Z600,Z4322,(R Z7698 u89 89),Z600⟩,⟨(R u96 Z1643 96),Z5493,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z6780 u83 83),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3449,(R (R Z7265 u10 10) u74 74),Z3449,Z3449⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4496,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1859,Z5834,Z1859,Z1859⟩,⟨Z2648,(R (R Z6901 u10 10) u74 74),Z2648,Z2648⟩,⟨Z3672,(R Z7351 u89 89),Z3672,Z3672⟩⟩,⟨⟨Z1201,Z4706,Z1201,Z1201⟩,⟨(R u119 Z2020 119),(R (R (R Z6232 u10 10) u74 74) u125 125),(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨(R u113 Z2927 113),Z7061,(R u113 Z2927 113),(R u113 Z2927 113)⟩,⟨Z3877,(R Z7482 u125 125),Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨Z158,(R Z4006 u29 29),(R (R Z7516 u82 82) u89 89),Z158⟩,⟨(R u96 Z1247 96),Z4915,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2067 112),(R Z6364 u82 82),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2999,(R Z7093 u82 82),Z2999,Z2999⟩⟩,⟨⟨Z378,Z4206,(R Z7630 u83 83),Z378⟩,⟨(R (R (R Z1518 u85 85) u89 89) u125 125),(R Z5211 u29 29),(R (R (R Z1518 u85 85) u89 89) u125 125),(R (R (R Z1518 u85 85) u89 89) u125 125)⟩,⟨Z2234,Z6726,Z2234,Z2234⟩,⟨(R u119 Z3255 119),(R (R (R (R Z7214 u10 10) u74 74) u82 82) u125 125),(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩,⟨⟨Z657,(R Z4378 u29 29),(R Z7747 u125 125),Z657⟩,⟨Z1723,Z5649,Z1723,Z1723⟩,⟨(R u48 Z2407 48),(R Z6808 u83 83),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3510,(R Z7296 u89 89),Z3510,Z3510⟩⟩,⟨⟨Z1010,Z4562,Z1010,Z1010⟩,⟨Z1918,Z5992,Z1918,Z1918⟩,⟨(R u119 (R u113 Z2708 113) 119),(R (R Z6948 u82 82) u89 89),(R u119 (R u113 Z2708 113) 119),(R u119 (R u113 Z2708 113) 119)⟩,⟨Z3758,Z7386,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4054,(R (R Z7538 u82 82) u125 125),(R u65 Z231 65)⟩,⟨(R (R (R Z1358 u74 74) u82 82) u89 89),Z4984,(R (R (R Z1358 u74 74) u82 82) u89 89),(R (R (R Z1358 u74 74) u82 82) u89 89)⟩,⟨Z2116,(R Z6464 u85 85),Z2116,Z2116⟩,⟨(R Z3046 u115 115),(R Z7144 u125 125),(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨(R u65 Z450 65),Z4256,(R Z7650 u85 85),(R u65 Z450 65)⟩,⟨(R u96 Z1560 96),Z5321,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2259 48),(R Z6747 u125 125),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3333,(R (R (R Z7231 u10 10) u74 74) u85 85),Z3333,Z3333⟩⟩,⟨⟨(R (R Z720 u74 74) u110 110),(R Z4428 u29 29),Z7801,(R (R Z720 u74 74) u110 110)⟩,⟨(R Z1812 u115 115),(R Z5738 u29 29),(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u48 Z2457 48),(R Z6829 u89 89),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3564,(R Z7318 u82 82),Z3564,Z3564⟩⟩,⟨⟨Z1096,Z4610,Z1096,Z1096⟩,⟨Z1954,(R Z6100 u125 125),Z1954,Z1954⟩,⟨(R Z2783 u114 114),(R Z6977 u85 85),(R Z2783 u114 114),(R Z2783 u114 114)⟩,⟨Z3826,(R Z7421 u83 83),Z3826,Z3826⟩⟩⟩,⟨⟨⟨Z293,Z4094,(R (R Z7568 u83 83) u85 85),Z293⟩,⟨(R (R Z1408 u83 83) u89 89),Z5063,(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨Z2176,Z6552,Z2176,Z2176⟩,⟨Z3092,(R (R Z7178 u10 10) u74 74),Z3092,Z3092⟩⟩,⟨⟨Z557,Z4290,(R Z7680 u85 85),Z557⟩,⟨(R u96 Z1606 96),Z5402,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2303,(R Z6765 u82 82),Z2303,Z2303⟩,⟨Z3428,(R (R Z7250 u10 10) u74 74),Z3428,Z3428⟩⟩,⟨⟨Z767,Z4464,Z767,Z767⟩,⟨Z1844,Z5784,Z1844,Z1844⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),Z6858,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩,⟨Z3649,(R Z7336 u85 85),Z3649,Z3649⟩⟩,⟨⟨(R (R Z1146 u82 82) u85 85),Z4664,(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨Z2004,(R (R (R Z6185 u10 10) u74 74) u85 85),Z2004,Z2004⟩,⟨(R Z2864 u55 55),(R (R (R Z7042 u10 10) u74 74) u89 89),(R Z2864 u55 55),(R Z2864 u55 55)⟩,⟨Z3862,(R Z7452 u125 125),Z3862,Z3862⟩⟩⟩,⟨⟨⟨Z334,(R Z4146 u29 29),(R Z7590 u83 83),Z334⟩,⟨(R u96 Z1440 96),Z5126,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2212,Z6636,Z2212,Z2212⟩,⟨Z3165,(R (R Z7196 u10 10) u74 74),Z3165,Z3165⟩⟩,⟨⟨(R Z614 u74 74),Z4330,(R (R Z7704 u89 89) u125 125),(R Z614 u74 74)⟩,⟨(R u96 Z1648 96),Z5507,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R (R Z2346 u110 110) u125 125),Z6787,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3455,(R (R Z7273 u10 10) u74 74),Z3455,Z3455⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4510,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1865,Z5859,Z1865,Z1865⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R (R Z6905 u10 10) u74 74) u85 85),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3682,Z7360,Z3682,Z3682⟩⟩,⟨⟨(R u32 Z1210 32),Z4718,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2025,Z6255,Z2025,Z2025⟩,⟨Z2958,Z7066,Z2958,Z2958⟩,⟨Z3882,(R (R Z7492 u82 82) u83 83),Z3882,Z3882⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z3974,(R (R Z7502 u82 82) u85 85),(R u65 Z30 65)⟩,⟨(R u32 Z1219 32),Z4733,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2039 48),Z6287,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R (R Z2968 u50 50) u57 57),Z7074,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨(R Z348 u67 67),Z4164,(R Z7597 u83 83),(R Z348 u67 67)⟩,⟨(R u96 Z1451 96),(R Z5147 u29 29),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2223,Z6680,Z2223,Z2223⟩,⟨Z3202,(R (R (R (R Z7202 u10 10) u74 74) u82 82) u83 83),Z3202,Z3202⟩⟩,⟨⟨(R (R (R Z639 u5 5) u9 9) u29 29),Z4342,(R Z7716 u89 89),(R (R (R Z639 u5 5) u9 9) u29 29)⟩,⟨(R u96 Z1653 96),Z5592,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2360 48),(R (R Z6795 u82 82) u89 89),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3463,(R (R Z7281 u10 10) u74 74),Z3463,Z3463⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),(R Z4526 u29 29),(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1870,Z5870,Z1870,Z1870⟩,⟨(R (R Z2675 u114 114) u115 115),(R (R Z6910 u10 10) u74 74),(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩,⟨Z3703,Z7365,Z3703,Z3703⟩⟩⟩,⟨⟨⟨Z185,Z4016,(R Z7522 u82 82),Z185⟩,⟨Z1307,Z4940,Z1307,Z1307⟩,⟨(R u112 Z2076 112),(R (R Z6402 u83 83) u85 85),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R (R Z3020 u51 51) u57 57),(R Z7121 u89 89),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z386,Z4218,(R (R Z7636 u85 85) u89 89),Z386⟩,⟨(R u32 Z1533 32),Z5248,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2239,(R Z6735 u83 83),Z2239,Z2239⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R (R Z7219 u10 10) u74 74) u83 83),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z666,Z4396,(R Z7768 u125 125),Z666⟩,⟨Z1749,(R Z5661 u29 29),Z1749,Z1749⟩,⟨(R u112 Z2428 112),(R Z6813 u83 83),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3524,Z7305,Z3524,Z3524⟩⟩,⟨⟨Z1035,Z4572,Z1035,Z1035⟩,⟨Z1924,Z6039,Z1924,Z1924⟩,⟨Z2749,(R (R Z6958 u82 82) u125 125),Z2749,Z2749⟩,⟨Z3763,(R (R Z7399 u82 82) u85 85),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z262,Z4064,(R (R Z7545 u82 82) u125 125),Z262⟩,⟨Z1371,(R Z5003 u29 29),Z1371,Z1371⟩,⟨Z2134,(R Z6488 u85 85),Z2134,Z2134⟩,⟨Z3054,Z7155,Z3054,Z3054⟩⟩,⟨⟨Z522,Z4266,(R (R Z7659 u85 85) u125 125),Z522⟩,⟨(R u32 Z1579 32),(R Z5367 u29 29),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2274 112),(R (R (R Z6752 u10 10) u74 74) u85 85),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3384,(R (R (R Z7238 u10 10) u74 74) u89 89),Z3384,Z3384⟩⟩,⟨⟨Z745,Z4438,Z745,Z745⟩,⟨Z1820,(R Z5744 u29 29),Z1820,Z1820⟩,⟨(R u48 Z2467 48),(R Z6837 u89 89),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3613,(R Z7323 u83 83),Z3613,Z3613⟩⟩,⟨⟨Z1105,Z4630,Z1105,Z1105⟩,⟨Z1963,Z6129,Z1963,Z1963⟩,⟨(R u119 Z2822 119),Z6996,(R u119 Z2822 119),(R u119 Z2822 119)⟩,⟨Z3832,(R Z7427 u85 85),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4110,(R (R Z7576 u83 83) u85 85),(R Z299 u66 66)⟩,⟨Z1413,Z5069,Z1413,Z1413⟩,⟨(R (R Z2188 u74 74) u110 110),Z6569,(R (R Z2188 u74 74) u110 110),(R (R Z2188 u74 74) u110 110)⟩,⟨Z3100,(R (R Z7185 u10 10) u74 74),Z3100,Z3100⟩⟩,⟨⟨Z565,Z4302,(R Z7689 u89 89),Z565⟩,⟨(R u32 Z1629 32),Z5450,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2313,Z6770,Z2313,Z2313⟩,⟨Z3436,(R (R (R Z7256 u10 10) u74 74) u125 125),Z3436,Z3436⟩⟩,⟨⟨Z773,Z4478,Z773,Z773⟩,⟨Z1850,Z5803,Z1850,Z1850⟩,⟨(R u113 Z2519 113),(R Z6877 u125 125),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3658,(R (R Z7342 u85 85) u125 125),Z3658,Z3658⟩⟩,⟨⟨Z1159,Z4676,Z1159,Z1159⟩,⟨(R u119 Z2013 119),(R (R Z6212 u10 10) u74 74),(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨(R u119 Z2870 119),(R (R Z7050 u10 10) u74 74),(R u119 Z2870 119),(R u119 Z2870 119)⟩,⟨Z3869,Z7459,Z3869,Z3869⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z36 1) 2),Z3984,(R (R Z7507 u82 82) u85 85),(R u2 (R u1 Z36 1) 2)⟩,⟨(R u96 Z1235 96),Z4900,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2047 48),Z6317,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2985,(R (R Z7082 u82 82) u83 83),Z2985,Z2985⟩⟩,⟨⟨Z353,Z4186,(R (R Z7604 u83 83) u125 125),Z353⟩,⟨(R u96 Z1458 96),Z5172,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2227,(R Z6708 u125 125),Z2227,Z2227⟩,⟨(R (R Z3208 u110 110) u125 125),(R (R (R Z7206 u10 10) u74 74) u82 82),(R (R Z3208 u110 110) u125 125),(R (R Z3208 u110 110) u125 125)⟩⟩,⟨⟨Z646,Z4352,(R Z7730 u89 89),Z646⟩,⟨(R u96 Z1657 96),Z5613,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2364 48),(R Z6799 u82 82),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3496,(R (R (R Z7286 u10 10) u74 74) u125 125),Z3496,Z3496⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R Z4538 u29 29),(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R Z1892 u33 33),Z5922,(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨Z2681,(R (R (R Z6916 u10 10) u74 74) u125 125),Z2681,Z2681⟩,⟨Z3715,Z7372,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4026,(R Z7529 u82 82),(R (R Z189 u66 66) u67 67)⟩,⟨Z1316,Z4957,Z1316,Z1316⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z6420 u83 83),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z3028,Z7129,Z3028,Z3028⟩⟩,⟨⟨Z398,Z4230,(R (R Z7641 u85 85) u89 89),Z398⟩,⟨(R u96 Z1547 96),(R Z5263 u29 29),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2243 48),Z6739,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R (R Z7224 u10 10) u74 74) u83 83),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R Z692 u10 10),Z4406,Z7774,(R Z692 u10 10)⟩,⟨(R (R Z1763 u66 66) u114 114),Z5673,(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,⟨(R u112 Z2432 112),(R (R Z6818 u85 85) u89 89),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3540,(R (R Z7309 u82 82) u89 89),Z3540,Z3540⟩⟩,⟨⟨(R (R Z1039 u82 82) u83 83),Z4586,(R (R Z1039 u82 82) u83 83),(R (R Z1039 u82 82) u83 83)⟩,⟨Z1932,(R Z6056 u85 85),Z1932,Z1932⟩,⟨Z2762,(R Z6966 u83 83),Z2762,Z2762⟩,⟨Z3769,(R (R Z7410 u82 82) u125 125),Z3769,Z3769⟩⟩⟩,⟨⟨⟨Z267,Z4074,(R (R Z7551 u82 82) u125 125),Z267⟩,⟨Z1376,Z5041,Z1376,Z1376⟩,⟨Z2144,(R Z6501 u89 89),Z2144,Z2144⟩,⟨Z3078,Z7170,Z3078,Z3078⟩⟩,⟨⟨(R Z537 u3 3),Z4274,(R Z7664 u85 85),(R Z537 u3 3)⟩,⟨(R u96 Z1599 96),Z5375,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2281 112),(R (R Z6756 u10 10) u74 74),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3392,(R (R (R Z7242 u10 10) u74 74) u89 89),Z3392,Z3392⟩⟩,⟨⟨Z749,Z4448,Z749,Z749⟩,⟨Z1826,(R Z5749 u29 29),Z1826,Z1826⟩,⟨(R u112 Z2474 112),Z6842,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3617,(R Z7327 u83 83),Z3617,Z3617⟩⟩,⟨⟨Z1121,Z4646,Z1121,Z1121⟩,⟨(R Z1974 u110 110),Z6145,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u119 (R Z2834 u115 115) 119),Z7011,(R u119 (R Z2834 u115 115) 119),(R u119 (R Z2834 u115 115) 119)⟩,⟨Z3852,(R Z7436 u89 89),Z3852,Z3852⟩⟩⟩,⟨⟨⟨Z310,Z4124,(R (R Z7580 u83 83) u89 89),Z310⟩,⟨(R u32 Z1420 32),Z5078,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2201,(R Z6600 u125 125),Z2201,Z2201⟩,⟨Z3108,(R (R (R Z7189 u10 10) u74 74) u83 83),Z3108,Z3108⟩⟩,⟨⟨Z590,Z4316,(R Z7695 u89 89),Z590⟩,⟨(R u32 Z1637 32),Z5479,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨Z2334,Z6776,Z2334,Z2334⟩,⟨Z3445,(R (R Z7262 u10 10) u74 74),Z3445,Z3445⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4490,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1856,Z5813,Z1856,Z1856⟩,⟨Z2645,(R Z6887 u82 82),Z2645,Z2645⟩,⟨Z3666,(R Z7346 u89 89),Z3666,Z3666⟩⟩,⟨⟨(R u119 Z1184 119),Z4690,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨(R u119 Z2017 119),(R (R Z6225 u10 10) u74 74),(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨Z2885,(R Z7057 u89 89),Z2885,Z2885⟩,⟨Z3874,Z7472,Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z42 1) 2),Z3994,(R (R Z7513 u82 82) u89 89),(R u2 (R u1 Z42 1) 2)⟩,⟨(R u96 Z1242 96),Z4911,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2061 112),(R (R Z6351 u82 82) u83 83),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z2996 u114 114),(R Z7089 u82 82),(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨Z374,Z4198,(R Z7616 u83 83),Z374⟩,⟨(R (R Z1515 u89 89) u125 125),Z5189,(R (R Z1515 u89 89) u125 125),(R (R Z1515 u89 89) u125 125)⟩,⟨Z2231,(R Z6717 u82 82),Z2231,Z2231⟩,⟨(R Z3235 u55 55),(R (R (R Z7210 u10 10) u74 74) u82 82),(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨Z652,Z4366,Z7735,Z652⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5624,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2404 48),(R (R Z6805 u82 82) u125 125),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3505,(R Z7293 u82 82),Z3505,Z3505⟩⟩,⟨⟨Z999,Z4554,Z999,Z999⟩,⟨Z1899,Z5968,Z1899,Z1899⟩,⟨(R u49 Z2698 49),Z6944,(R u49 Z2698 49),(R u49 Z2698 49)⟩,⟨Z3722,Z7378,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4046,(R Z7533 u82 82),(R u65 Z221 65)⟩,⟨(R (R Z1355 u82 82) u89 89),Z4979,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨Z2110,(R (R Z6452 u85 85) u89 89),Z2110,Z2110⟩,⟨Z3035,Z7137,Z3035,Z3035⟩⟩,⟨⟨Z405,Z4246,(R Z7645 u85 85),Z405⟩,⟨(R u96 Z1557 96),Z5309,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2253 48),Z6743,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3322,(R (R (R Z7228 u10 10) u74 74) u85 85),Z3322,Z3322⟩⟩,⟨⟨(R Z697 u10 10),Z4422,Z7785,(R Z697 u10 10)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z5724 u29 29),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2436 112),(R Z6823 u85 85),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3559,(R Z7313 u82 82),Z3559,Z3559⟩⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u29 29),Z4598,(R (R (R Z1067 u5 5) u17 17) u29 29),(R (R (R Z1067 u5 5) u17 17) u29 29)⟩,⟨Z1950,Z6076,Z1950,Z1950⟩,⟨Z2780,(R Z6973 u85 85),Z2780,Z2780⟩,⟨Z3794,(R Z7415 u83 83),Z3794,Z3794⟩⟩⟩,⟨⟨⟨Z287,Z4084,(R Z7564 u82 82),Z287⟩,⟨Z1396,Z5058,Z1396,Z1396⟩,⟨Z2164,Z6535,Z2164,Z2164⟩,⟨Z3086,(R (R (R Z7175 u10 10) u74 74) u83 83),Z3086,Z3086⟩⟩,⟨⟨Z545,Z4282,(R (R Z7672 u85 85) u125 125),Z545⟩,⟨(R u96 Z1603 96),Z5381,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2292,(R (R Z6762 u10 10) u74 74),Z2292,Z2292⟩,⟨Z3397,(R (R (R (R Z7247 u10 10) u74 74) u89 89) u125 125),Z3397,Z3397⟩⟩,⟨⟨Z764,Z4458,Z764,Z764⟩,⟨Z1834,Z5759,Z1834,Z1834⟩,⟨(R u112 Z2483 112),Z6850,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3632,(R (R Z7332 u85 85) u89 89),Z3632,Z3632⟩⟩,⟨⟨(R (R Z1143 u82 82) u85 85),Z4658,(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨Z1990,(R (R (R Z6177 u10 10) u74 74) u82 82),Z1990,Z1990⟩,⟨(R u119 (R Z2839 u115 115) 119),(R (R (R Z7039 u10 10) u74 74) u82 82),(R u119 (R Z2839 u115 115) 119),(R u119 (R Z2839 u115 115) 119)⟩,⟨Z3859,Z7445,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z4134,(R (R Z7586 u83 83) u89 89),(R (R Z326 u3 3) u5 5)⟩,⟨(R u32 Z1430 32),Z5118,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2206,Z6620,Z2206,Z2206⟩,⟨(R (R Z3131 u29 29) u57 57),(R (R Z7193 u10 10) u74 74),(R (R Z3131 u29 29) u57 57),(R (R Z3131 u29 29) u57 57)⟩⟩,⟨⟨Z601,Z4324,(R Z7699 u89 89),Z601⟩,⟨(R u96 Z1644 96),Z5495,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R Z2343 u110 110),(R Z6781 u85 85),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨Z3451,(R (R Z7270 u10 10) u74 74),Z3451,Z3451⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4498,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1860,Z5849,Z1860,Z1860⟩,⟨(R (R Z2649 u50 50) u51 51),(R (R Z6902 u10 10) u74 74),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3675,(R (R Z7352 u89 89) u125 125),Z3675,Z3675⟩⟩,⟨⟨(R u32 Z1203 32),Z4708,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2021,(R Z6240 u82 82),Z2021,Z2021⟩,⟨(R u113 Z2933 113),Z7062,(R u113 Z2933 113),(R u113 Z2933 113)⟩,⟨Z3878,(R Z7488 u125 125),Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨Z159,(R Z4008 u29 29),(R (R Z7517 u82 82) u89 89),Z159⟩,⟨(R (R (R Z1275 u9 9) u17 17) u29 29),Z4916,(R (R (R Z1275 u9 9) u17 17) u29 29),(R (R (R Z1275 u9 9) u17 17) u29 29)⟩,⟨(R u112 Z2070 112),(R Z6368 u82 82),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3005,(R Z7101 u83 83),Z3005,Z3005⟩⟩,⟨⟨Z379,(R Z4210 u29 29),(R (R Z7632 u83 83) u125 125),Z379⟩,⟨Z1519,Z5235,Z1519,Z1519⟩,⟨Z2235,(R (R Z6731 u10 10) u74 74),Z2235,Z2235⟩,⟨Z3256,(R (R (R (R Z7215 u10 10) u74 74) u83 83) u85 85),Z3256,Z3256⟩⟩,⟨⟨Z658,Z4382,Z7751,Z658⟩,⟨(R u2 Z1725 2),(R Z5653 u29 29),(R u2 Z1725 2),(R u2 Z1725 2)⟩,⟨(R u48 Z2408 48),(R Z6809 u83 83),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3515,Z7297,Z3515,Z3515⟩⟩,⟨⟨Z1011,Z4564,Z1011,Z1011⟩,⟨Z1919,Z6004,Z1919,Z1919⟩,⟨(R u113 Z2713 113),(R Z6949 u82 82),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3759,Z7389,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4056,(R Z7539 u82 82),(R u65 Z233 65)⟩,⟨(R (R Z1359 u74 74) u82 82),Z4985,(R (R Z1359 u74 74) u82 82),(R (R Z1359 u74 74) u82 82)⟩,⟨Z2121,(R Z6468 u85 85),Z2121,Z2121⟩,⟨(R Z3047 u115 115),Z7145,(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z4258,(R (R Z7651 u85 85) u125 125),(R (R Z455 u74 74) u89 89)⟩,⟨(R u96 Z1561 96),Z5326,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2260 48),(R (R Z6748 u10 10) u74 74),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3335,(R (R (R Z7233 u10 10) u74 74) u85 85),Z3335,Z3335⟩⟩,⟨⟨(R Z721 u110 110),Z4430,(R Z7811 u125 125),(R Z721 u110 110)⟩,⟨(R (R Z1814 u67 67) u115 115),(R Z5739 u29 29),(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u48 Z2460 48),(R Z6830 u89 89),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3566,(R (R Z7319 u82 82) u125 125),Z3566,Z3566⟩⟩,⟨⟨Z1099,Z4614,Z1099,Z1099⟩,⟨Z1956,Z6105,Z1956,Z1956⟩,⟨(R Z2785 u114 114),(R Z6987 u89 89),(R Z2785 u114 114),(R Z2785 u114 114)⟩,⟨Z3828,(R (R Z7422 u83 83) u125 125),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4096,(R (R Z7570 u83 83) u85 85),(R Z294 u66 66)⟩,⟨(R Z1409 u89 89),Z5064,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨(R Z2183 u110 110),Z6560,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3093,(R (R Z7179 u10 10) u74 74),Z3093,Z3093⟩⟩,⟨⟨(R Z559 u67 67),Z4292,(R (R Z7681 u85 85) u125 125),(R Z559 u67 67)⟩,⟨(R u96 Z1607 96),Z5414,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2304,(R Z6766 u83 83),Z2304,Z2304⟩,⟨Z3430,(R (R Z7251 u10 10) u74 74),Z3430,Z3430⟩⟩,⟨⟨Z768,Z4466,Z768,Z768⟩,⟨Z1845,Z5785,Z1845,Z1845⟩,⟨(R u113 Z2515 113),Z6863,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3651,(R Z7337 u85 85),Z3651,Z3651⟩⟩,⟨⟨(R Z1147 u82 82),Z4666,(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨(R u119 Z2006 119),(R (R Z6193 u10 10) u74 74),(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨(R Z2865 u55 55),(R (R Z7043 u10 10) u74 74),(R Z2865 u55 55),(R Z2865 u55 55)⟩,⟨Z3863,Z7453,Z3863,Z3863⟩⟩⟩,⟨⟨⟨Z335,Z4150,(R Z7591 u83 83),Z335⟩,⟨(R u96 Z1444 96),(R Z5127 u29 29),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2214,Z6648,Z2214,Z2214⟩,⟨Z3166,(R (R Z7197 u10 10) u74 74),Z3166,Z3166⟩⟩,⟨⟨Z616,Z4332,(R Z7705 u89 89),Z616⟩,⟨(R u96 Z1649 96),Z5508,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2349 48),Z6791,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3456,(R (R Z7275 u10 10) u74 74),Z3456,Z3456⟩⟩,⟨⟨Z894,(R Z4514 u29 29),Z894,Z894⟩,⟨Z1866,Z5863,Z1866,Z1866⟩,⟨Z2671,(R (R (R Z6906 u10 10) u74 74) u89 89),Z2671,Z2671⟩,⟨Z3683,(R Z7361 u125 125),Z3683,Z3683⟩⟩,⟨⟨(R u32 Z1212 32),Z4720,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2030,Z6257,Z2030,Z2030⟩,⟨Z2959,(R Z7067 u125 125),Z2959,Z2959⟩,⟨Z3883,(R (R Z7493 u82 82) u83 83),Z3883,Z3883⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3976,(R (R Z7503 u82 82) u85 85),(R u65 Z31 65)⟩,⟨(R u32 Z1221 32),(R Z4740 u29 29),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2041 48),(R Z6304 u85 85),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R (R Z2970 u50 50) u57 57),Z7075,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R Z349 u67 67),Z4166,(R Z7598 u83 83),(R Z349 u67 67)⟩,⟨(R u96 Z1452 96),Z5158,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2224,Z6684,Z2224,Z2224⟩,⟨(R (R Z3205 u110 110) u125 125),(R (R (R (R Z7203 u10 10) u74 74) u82 82) u85 85),(R (R Z3205 u110 110) u125 125),(R (R Z3205 u110 110) u125 125)⟩⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u29 29),Z4344,(R (R Z7717 u89 89) u125 125),(R (R (R Z643 u5 5) u9 9) u29 29)⟩,⟨(R u96 Z1654 96),Z5597,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2361 48),(R Z6796 u82 82),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3464,(R (R (R Z7282 u10 10) u74 74) u125 125),Z3464,Z3464⟩⟩,⟨⟨Z941,(R Z4530 u29 29),Z941,Z941⟩,⟨Z1871,Z5871,Z1871,Z1871⟩,⟨(R (R Z2676 u114 114) u115 115),(R (R Z6912 u10 10) u74 74),(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,⟨Z3704,Z7367,Z3704,Z3704⟩⟩⟩,⟨⟨⟨Z186,Z4018,(R Z7523 u82 82),Z186⟩,⟨Z1311,Z4951,Z1311,Z1311⟩,⟨Z2079,(R (R Z6404 u83 83) u85 85),Z2079,Z2079⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z7123 u89 89),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z389,Z4222,(R (R Z7637 u85 85) u89 89),Z389⟩,⟨(R u32 Z1534 32),(R Z5258 u29 29),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2240,(R Z6736 u85 85),Z2240,Z2240⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R (R Z7220 u10 10) u74 74) u83 83),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z669,Z4398,Z7769,Z669⟩,⟨(R Z1759 u114 114),(R Z5662 u29 29),(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u112 Z2429 112),(R Z6815 u83 83),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3525,(R Z7306 u125 125),Z3525,Z3525⟩⟩,⟨⟨(R (R Z1036 u82 82) u83 83),Z4574,(R (R Z1036 u82 82) u83 83),(R (R Z1036 u82 82) u83 83)⟩,⟨Z1929,Z6040,Z1929,Z1929⟩,⟨Z2750,(R (R Z6959 u83 83) u85 85),Z2750,Z2750⟩,⟨Z3764,(R (R Z7400 u82 82) u89 89),Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z263,Z4066,(R Z7546 u82 82),Z263⟩,⟨Z1372,(R Z5005 u29 29),Z1372,Z1372⟩,⟨Z2135,(R (R Z6492 u85 85) u125 125),Z2135,Z2135⟩,⟨Z3073,Z7156,Z3073,Z3073⟩⟩,⟨⟨Z531,Z4268,(R Z7660 u85 85),Z531⟩,⟨(R u32 Z1580 32),(R Z5368 u29 29),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2275 112),(R (R (R Z6753 u10 10) u74 74) u89 89),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3385,(R (R (R Z7239 u10 10) u74 74) u89 89),Z3385,Z3385⟩⟩,⟨⟨Z746,Z4442,Z746,Z746⟩,⟨Z1821,(R Z5746 u29 29),Z1821,Z1821⟩,⟨(R u48 Z2469 48),(R (R Z6838 u89 89) u125 125),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3614,(R Z7324 u83 83),Z3614,Z3614⟩⟩,⟨⟨Z1107,Z4634,Z1107,Z1107⟩,⟨Z1969,Z6133,Z1969,Z1969⟩,⟨(R u119 Z2823 119),Z7001,(R u119 Z2823 119),(R u119 Z2823 119)⟩,⟨Z3842,(R (R Z7433 u85 85) u125 125),Z3842,Z3842⟩⟩⟩,⟨⟨⟨Z300,Z4114,(R (R (R Z7577 u83 83) u85 85) u125 125),Z300⟩,⟨(R u32 Z1414 32),Z5070,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2189,Z6572,Z2189,Z2189⟩,⟨Z3101,(R (R Z7186 u10 10) u74 74),Z3101,Z3101⟩⟩,⟨⟨(R Z586 u10 10),Z4306,(R Z7690 u89 89),(R Z586 u10 10)⟩,⟨(R u32 Z1630 32),(R Z5455 u29 29),(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨Z2314,Z6771,Z2314,Z2314⟩,⟨Z3437,(R (R Z7257 u10 10) u74 74),Z3437,Z3437⟩⟩,⟨⟨Z774,Z4482,Z774,Z774⟩,⟨Z1852,Z5805,Z1852,Z1852⟩,⟨(R u113 Z2520 113),Z6881,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3660,(R Z7343 u89 89),Z3660,Z3660⟩⟩,⟨⟨Z1160,Z4678,Z1160,Z1160⟩,⟨Z2014,(R (R Z6216 u10 10) u74 74),Z2014,Z2014⟩,⟨(R u119 Z2872 119),(R (R (R Z7052 u10 10) u74 74) u125 125),(R u119 Z2872 119),(R u119 Z2872 119)⟩,⟨Z3870,(R Z7460 u125 125),Z3870,Z3870⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z38 1) 2),Z3986,(R (R Z7510 u82 82) u85 85),(R u2 (R u1 Z38 1) 2)⟩,⟨(R u96 Z1236 96),Z4904,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2048 48),Z6320,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2991,(R (R Z7083 u82 82) u85 85),Z2991,Z2991⟩⟩,⟨⟨Z356,Z4190,(R Z7605 u83 83),Z356⟩,⟨Z1463,Z5176,Z1463,Z1463⟩,⟨Z2228,(R Z6712 u125 125),Z2228,Z2228⟩,⟨Z3211,(R (R (R Z7207 u10 10) u74 74) u82 82),Z3211,Z3211⟩⟩,⟨⟨Z647,Z4354,(R (R Z7732 u89 89) u125 125),Z647⟩,⟨(R u96 Z1658 96),Z5616,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2401,(R Z6800 u82 82),Z2401,Z2401⟩,⟨Z3500,(R (R Z7290 u10 10) u74 74),Z3500,Z3500⟩⟩,⟨⟨Z989,(R Z4542 u29 29),Z989,Z989⟩,⟨(R (R Z1894 u5 5) u33 33),Z5934,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R u49 Z2686 49),Z6927,(R u49 Z2686 49),(R u49 Z2686 49)⟩,⟨Z3716,Z7374,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4030,(R (R Z7530 u82 82) u125 125),(R (R Z190 u66 66) u67 67)⟩,⟨(R Z1330 u10 10),Z4959,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z6425 u83 83),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3029,Z7131,Z3029,Z3029⟩⟩,⟨⟨Z401,Z4236,(R (R (R Z7642 u85 85) u89 89) u125 125),Z401⟩,⟨(R u96 Z1548 96),(R Z5266 u29 29),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2247 48),Z6740,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R (R Z7225 u10 10) u74 74) u83 83),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R Z693 u10 10),Z4410,(R Z7775 u125 125),(R Z693 u10 10)⟩,⟨Z1765,(R Z5711 u29 29),Z1765,Z1765⟩,⟨(R u112 Z2433 112),(R Z6819 u85 85),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3543,(R Z7310 u82 82),Z3543,Z3543⟩⟩,⟨⟨(R Z1040 u83 83),Z4590,(R Z1040 u83 83),(R Z1040 u83 83)⟩,⟨Z1934,Z6062,Z1934,Z1934⟩,⟨Z2768,(R Z6969 u83 83),Z2768,Z2768⟩,⟨Z3771,(R (R Z7411 u83 83) u85 85),Z3771,Z3771⟩⟩⟩,⟨⟨⟨Z275,(R Z4078 u29 29),(R Z7555 u82 82),Z275⟩,⟨Z1377,Z5053,Z1377,Z1377⟩,⟨(R Z2158 u10 10),(R Z6524 u89 89),(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨Z3080,(R Z7172 u125 125),Z3080,Z3080⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4276,(R Z7665 u85 85),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1600 96),Z5376,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2285 112),(R (R Z6757 u10 10) u74 74),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3393,(R (R (R Z7243 u10 10) u74 74) u89 89),Z3393,Z3393⟩⟩,⟨⟨Z761,Z4450,Z761,Z761⟩,⟨Z1827,(R Z5750 u29 29),Z1827,Z1827⟩,⟨(R u112 Z2475 112),Z6843,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3618,(R Z7329 u83 83),Z3618,Z3618⟩⟩,⟨⟨Z1137,Z4650,Z1137,Z1137⟩,⟨(R Z1976 u110 110),Z6149,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u119 (R Z2835 u115 115) 119),Z7028,(R u119 (R Z2835 u115 115) 119),(R u119 (R Z2835 u115 115) 119)⟩,⟨Z3854,(R Z7437 u89 89),Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z320,Z4126,(R (R Z7581 u83 83) u89 89),Z320⟩,⟨(R u32 Z1424 32),Z5079,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2203,Z6604,Z2203,Z2203⟩,⟨(R (R Z3127 u29 29) u57 57),(R (R (R Z7190 u10 10) u74 74) u85 85),(R (R Z3127 u29 29) u57 57),(R (R Z3127 u29 29) u57 57)⟩⟩,⟨⟨(R Z591 u10 10),Z4318,(R (R Z7696 u89 89) u125 125),(R Z591 u10 10)⟩,⟨(R u32 Z1639 32),Z5480,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨Z2336,Z6777,Z2336,Z2336⟩,⟨Z3446,(R (R Z7263 u10 10) u74 74),Z3446,Z3446⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4492,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1857,Z5814,Z1857,Z1857⟩,⟨Z2646,(R Z6889 u85 85),Z2646,Z2646⟩,⟨Z3668,(R Z7348 u89 89),Z3668,Z3668⟩⟩,⟨⟨(R u119 Z1194 119),Z4694,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨Z2018,(R (R Z6227 u10 10) u74 74),Z2018,Z2018⟩,⟨Z2892,Z7058,Z2892,Z2892⟩,⟨Z3875,Z7477,Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z45 1) 2),Z3998,(R (R Z7514 u82 82) u89 89),(R u2 (R u1 Z45 1) 2)⟩,⟨(R u96 Z1244 96),Z4912,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2064 112),(R (R Z6354 u82 82) u85 85),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R Z2997 u114 114),(R Z7090 u82 82),(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨Z375,Z4202,(R (R Z7617 u83 83) u125 125),Z375⟩,⟨(R (R Z1516 u85 85) u125 125),Z5191,(R (R Z1516 u85 85) u125 125),(R (R Z1516 u85 85) u125 125)⟩,⟨Z2232,(R Z6718 u83 83),Z2232,Z2232⟩,⟨(R Z3236 u55 55),(R (R (R Z7212 u10 10) u74 74) u82 82),(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨Z654,Z4370,Z7739,Z654⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5632,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2405 48),(R (R Z6806 u83 83) u85 85),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3506,(R Z7294 u83 83),Z3506,Z3506⟩⟩,⟨⟨Z1005,Z4556,Z1005,Z1005⟩,⟨Z1905,(R Z5977 u83 83),Z1905,Z1905⟩,⟨(R u49 Z2699 49),(R (R Z6946 u82 82) u83 83),(R u49 Z2699 49),(R u49 Z2699 49)⟩,⟨Z3724,Z7381,Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4050,(R Z7534 u82 82),(R u65 Z225 65)⟩,⟨(R (R Z1356 u74 74) u89 89),Z4981,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨Z2113,(R Z6456 u85 85),Z2113,Z2113⟩,⟨Z3041,Z7139,Z3041,Z3041⟩⟩,⟨⟨(R u65 Z443 65),Z4250,(R Z7647 u85 85),(R u65 Z443 65)⟩,⟨(R u96 Z1558 96),Z5315,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2254 48),Z6745,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3328,(R (R (R Z7229 u10 10) u74 74) u85 85),Z3328,Z3328⟩⟩,⟨⟨Z705,Z4424,(R Z7795 u125 125),Z705⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R Z5732 u29 29),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2437 112),(R Z6824 u85 85),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3560,(R Z7314 u82 82),Z3560,Z3560⟩⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u29 29),Z4604,(R (R (R Z1068 u5 5) u17 17) u29 29),(R (R (R Z1068 u5 5) u17 17) u29 29)⟩,⟨Z1951,Z6084,Z1951,Z1951⟩,⟨(R Z2781 u114 114),(R Z6974 u85 85),(R Z2781 u114 114),(R Z2781 u114 114)⟩,⟨Z3810,(R Z7416 u83 83),Z3810,Z3810⟩⟩⟩,⟨⟨⟨Z288,Z4086,(R (R Z7566 u82 82) u125 125),Z288⟩,⟨Z1405,Z5059,Z1405,Z1405⟩,⟨Z2165,Z6540,Z2165,Z2165⟩,⟨Z3087,(R (R (R Z7176 u10 10) u74 74) u85 85),Z3087,Z3087⟩⟩,⟨⟨Z548,Z4286,(R Z7676 u85 85),Z548⟩,⟨(R u96 Z1604 96),Z5383,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2295,(R (R (R Z6763 u10 10) u74 74) u125 125),Z2295,Z2295⟩,⟨Z3399,(R (R Z7248 u10 10) u74 74),Z3399,Z3399⟩⟩,⟨⟨Z765,Z4460,Z765,Z765⟩,⟨Z1840,Z5777,Z1840,Z1840⟩,⟨(R u112 Z2484 112),Z6851,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3644,(R Z7333 u85 85),Z3644,Z3644⟩⟩,⟨⟨(R (R Z1144 u82 82) u85 85),Z4660,(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨(R Z2001 u55 55),(R (R (R Z6178 u10 10) u74 74) u82 82),(R Z2001 u55 55),(R Z2001 u55 55)⟩,⟨Z2840,(R (R (R Z7040 u10 10) u74 74) u83 83),Z2840,Z2840⟩,⟨Z3860,Z7446,Z3860,Z3860⟩⟩⟩,⟨⟨⟨Z328,Z4138,(R (R (R Z7587 u83 83) u89 89) u125 125),Z328⟩,⟨(R u32 Z1431 32),Z5120,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2208,Z6624,Z2208,Z2208⟩,⟨Z3158,(R (R Z7194 u10 10) u74 74),Z3158,Z3158⟩⟩,⟨⟨(R Z612 u74 74),(R Z4326 u29 29),(R Z7702 u89 89),(R Z612 u74 74)⟩,⟨(R u96 Z1645 96),Z5505,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z6782 u89 89),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3452,(R (R (R Z7271 u10 10) u74 74) u125 125),Z3452,Z3452⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4502,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1863,Z5853,Z1863,Z1863⟩,⟨(R (R Z2650 u50 50) u51 51),(R (R (R Z6903 u10 10) u74 74) u82 82),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3677,Z7353,Z3677,Z3677⟩⟩,⟨⟨(R u32 Z1206 32),Z4710,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u119 Z2022 119),(R Z6244 u83 83),(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨(R (R Z2942 u89 89) u125 125),Z7063,(R (R Z2942 u89 89) u125 125),(R (R Z2942 u89 89) u125 125)⟩,⟨Z3880,(R (R (R Z7490 u82 82) u83 83) u89 89),Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z4010,(R (R Z7519 u82 82) u89 89),Z160⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z4924,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2071 112),(R Z6372 u82 82),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3006,(R Z7105 u83 83),Z3006,Z3006⟩⟩,⟨⟨Z380,(R Z4212 u29 29),(R (R Z7633 u85 85) u89 89),Z380⟩,⟨(R u32 Z1530 32),(R Z5236 u29 29),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2236,Z6732,Z2236,Z2236⟩,⟨(R Z3260 u125 125),(R (R (R (R Z7216 u10 10) u74 74) u83 83) u89 89),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨Z659,Z4386,Z7752,Z659⟩,⟨(R u2 Z1727 2),(R Z5654 u29 29),(R u2 Z1727 2),(R u2 Z1727 2)⟩,⟨(R u48 Z2409 48),(R Z6810 u83 83),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3519,Z7298,Z3519,Z3519⟩⟩,⟨⟨Z1014,Z4566,Z1014,Z1014⟩,⟨Z1920,Z6005,Z1920,Z1920⟩,⟨(R u119 (R u113 Z2719 113) 119),(R Z6950 u82 82),(R u119 (R u113 Z2719 113) 119),(R u119 (R u113 Z2719 113) 119)⟩,⟨Z3760,Z7390,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4058,(R Z7540 u82 82),(R u65 Z238 65)⟩,⟨Z1360,Z4990,Z1360,Z1360⟩,⟨Z2130,(R Z6472 u85 85),Z2130,Z2130⟩,⟨(R Z3049 u115 115),Z7147,(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z512,Z4260,(R Z7652 u85 85),Z512⟩,⟨Z1572,Z5346,Z1572,Z1572⟩,⟨(R u48 Z2261 48),(R (R Z6749 u10 10) u74 74),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3337,(R (R (R Z7235 u10 10) u74 74) u85 85),Z3337,Z3337⟩⟩,⟨⟨(R (R Z723 u74 74) u110 110),Z4432,(R Z7817 u125 125),(R (R Z723 u74 74) u110 110)⟩,⟨(R (R Z1815 u67 67) u115 115),(R Z5741 u29 29),(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u48 Z2462 48),(R Z6831 u89 89),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3572,(R (R Z7320 u83 83) u85 85),Z3572,Z3572⟩⟩,⟨⟨Z1100,Z4618,Z1100,Z1100⟩,⟨Z1957,Z6111,Z1957,Z1957⟩,⟨(R Z2786 u114 114),(R Z6990 u89 89),(R Z2786 u114 114),(R Z2786 u114 114)⟩,⟨Z3829,(R (R Z7423 u85 85) u89 89),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4098,(R (R Z7572 u83 83) u85 85),(R Z295 u66 66)⟩,⟨(R (R Z1410 u83 83) u89 89),Z5065,(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,⟨(R (R Z2184 u74 74) u110 110),Z6561,(R (R Z2184 u74 74) u110 110),(R (R Z2184 u74 74) u110 110)⟩,⟨Z3094,(R (R Z7180 u10 10) u74 74),Z3094,Z3094⟩⟩,⟨⟨(R Z560 u67 67),Z4294,(R (R Z7686 u85 85) u125 125),(R Z560 u67 67)⟩,⟨(R u96 Z1608 96),Z5416,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2307,(R Z6767 u85 85),Z2307,Z2307⟩,⟨Z3432,(R (R Z7252 u10 10) u74 74),Z3432,Z3432⟩⟩,⟨⟨Z769,Z4468,Z769,Z769⟩,⟨Z1846,Z5786,Z1846,Z1846⟩,⟨(R u113 Z2516 113),Z6869,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3653,(R Z7338 u85 85),Z3653,Z3653⟩⟩,⟨⟨Z1148,Z4668,Z1148,Z1148⟩,⟨Z2007,(R (R Z6194 u10 10) u74 74),Z2007,Z2007⟩,⟨Z2866,(R (R Z7044 u10 10) u74 74),Z2866,Z2866⟩,⟨Z3864,Z7454,Z3864,Z3864⟩⟩⟩,⟨⟨⟨Z336,Z4154,(R Z7592 u83 83),Z336⟩,⟨(R u96 Z1445 96),Z5129,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2217,(R Z6652 u125 125),Z2217,Z2217⟩,⟨Z3167,(R (R Z7199 u10 10) u74 74),Z3167,Z3167⟩⟩,⟨⟨(R Z617 u74 74),Z4334,(R Z7710 u89 89),(R Z617 u74 74)⟩,⟨(R u96 Z1650 96),(R Z5587 u29 29),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2350 48),(R Z6792 u125 125),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3458,(R (R Z7276 u10 10) u74 74),Z3458,Z3458⟩⟩,⟨⟨(R u2 Z895 2),(R Z4516 u29 29),(R u2 Z895 2),(R u2 Z895 2)⟩,⟨Z1867,Z5865,Z1867,Z1867⟩,⟨Z2672,(R (R Z6907 u10 10) u74 74),Z2672,Z2672⟩,⟨Z3684,Z7362,Z3684,Z3684⟩⟩,⟨⟨(R u32 Z1215 32),Z4722,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2032 48),Z6264,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2962,(R Z7070 u85 85),Z2962,Z2962⟩,⟨Z3884,(R (R Z7495 u82 82) u83 83),Z3884,Z3884⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35466 ok35466)
