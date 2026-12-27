import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1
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
private def s39884 : Store4 := (node (node (node (node (node (node (lf 1204363) (lf 878288799225069596) (lf 1204363) (lf 1204363)) (node (lf 1062952877763625100) (lf 9150566931048665137180) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 42336231399437) (lf 7748371178268217606156) (lf 42336231399437) (lf 42336231399437)) (node (lf 1080994218401956012) (lf 8560172038198548529174) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 113811198828687) (lf 954870334929666092) (lf 113811198828687) (lf 113811198828687)) (node (lf 31339772796967) (lf 8043618185729653817398) (lf 31339772796967) (lf 31339772796967)) (node (lf 49483795300435) (lf 6051225688587089690638) (lf 49483795300435) (lf 49483795300435)) (node (lf 9150697582724241866934) (lf 9002920919765170602010) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14564139161) (lf 927853686511222860) (lf 14564139161) (lf 14564139161)) (node (lf 4094124085) (lf 882787994900373526) (lf 4094124085) (lf 4094124085)) (node (lf 5973401685) (lf 9076842997451894620174) (lf 5973401685) (lf 5973401685)) (node (lf 3375385) (lf 9224480012531250675748) (lf 3375385) (lf 3375385))) (node (node (lf 270365) (lf 6346382606463792283672) (lf 270365) (lf 270365)) (node (lf 5704851525) (lf 1107993271278157892) (lf 5704851525) (lf 5704851525)) (node (lf 778321) (lf 1044943972181000212) (lf 778321) (lf 778321)) (node (lf 3457393) (lf 1126010965704917042) (lf 3457393) (lf 3457393)))) (node (node (node (lf 11275534480) (lf 1080953531236483100) (lf 11275534480) (lf 11275534480)) (node (lf 12752117902) (lf 7600842271570151194654) (lf 12752117902) (lf 12752117902)) (node (lf 130305886822541) (lf 882782497342373900) (lf 130305886822541) (lf 130305886822541)) (node (lf 132506990739664) (lf 9076861016248450646038) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 114910844559503) (lf 981880387217866798) (lf 114910844559503) (lf 114910844559503)) (node (lf 1107989974287310998) (lf 675616918576742412) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 1744981) (lf 7748371179367729233934) (lf 1744981) (lf 1744981)) (node (lf 1121531563521802424) (lf 909817289648685092) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 102814874558603) (lf 963886879429279828) (lf 102814874558603) (lf 102814874558603)) (node (lf 1564735) (lf 909815645750247450) (lf 1564735) (lf 1564735)) (node (lf 14564368537) (lf 84665750994964) (lf 14564368537) (lf 14564368537)) (node (lf 3490079) (lf 1107993268392067110) (lf 3490079) (lf 3490079))) (node (node (lf 94569275629730) (lf 7600842268271616311320) (lf 94569275629730) (lf 94569275629730)) (node (lf 127007486189767) (lf 5682236762817187397644) (lf 127007486189767) (lf 127007486189767)) (node (lf 1990891) (lf 1108015258624950292) (lf 1990891) (lf 1990891)) (node (lf 3506559) (lf 8560199085085080240196) (lf 3506559) (lf 3506559)))) (node (node (node (lf 42334217707533) (lf 927848736225869854) (lf 42334217707533) (lf 42334217707533)) (node (lf 11879686313) (lf 7896044219945569435678) (lf 11879686313) (lf 11879686313)) (node (lf 114912858300615) (lf 8560199054298754662412) (lf 114912858300615) (lf 114912858300615)) (node (lf 7852425268) (lf 891797393312628762) (lf 7852425268) (lf 7852425268))) (node (node (lf 46732801187861) (lf 900819991971561526) (lf 46732801187861) (lf 46732801187861)) (node (lf 12416639145) (lf 738668412871671822) (lf 12416639145) (lf 12416639145)) (node (lf 118761551708356) (lf 882783596854001678) (lf 118761551708356) (lf 118761551708356)) (node (lf 16846332141) (lf 7453367401470543560740) (lf 16846332141) (lf 16846332141))) (node (node (lf 33537051025421) (lf 5756068777307456864272) (lf 33537051025421) (lf 33537051025421)) (node (lf 12819292319) (lf 909817295487451172) (lf 12819292319) (lf 12819292319)) (node (lf 67626072694811) (lf 1044925280483049492) (lf 67626072694811) (lf 67626072694811)) (node (lf 3473729) (lf 1098993765584617510) (lf 3473729) (lf 3473729))) (node (node (lf 10920940896786848227364) (lf 7822131141761518780444) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 128106595147973) (lf 882782497342128140) (lf 128106595147973) (lf 128106595147973)) (node (lf 65978214719560) (lf 738672805616582678) (lf 65978214719560) (lf 65978214719560)) (node (lf 927848735286345744) (lf 8707809067571555745862) (lf 927848735286345744) (lf 927848735286345744)))) (node (node (node (lf 1171471) (lf 927833893154439208) (lf 1171471) (lf 1171471)) (node (lf 29140480991253) (lf 8043618178033072422952) (lf 29140480991253) (lf 29140480991253)) (node (lf 7583965257) (lf 891790796242714638) (lf 7583965257) (lf 7583965257)) (node (lf 69277219209270) (lf 7453367395972985421850) (lf 69277219209270) (lf 69277219209270))) (node (node (lf 100615985488019) (lf 981886984287633466) (lf 100615985488019) (lf 100615985488019)) (node (lf 4228341811) (lf 10804838420) (lf 4228341811) (lf 4228341811)) (node (lf 119311441748167) (lf 7748524301755060109326) (lf 119311441748167) (lf 119311441748167)) (node (lf 17114808510) (lf 8707773020082839044132) (lf 17114808510) (lf 17114808510))) (node (node (lf 52231030431771) (lf 7895918111459421437968) (lf 52231030431771) (lf 52231030431771)) (node (lf 1564849) (lf 108862456250418) (lf 1564849) (lf 1564849)) (node (lf 6241869853) (lf 108856349179924) (lf 6241869853) (lf 6241869853)) (node (lf 3359063) (lf 1062957271447273522) (lf 3359063) (lf 3359063))) (node (node (lf 3020201997) (lf 7822230220953321111580) (lf 3020201997) (lf 3020201997)) (node (lf 50033081294923) (lf 693631310979350540) (lf 50033081294923) (lf 50033081294923)) (node (lf 15906726091) (lf 1062931982679588886) (lf 15906726091) (lf 15906726091)) (lf 810737553325326360)))) (node (node (node (node (lf 1597587) (lf 810737553593761820) (lf 1597587) (lf 1597587)) (node (lf 3288719375) (lf 6862963501421172195358) (lf 3288719375) (lf 3288719375)) (node (lf 100344237589254090412032012) (lf 9076536751577721241612) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 8523472943) (lf 9224254824853300346902) (lf 8523472943) (lf 8523472943))) (node (node (lf 927837191354318991) (lf 1116987276527599660) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 34638307680295) (lf 8043735281518988918842) (lf 34638307680295) (lf 34638307680295)) (node (lf 120410953392339) (lf 7305604285601620901902) (lf 120410953392339) (lf 120410953392339)) (node (lf 66528440393833) (lf 8707809043382299934746) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 50029859676187) (lf 981896879892283468) (lf 50029859676187) (lf 50029859676187)) (node (lf 4094074909) (lf 1062938032812687382) (lf 4094074909) (lf 4094074909)) (node (lf 5973385289) (lf 82466727706644) (lf 5973385289) (lf 5973385289)) (node (lf 3490073) (lf 115454224252966) (lf 3490073) (lf 3490073))) (node (node (lf 1319069) (lf 7526974227183351070744) (lf 1319069) (lf 1319069)) (node (lf 954875284611965122) (lf 1044943976006484038) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 1056857) (lf 1126008766681628692) (lf 1056857) (lf 1056857)) (node (lf 3375481) (lf 1108000964973576242) (lf 3375481) (lf 3375481)))) (node (node (node (lf 109962438312080) (lf 774708756708950046) (lf 109962438312080) (lf 109962438312080)) (node (lf 3288719377) (lf 9371729702649489375262) (lf 3288719377) (lf 3288719377)) (node (lf 1062962225558880396) (lf 1098955282677383180) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1085497268139327664) (lf 738675004639838234) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 14027202705) (lf 819754099167117364) (lf 14027202705) (lf 14027202705)) (node (lf 1515577) (lf 88520081588236) (lf 1515577) (lf 1515577)) (node (lf 51132995624981) (lf 9076536752677232869390) (lf 51132995624981) (lf 51132995624981)) (node (lf 69827243499579) (lf 1098968476816818212) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 102815008776331) (lf 1117009268907638868) (lf 102815008776331) (lf 102815008776331)) (node (lf 8523341883) (lf 1098966830100152346) (lf 8523341883) (lf 8523341883)) (node (lf 9150562459341049888920) (lf 945840589646282772) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 3506473) (lf 1044943972181000230) (lf 3506473) (lf 3506473))) (node (node (lf 29689901285415) (lf 7896017195049270280216) (lf 29689901285415) (lf 29689901285415)) (node (lf 1035941177416278210) (lf 7231763265011608305676) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 1990819) (lf 1126035154961088532) (lf 1990819) (lf 1990819)) (node (lf 734172510832263184) (lf 8560235113882099269700) (lf 734172510832263184) (lf 734172510832263184)))) (node (node (node (lf 95117487743115) (lf 981874339568369694) (lf 95117487743115) (lf 95117487743115)) (node (lf 16174686377) (lf 9371783745845017919518) (lf 16174686377) (lf 16174686377)) (node (lf 114363102478534) (lf 8707809035685718540300) (lf 114363102478534) (lf 114363102478534)) (node (lf 16712114357) (lf 1062934181702844442) (lf 16712114357) (lf 16712114357))) (node (node (lf 47830836387863) (lf 963870386754863158) (lf 47830836387863) (lf 47830836387863)) (node (lf 12416622745) (lf 78073983025166) (lf 12416622745) (lf 12416622745)) (node (lf 1761367) (lf 1062927584633176078) (lf 1761367) (lf 1761367)) (node (lf 16779215084) (lf 9002893903664964468772) (lf 16779215084) (lf 16779215084))) (node (node (lf 85837127663781805736230924) (lf 6862873421732043227152) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 17114325151) (lf 10804936742) (lf 17114325151) (lf 17114325151)) (node (lf 104576584825608357357895706) (lf 1125990074983677972) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3424585) (lf 1099005860212703270) (lf 3424585) (lf 3424585))) (node (node (lf 15637749925) (lf 9150296715071022415900) (lf 15637749925) (lf 15637749925)) (node (lf 128107668906183) (lf 1044912086343385100) (lf 128107668906183) (lf 128107668906183)) (node (lf 132506789404841) (lf 7748371183765775745046) (lf 132506789404841) (lf 132506789404841)) (node (lf 1080953530431176720) (lf 9076897071433748742214) (lf 1080953530431176720) (lf 1080953530431176720)))) (node (node (node (lf 43433863667727) (lf 981877088682983464) (lf 43433863667727) (lf 43433863667727)) (node (lf 64324987297813) (lf 8043618180232095678508) (lf 64324987297813) (lf 64324987297813)) (node (lf 14027448521) (lf 1107963581577723918) (lf 14027448521) (lf 14027448521)) (node (lf 140204444672215) (lf 9002893898167406329882) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 963857191877664914) (lf 1144016570873266234) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 8254873651) (lf 108862456250388) (lf 8254873651) (lf 8254873651)) (node (lf 119311441649815) (lf 9076689875064563744782) (lf 119311441649815) (lf 119311441649815)) (node (lf 1056881) (lf 8707809048879858073636) (lf 1056881) (lf 1056881))) (node (node (lf 86441664369572614550765582) (lf 6641602564839673528336) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1548449) (lf 129753177489458) (lf 1548449) (lf 1548449)) (node (lf 6376087639) (lf 129749620244500) (lf 6376087639) (lf 6376087639)) (node (lf 3391835) (lf 909835981346619442) (lf 3391835) (lf 3391835))) (node (node (lf 59926403915789) (lf 7379535384781250838556) (lf 59926403915789) (lf 59926403915789)) (node (lf 6040436811) (lf 7453178237092054122508) (lf 6040436811) (lf 6040436811)) (node (lf 7517085772) (lf 882787994900512790) (lf 7517085772) (lf 7517085772)) (lf 900809545872900120)))) (node (node (node (node (lf 565261) (lf 900809546141335580) (lf 565261) (lf 565261)) (node (lf 516143) (lf 7895981169550786134046) (lf 516143) (lf 516143)) (node (lf 130306155323595) (lf 891789696731234316) (lf 130306155323595) (lf 130306155323595)) (node (lf 8456355886) (lf 7748542320551616135190) (lf 8456355886) (lf 8456355886))) (node (node (lf 82209907429036952849072140) (lf 837765199141748782) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 65424633258007) (lf 88520082333708) (lf 65424633258007) (lf 65424633258007)) (node (lf 120410953375891) (lf 9002704740385986658318) (lf 120410953375891) (lf 120410953375891)) (node (lf 113643749955258445950812216) (lf 8707908122574102265882) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 49481915793435) (lf 954876381639639118) (lf 49481915793435) (lf 49481915793435)) (node (lf 12685107357) (lf 738678859909857306) (lf 12685107357) (lf 12685107357)) (node (lf 5973286937) (lf 945838390622994452) (lf 5973286937) (lf 5973286937)) (node (lf 3440925) (lf 135247849472038) (lf 3440925) (lf 3440925))) (node (node (lf 1351717) (lf 8043483061248158040088) (lf 1351717) (lf 1351717)) (node (lf 1630279) (lf 945866983227408458) (lf 1630279) (lf 1630279)) (node (lf 1777873) (lf 1107996566926999572) (lf 1777873) (lf 1777873)) (node (lf 3506553) (lf 1099008059235991602) (lf 3506553) (lf 3506553)))) (node (node (node (lf 10403045515) (lf 810737553727979550) (lf 10403045515) (lf 10403045515)) (node (lf 7583703085) (lf 7896017198347805163550) (lf 7583703085) (lf 7583703085)) (node (lf 5436465223) (lf 7748515293456293724172) (lf 5436465223) (lf 5436465223)) (node (lf 16846348531) (lf 7748371185964799000602) (lf 16846348531) (lf 16846348531))) (node (node (lf 14161240211) (lf 927840490224205876) (lf 14161240211) (lf 14161240211)) (node (lf 8120639543) (lf 1062926485121409036) (lf 8120639543) (lf 8120639543)) (node (lf 64327135043605) (lf 891790796242862094) (lf 64327135043605) (lf 64327135043605)) (node (lf 17114816747) (lf 891802890870865956) (lf 17114816747) (lf 17114816747))) (node (node (lf 8043492070650799079562) (lf 1117010366271782998) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 4228243487) (lf 90170758316068) (lf 4228243487) (lf 4228243487)) (node (lf 51133398278171) (lf 1107970178647539732) (lf 51133398278171) (lf 51133398278171)) (node (lf 3424565) (lf 1126008766681628710) (lf 3424565) (lf 3424565))) (node (node (lf 1384489) (lf 6346391615862070296604) (lf 1384489) (lf 1384489)) (node (lf 44535120453701) (lf 8707502790911056789516) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638257863) (lf 7231817313704694988822) (lf 15638257863) (lf 15638257863)) (node (lf 774708755769425936) (lf 8707908145663846449220) (lf 774708755769425936) (lf 774708755769425936)))) (node (node (node (lf 112710479126669) (lf 1144003926154002462) (lf 112710479126669) (lf 112710479126669)) (node (lf 3624304691) (lf 8043708244528061857822) (lf 3624304691) (lf 3624304691)) (node (lf 113813011087502) (lf 9003074034455920082956) (lf 113813011087502) (lf 113813011087502)) (node (lf 2023543) (lf 882790193923768346) (lf 2023543) (lf 2023543))) (node (node (lf 47282624069655) (lf 1116992774085738550) (lf 47282624069655) (lf 47282624069655)) (node (lf 16711622809) (lf 909815644944941070) (lf 16711622809) (lf 16711622809)) (node (lf 65427317907539) (lf 7305793436785970806798) (lf 65427317907539) (lf 65427317907539)) (node (lf 2089087) (lf 7748524313849688014884) (lf 2089087) (lf 2089087))) (node (node (lf 846764701413228684) (lf 6862891436130552741904) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 499769) (lf 108856349081633) (lf 499769) (lf 499769)) (node (lf 138003407790235) (lf 111055640772628) (lf 138003407790235) (lf 138003407790235)) (node (lf 3375437) (lf 1108015258624950310) (lf 3375437) (lf 3375437))) (node (node (lf 3959808045) (lf 6420241642551826022428) (lf 3959808045) (lf 3959808045)) (node (lf 14027399365) (lf 1125976880844013580) (lf 14027399365) (lf 14027399365)) (node (lf 132506789159081) (lf 9076536757075279380502) (lf 132506789159081) (lf 132506789159081)) (node (lf 878287699444989976) (lf 9076861044835752968266) (lf 878287699444989976) (lf 878287699444989976)))) (node (node (node (lf 87420906365067) (lf 783720904101576748) (lf 87420906365067) (lf 87420906365067)) (node (lf 134702859460773) (lf 7896044228741662457902) (lf 134702859460773) (lf 134702859460773)) (node (lf 16174948557) (lf 675618011981463566) (lf 16174948557) (lf 16174948557)) (node (lf 140204310421719) (lf 8560181047596826542106) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1253401) (lf 927851487487967304) (lf 1253401) (lf 1253401)) (node (lf 138001394393243) (lf 127554154201108) (lf 138001394393243) (lf 138001394393243)) (node (lf 135804116164759) (lf 8707773007988211138574) (lf 135804116164759) (lf 135804116164759)) (node (lf 3514795) (lf 8707908128071660404772) (lf 3514795) (lf 3514795))) (node (node (lf 105014031999119) (lf 8043555114444149587984) (lf 105014031999119) (lf 105014031999119)) (node (lf 855787295642878112) (lf 945863679390810145) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 6376054863) (lf 891820483057057812) (lf 6376054863) (lf 6376054863)) (node (lf 3408225) (lf 1098987168514752562) (lf 3408225) (lf 3408225))) (node (node (lf 103915460010125) (lf 8043618171436002656284) (lf 103915460010125) (lf 103915460010125)) (node (lf 8634058124478226456770) (lf 9002704739286475030540) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16175177963) (lf 1044917583901769750) (lf 16175177963) (lf 16175177963)) (lf 954870333587488792)))) (node (node (node (node (lf 11342651537) (lf 954870333855924252) (lf 11342651537) (lf 11342651537)) (node (lf 12752126127) (lf 6715398556030482104350) (lf 12752126127) (lf 12752126127)) (node (lf 130305886871693) (lf 1062926485121449996) (lf 130305886871693) (lf 130305886871693)) (node (lf 62129722695729) (lf 9002956946363166375958) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 97316511015053) (lf 927848737299611694) (lf 97316511015053) (lf 97316511015053)) (node (lf 135802102669463) (lf 639588115115261964) (lf 135802102669463) (lf 135802102669463)) (node (lf 8043744303020015894674) (lf 738668407570071566) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 136905775554777) (lf 9224480007033692536858) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 102815008792731) (lf 981897979403911246) (lf 102815008792731) (lf 102815008792731)) (node (lf 1548469) (lf 882794047985975322) (lf 1548469) (lf 1548469)) (node (lf 16711885015) (lf 1107967979624251412) (lf 16711885015) (lf 16711885015)) (node (lf 3359007) (lf 945863679390810150) (lf 3359007) (lf 3359007))) (node (node (lf 3557138469) (lf 6862900447727854010392) (lf 3557138469) (lf 3557138469)) (node (lf 5235081287) (lf 1098993765584617505) (lf 5235081287) (lf 5235081287)) (node (lf 1925351) (lf 1098993765584617492) (lf 1925351) (lf 1925351)) (node (lf 3383707) (lf 7453376426261984362564) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1155085) (lf 900809546275553310) (lf 1155085) (lf 1155085)) (node (lf 11879702701) (lf 7379535385880762466334) (lf 11879702701) (lf 11879702701)) (node (lf 5302214671) (lf 9224254819355742208012) (lf 5302214671) (lf 5302214671)) (node (lf 66528305913909) (lf 9076536759274302636058) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 46731190542357) (lf 1080962877555081268) (lf 46731190542357) (lf 46731190542357)) (node (lf 3825541145) (lf 725162012908371982) (lf 3825541145) (lf 3825541145)) (node (lf 134704738771155) (lf 1062927584633077774) (lf 134704738771155) (lf 134704738771155)) (node (lf 16846119099) (lf 1062939679261081636) (lf 16846119099) (lf 16846119099))) (node (node (lf 8043618172539877081226) (lf 1144034163059310682) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12819325103) (lf 882795697723179044) (lf 12819325103) (lf 12819325103)) (node (lf 52232909905947) (lf 882795691481792532) (lf 52232909905947) (lf 52232909905947)) (node (lf 3391803) (lf 1107996566926999590) (lf 3391803) (lf 3391803))) (node (node (lf 57727649128487) (lf 6862900449926877265948) (lf 57727649128487) (lf 57727649128487)) (node (lf 12101532535098593321030) (lf 693631310173995020) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 66528037642313) (lf 8559982887014198624278) (lf 66528037642313) (lf 66528037642313)) (node (lf 837759150552727568) (lf 7748542346939895201862) (lf 837759150552727568) (lf 837759150552727568)))) (node (node (node (lf 918820095555379338) (lf 819747502097350696) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 31339638579237) (lf 8855419026968287068190) (lf 31339638579237) (lf 31339638579237)) (node (lf 7583965263) (lf 738668406630416398) (lf 7583965263) (lf 7583965263)) (node (lf 69826975031351) (lf 1044919782925025306) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 118207768879251) (lf 927843788759089210) (lf 118207768879251) (lf 118207768879251)) (node (lf 33539064487963) (lf 88521021014036) (lf 33539064487963) (lf 33539064487963)) (node (lf 65426780905495) (lf 8707745986390446866446) (lf 65426780905495) (lf 65426780905495)) (node (lf 115457138711704186634616894) (lf 9076689887159191650340) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 34636696870935) (lf 6862900443329807499280) (lf 34636696870935) (lf 34636696870935)) (node (lf 401441) (lf 115459526115366) (lf 401441) (lf 401441)) (node (lf 137453651968154) (lf 134148203528212) (lf 137453651968154) (lf 137453651968154)) (node (lf 3375445) (lf 1126035154961088550) (lf 3375445) (lf 3375445))) (node (node (lf 1417261) (lf 7600842270470639566876) (lf 1417261) (lf 1417261)) (node (lf 15638077641) (lf 8559964867118130970636) (lf 15638077641) (lf 15638077641)) (node (lf 1080992019110232232) (lf 891795194289373206) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 774708756306296856) (lf 9224480037820018114642) (lf 774708756306296856) (lf 774708756306296856)))) (node (node (node (lf 113811198713999) (lf 900814494413422636) (lf 113811198713999) (lf 113811198713999)) (node (lf 134152768102564) (lf 7896026217641687826484) (lf 134152768102564) (lf 134152768102564)) (node (lf 16174948497) (lf 7453160223793056235534) (lf 16174948497) (lf 16174948497)) (node (lf 135805189939383) (lf 9224263834251578359834) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 10330573028833030774806) (lf 1080973872671359048) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 1126004373065261210) (lf 137449758998548) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 1108004270019068054) (lf 8707809036785230168078) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3440913) (lf 9003074047650059616292) (lf 3440913) (lf 3440913))) (node (node (lf 855771900802187406) (lf 8043618164838932889616) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 1728707) (lf 1062957275004371012) (lf 1728707) (lf 1728707)) (node (lf 6375989279) (lf 1107993268392067092) (lf 6375989279) (lf 6375989279)) (node (lf 3514795) (lf 1044946171204288562) (lf 3514795) (lf 3514795))) (node (node (lf 846773498580074636) (lf 8043699236229295472668) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 8634058124478159274122) (lf 738667308058443788) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175177933) (lf 1125982378402398230) (lf 16175177933) (lf 16175177933)) (lf 1080953530968047640))))) (node (node (node (node (node (lf 1335435) (lf 756694358065217564) (lf 1335435) (lf 1335435)) (node (lf 8707709976289488437388) (lf 9371927859933582409756) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 59929625469003) (lf 8560027917512914272268) (lf 59929625469003) (lf 59929625469003)) (node (lf 8523751503) (lf 8707745990788493377558) (lf 8523751503) (lf 8523751503))) (node (node (lf 783713206245908618) (lf 963864889196724268) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 31339772796951) (lf 8043681238323460374586) (lf 31339772796951) (lf 31339772796951)) (node (lf 5772050515) (lf 693632410490978318) (lf 5772050515) (lf 5772050515)) (node (lf 9372063017957162926262) (lf 9076707896060143026202) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 972878685320454294) (lf 954875282128011340) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 4094124077) (lf 882794047717539862) (lf 4094124077) (lf 4094124077)) (node (lf 5973401673) (lf 693636807732150292) (lf 5973401673) (lf 5973401673)) (node (lf 3408153) (lf 107756703334438) (lf 3408153) (lf 3408153))) (node (node (lf 270361) (lf 6420169582758764707864) (lf 270361) (lf 270361)) (node (lf 5704884293) (lf 909835981346619425) (lf 5704884293) (lf 5704884293)) (node (lf 778273) (lf 1062958370958917652) (lf 778273) (lf 778273)) (node (lf 3482023) (lf 1044950569250865202) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13423018128) (lf 1116982328255512604) (lf 13423018128) (lf 13423018128)) (node (lf 1450033) (lf 7822203200455068467230) (lf 1450033) (lf 1450033)) (node (lf 1062963875027697860) (lf 909804095509250060) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 132506990739632) (lf 9076897045045469675542) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 11879456909) (lf 1080959579020197934) (lf 11879456909) (lf 11879456909)) (node (lf 135252279746710) (lf 725164211797442572) (lf 135252279746710) (lf 135252279746710)) (node (lf 48933972369477) (lf 8560027918612425900046) (lf 48933972369477) (lf 48933972369477)) (node (lf 1121531562716496056) (lf 945846087204519972) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 120409073885339) (lf 981901277938794580) (lf 120409073885339) (lf 120409073885339)) (node (lf 4228341815) (lf 945844442769276954) (lf 4228341815) (lf 4228341815)) (node (lf 16711885001) (lf 882790193923571732) (lf 16711885001) (lf 16711885001)) (node (lf 3522847) (lf 1126007667169984550) (lf 3522847) (lf 3522847))) (node (node (lf 98967322140834) (lf 6715425574329711493144) (lf 98967322140834) (lf 98967322140834)) (node (lf 127008023109831) (lf 6051171644292049518604) (lf 127008023109831) (lf 127008023109831)) (node (lf 1925315) (lf 1126029657402867732) (lf 1925315) (lf 1925315)) (node (lf 3539327) (lf 8707773037675025088580) (lf 3539327) (lf 3539327)))) (node (node (node (lf 5167620109) (lf 954852741804097566) (lf 5167620109) (lf 5167620109)) (node (lf 11879686289) (lf 8043618172535514284062) (lf 11879686289) (lf 11879686289)) (node (lf 114912858300559) (lf 8707773006888699510796) (lf 114912858300559) (lf 114912858300559)) (node (lf 16712114419) (lf 909811792090546202) (lf 16712114419) (lf 16712114419))) (node (node (lf 5704687637) (lf 918834390481076278) (lf 5704687637) (lf 5704687637)) (node (lf 12416639129) (lf 88520215805966) (lf 12416639129) (lf 12416639129)) (node (lf 134154915848402) (lf 891790796242960398) (lf 134154915848402) (lf 134154915848402)) (node (lf 16846332093) (lf 7748515306650433257508) (lf 16846332093) (lf 16846332093))) (node (node (lf 51129237069837) (lf 5829855753602429288464) (lf 51129237069837) (lf 51129237069837)) (node (lf 17114325175) (lf 1044925280483049505) (lf 17114325175) (lf 17114325175)) (node (lf 67626072629275) (lf 1062939679260966932) (lf 67626072629275) (lf 67626072629275)) (node (lf 3506497) (lf 1108000964973576230) (lf 3506497) (lf 3506497))) (node (node (lf 11879653541) (lf 7895918118056491204636) (lf 11879653541) (lf 11879653541)) (node (lf 13490512069) (lf 891789696731086860) (lf 13490512069) (lf 13490512069)) (node (lf 65978214719528) (lf 7231862349700968775702) (lf 65978214719528) (lf 65978214719528)) (node (lf 954852740864573456) (lf 9076743949046417866822) (lf 954852740864573456) (lf 954852740864573456)))) (node (node (node (lf 25840603766799) (lf 954855490918711336) (lf 25840603766799) (lf 25840603766799)) (node (lf 64324987412517) (lf 7600842279266732589100) (lf 64324987412517) (lf 64324987412517)) (node (lf 5436416017) (lf 909805195020632078) (lf 5436416017) (lf 5436416017)) (node (lf 140204444672243) (lf 7748515301152875118618) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 118208171532435) (lf 981891933633462330) (lf 118208171532435) (lf 118208171532435)) (node (lf 34638576115739) (lf 10804936724) (lf 34638576115739) (lf 34638576115739)) (node (lf 135804250415315) (lf 8560181040999756775438) (lf 135804250415315) (lf 135804250415315)) (node (lf 17114775742) (lf 9076707901557701165092) (lf 17114775742) (lf 17114775742))) (node (node (lf 86440483642843358226989070) (lf 8043492064049366286352) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 1564833) (lf 111061479538738) (lf 1564833) (lf 1564833)) (node (lf 6241820749) (lf 111055640870932) (lf 6241820749) (lf 6241820749)) (node (lf 3424599) (lf 1098986069003108402) (lf 3424599) (lf 3424599))) (node (node (lf 7315234853) (lf 8043591149838238384156) (lf 7315234853) (lf 7315234853)) (node (lf 49483258363979) (lf 693631311784656908) (lf 49483258363979) (lf 49483258363979)) (node (lf 16846250187) (lf 1098960780235423766) (lf 16846250187) (lf 16846250187)) (lf 819744752580083736)))) (node (node (node (node (lf 106663500726410) (lf 819744752848519196) (lf 106663500726410) (lf 106663500726410)) (node (lf 401455) (lf 7379472335485979164702) (lf 401455) (lf 401455)) (node (lf 100344827939109294114947084) (lf 9224110704167666089996) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8456634446) (lf 7748524306153106620438) (lf 8456634446) (lf 8456634446))) (node (node (lf 927837191354310794) (lf 1144008874291871788) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 34638307680279) (lf 8855419042361449857082) (lf 34638307680279) (lf 34638307680279)) (node (lf 118211795902611) (lf 7453178238191565750286) (lf 118211795902611) (lf 118211795902611)) (node (lf 66528440295513) (lf 9002956948562189631514) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 50031738724379) (lf 1080976071694614604) (lf 50031738724379) (lf 50031738724379)) (node (lf 4094009373) (lf 1107967979624341526) (lf 4094009373) (lf 4094009373)) (node (lf 8120901717) (lf 882787994900283412) (lf 8120901717) (lf 8120901717)) (node (lf 3522841) (lf 127550328553510) (lf 3522841) (lf 3522841))) (node (node (lf 1319065) (lf 7600761203478323494936) (lf 1319065) (lf 1319065)) (node (lf 112163609419970) (lf 1062958374515998790) (lf 112163609419970) (lf 112163609419970)) (node (lf 729121) (lf 945866977925742612) (lf 729121) (lf 729121)) (node (lf 3424633) (lf 1126015363751493682) (lf 3424633) (lf 3424633)))) (node (node (node (lf 9597722763) (lf 878296495940796446) (lf 9597722763) (lf 9597722763)) (node (lf 7583703087) (lf 6715425577628246376478) (lf 7583703087) (lf 7583703087)) (node (lf 1062963875027648652) (lf 1107962482066341900) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 16577896691) (lf 7231862351899992031258) (lf 16577896691) (lf 16577896691))) (node (node (lf 7674638256168252850316) (lf 837768497676632116) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 3825655861) (lf 88520081686540) (lf 3825655861) (lf 3825655861)) (node (lf 64327135158341) (lf 9224110705267177717774) (lf 64327135158341) (lf 64327135158341)) (node (lf 8255127610) (lf 1107975676205776932) (lf 8255127610) (lf 8255127610))) (node (node (lf 120407194820747) (lf 1144030864524427348) (lf 120407194820747) (lf 120407194820747)) (node (lf 4228309039) (lf 1107974029354909722) (lf 4228309039) (lf 4228309039)) (node (lf 1794139) (lf 1044919782924828692) (lf 1794139) (lf 1794139)) (node (lf 3522857) (lf 1062958370958917670) (lf 3522857) (lf 3522857))) (node (node (lf 3087335463) (lf 7822257240352062128152) (lf 3087335463) (lf 3087335463)) (node (lf 1035945575462789314) (lf 7305550241306580729868) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1597603) (lf 6051225692985136201750) (lf 1597603) (lf 1597603)) (node (lf 734173610343907344) (lf 8707809066472044118084) (lf 734173610343907344) (lf 734173610343907344)))) (node (node (node (lf 112709673787531) (lf 981891931754414110) (lf 112709673787531) (lf 112709673787531)) (node (lf 16174686353) (lf 8043681222930297585694) (lf 16174686353) (lf 16174686353)) (node (lf 936862535504150670) (lf 9076743917160580661260) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 136905641074869) (lf 1098962979258679322) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 47832447000599) (lf 963877534855512118) (lf 47832447000599) (lf 47832447000599)) (node (lf 16711622837) (lf 882794047180668942) (lf 16711622837) (lf 16711622837)) (node (lf 48934106587207) (lf 1098956382189010958) (lf 48934106587207) (lf 48934106587207)) (node (lf 16779215036) (lf 9076680879959936892964) (lf 16779215036) (lf 16779215036))) (node (node (lf 103914386186381) (lf 5829873768000938803216) (lf 103914386186381) (lf 103914386186381)) (node (lf 9371806279240076607646) (lf 107756703236129) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 138003407855819) (lf 3355754516) (lf 138003407855819) (lf 138003407855819)) (node (lf 3457353) (lf 1108013059601661990) (lf 3457353) (lf 3457353))) (node (node (lf 15637815465) (lf 9371657643955939688476) (lf 15637815465) (lf 15637815465)) (node (lf 14564270279) (lf 1062926485121302540) (lf 14564270279) (lf 14564270279)) (node (lf 136904835915945) (lf 8560027923010472411158) (lf 136904835915945) (lf 136904835915945)) (node (lf 1116982327450206224) (lf 9224480031222948347974) (lf 1116982327450206224) (lf 1116982327450206224)))) (node (node (node (lf 25290780835855) (lf 1080956280485314600) (lf 25290780835855) (lf 25290780835855)) (node (lf 93091568025198314593337364) (lf 7600878309163263246382) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16174948559) (lf 1125977980355641358) (lf 16174948559) (lf 16174948559)) (node (lf 140204444672183) (lf 9076680874462378754074) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 963870386017198226) (lf 918844286085726280) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 67623924949019) (lf 111061479538708) (lf 67623924949019) (lf 67623924949019)) (node (lf 135804250415255) (lf 9224263827654508593166) (lf 135804250415255) (lf 135804250415255)) (node (lf 3416479) (lf 9002956954059747770404) (lf 3416479) (lf 3416479))) (node (node (lf 87421577519247) (lf 6862963493724590800912) (lf 87421577519247) (lf 87421577519247)) (node (lf 1515697) (lf 135247849472033) (lf 1515697) (lf 1515697)) (node (lf 6376087631) (lf 134148203626516) (lf 6376087631) (lf 6376087631)) (node (lf 3440987) (lf 945864778902454322) (lf 3440987) (lf 3440987))) (node (node (lf 97318390243469) (lf 7527109337371195686940) (lf 97318390243469) (lf 97318390243469)) (node (lf 120410416455883) (lf 7748326142271943819276) (lf 120410416455883) (lf 120410416455883)) (node (lf 7517085740) (lf 891795194289471510) (lf 7517085740) (lf 7517085740)) (lf 918823944382414872)))) (node (node (node (node (lf 303125) (lf 918823944650850332) (lf 303125) (lf 303125)) (node (lf 385039) (lf 8043555122140730982430) (lf 385039) (lf 385039)) (node (lf 114912724082829) (lf 909804095509151756) (lf 114912724082829) (lf 114912724082829)) (node (lf 1974385) (lf 9076707893861119770646) (lf 1974385) (lf 1974385))) (node (node (lf 10035389090458612408334) (lf 900815593925050414) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 65425170161703) (lf 10805583892) (lf 65425170161703) (lf 65425170161703)) (node (lf 133605092909203) (lf 9076491716680959082510) (lf 133605092909203) (lf 133605092909203)) (node (lf 113643749955258445145505848) (lf 9003056027753991962650) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 49481915809819) (lf 954876383787122766) (lf 49481915809819) (lf 49481915809819)) (node (lf 1548475) (lf 738675009941438490) (lf 1548475) (lf 1548475)) (node (lf 8120901657) (lf 1044917583901540372) (lf 8120901657) (lf 8120901657)) (node (lf 3473693) (lf 137447141163046) (lf 3473693) (lf 3473693))) (node (node (lf 29140078370853) (lf 6346391613663047041048) (lf 29140078370853) (lf 29140078370853)) (node (lf 47834058006599) (lf 1062960573539254346) (lf 47834058006599) (lf 47834058006599)) (node (lf 1777825) (lf 1126010965704917012) (lf 1777825) (lf 1777825)) (node (lf 3539321) (lf 1126029657402867762) (lf 3539321) (lf 3539321)))) (node (node (node (lf 13624270987) (lf 819744752982736926) (lf 13624270987) (lf 13624270987)) (node (lf 3288670225) (lf 8043591150937750011934) (lf 3288670225) (lf 3288670225)) (node (lf 5302214727) (lf 8560172032700990390284) (lf 5302214727) (lf 5302214727)) (node (lf 16577880275) (lf 8560027925209495666714) (lf 16577880275) (lf 16577880275))) (node (node (lf 115459056910483) (lf 954862087988478004) (lf 115459056910483) (lf 115459056910483)) (node (lf 3825639465) (lf 1098966829160628236) (lf 3825639465) (lf 3825639465)) (node (lf 102762974726248130400632852) (lf 909805195020779534) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17114816731) (lf 909817289648783396) (lf 17114816731) (lf 17114816731))) (node (node (lf 8043618172539944263826) (lf 1144031964036055126) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 8523341871) (lf 90168610832420) (lf 8523341871) (lf 8523341871)) (node (lf 51133398212635) (lf 1125984577425457172) (lf 51133398212635) (lf 51133398212635)) (node (lf 3359031) (lf 945866977925742630) (lf 3359031) (lf 3359031))) (node (node (lf 26940786663461) (lf 6420178592157042720796) (lf 26940786663461) (lf 26940786663461)) (node (lf 57729259987013) (lf 9002650696090946486284) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577781959) (lf 7305604289999667413014) (lf 16577781959) (lf 16577781959)) (node (lf 783715955024183312) (lf 9076843027138708570180) (lf 783715955024183312) (lf 783715955024183312)))) (node (node (node (lf 112711552868493) (lf 774711505823563816) (lf 112711552868493) (lf 112711552868493)) (node (lf 3892740147) (lf 8855364983772758523934) (lf 3892740147) (lf 3892740147)) (node (lf 1712209) (lf 9076861010750892507148) (lf 1712209) (lf 1712209)) (node (lf 69827109511255) (lf 891797393312727066) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 47282624118807) (lf 1144014371850010678) (lf 47282624118807) (lf 47282624118807)) (node (lf 9150418326558640242840) (lf 945844441963970574) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 65426781003847) (lf 7453367389375915655182) (lf 65426781003847) (lf 65426781003847)) (node (lf 8523833463) (lf 8560181053094384680996) (lf 8523833463) (lf 8523833463))) (node (node (lf 103364831715468) (lf 8043483056850111528976) (lf 103364831715468) (lf 103364831715468)) (node (lf 499761) (lf 108862456250406) (lf 499761) (lf 499761)) (node (lf 137453652033738) (lf 115454224154644) (lf 137453652033738) (lf 137453652033738)) (node (lf 3391821) (lf 1126029657402867750) (lf 3391821) (lf 3391821))) (node (node (lf 376876) (lf 6862963500321660567580) (lf 376876) (lf 376876)) (node (lf 128107668906181) (lf 6051207673089068548108) (lf 128107668906181) (lf 128107668906181)) (node (lf 136904835670185) (lf 9224110709665224228886) (lf 136904835670185) (lf 136904835670185)) (node (lf 734173610880778264) (lf 9224471026222716846154) (lf 734173610880778264) (lf 734173610880778264)))) (node (node (node (lf 113809185431691) (lf 810742501865848876) (lf 113809185431691) (lf 113809185431691)) (node (lf 103366442524836) (lf 8043618181331607306286) (lf 103366442524836) (lf 103366442524836)) (node (lf 14027432081) (lf 675618012786769934) (lf 14027432081) (lf 14027432081)) (node (lf 140204310323415) (lf 8707755000186771390490) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 10330428900450345598996) (lf 954873083104755784) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 138001528610971) (lf 129753177489428) (lf 138001528610971) (lf 138001528610971)) (node (lf 135804116066455) (lf 9076707889463073259534) (lf 135804116066455) (lf 135804116066455)) (node (lf 3547567) (lf 9003056033251550101540) (lf 3547567) (lf 3547567))) (node (node (lf 7010483411371519295630) (lf 8855220860888101011472) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1614019) (lf 945863684692525124) (lf 1614019) (lf 1614019)) (node (lf 8523604055) (lf 909834881834975252) (lf 8523604055) (lf 8523604055)) (node (lf 3440993) (lf 1107994367903711282) (lf 3440993) (lf 3440993))) (node (node (lf 130304812884133) (lf 8855274910680699322396) (lf 130304812884133) (lf 130304812884133)) (node (lf 8043708269824413548682) (lf 9076491715581447454732) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 132507057873069) (lf 1062931982679687190) (lf 132507057873069) (lf 132507057873069)) (lf 963859940656201752)))) (node (node (node (node (lf 13490135185) (lf 963859940924637212) (lf 13490135185) (lf 13490135185)) (node (lf 11812593806) (lf 6862972508620426952734) (lf 11812593806) (lf 11812593806)) (node (lf 130306155323589) (lf 1098955282677284876) (lf 130306155323589) (lf 130306155323589)) (node (lf 111225898279994892218925104) (lf 9076743922658138800150) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 114908697059469) (lf 954858789453594670) (lf 114908697059469) (lf 114908697059469)) (node (lf 135802505322647) (lf 639588121557712908) (lf 135802505322647) (lf 135802505322647)) (node (lf 8929188018558074372242) (lf 7231862345302922264590) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 136905775456473) (lf 90163309232164) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 120407194837147) (lf 1080977171206242382) (lf 120407194837147) (lf 120407194837147)) (node (lf 12684992669) (lf 891797393312587802) (lf 12684992669) (lf 12684992669)) (node (lf 14564384921) (lf 1125982378402168852) (lf 14564384921) (lf 14564384921)) (node (lf 3408159) (lf 1044942872669356070) (lf 3408159) (lf 3408159))) (node (node (lf 28590255439909) (lf 7822131139562495524888) (lf 28590255439909) (lf 28590255439909)) (node (lf 5771952199) (lf 1098993768604794962) (lf 5771952199) (lf 5771952199)) (node (lf 1990887) (lf 1099005860212703252) (lf 1990887) (lf 1990887)) (node (lf 3408255) (lf 7748524331441874059332) (lf 3408255) (lf 3408255)))) (node (node (node (lf 3020038157) (lf 900827138461597726) (lf 3020038157) (lf 3020038157)) (node (lf 11879702697) (lf 7527109338470707314718) (lf 11879702697) (lf 11879702697)) (node (lf 6375989319) (lf 7453376395475658784780) (lf 6375989319) (lf 6375989319)) (node (lf 8054022228) (lf 9224110711864247484442) (lf 8054022228) (lf 8054022228))) (node (node (lf 3556974613) (lf 1116991674574110772) (lf 3556974613) (lf 3556974613)) (node (lf 8120639529) (lf 725164211931660302) (lf 8120639529) (lf 8120639529)) (node (lf 134704470319301) (lf 1098956382188912654) (lf 134704470319301) (lf 134704470319301)) (node (lf 140204578791643) (lf 1107975676205875236) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 15944730714125) (lf 1117024659922944112) (lf 15944730714125) (lf 15944730714125)) (node (lf 12819325087) (lf 882795695575695396) (lf 12819325087) (lf 12819325087)) (node (lf 52232909840411) (lf 891802890870751252) (lf 52232909840411) (lf 52232909840411)) (node (lf 3375425) (lf 1126010965704917030) (lf 3375425) (lf 3375425))) (node (node (lf 57728185999399) (lf 7379409283991684235292) (lf 57728185999399) (lf 57728185999399)) (node (lf 12101532535098593321028) (lf 738667307118788620) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 66528037642281) (lf 9076491721079005593622) (lf 66528037642281) (lf 66528037642281)) (node (lf 900809545336029200) (lf 8560199086184591867974) (lf 900809545336029200) (lf 900809545336029200)))) (node (node (node (lf 918828891648401546) (lf 837761900606865448) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 31339638579221) (lf 9150566932148176764958) (lf 31339638579221) (lf 31339638579221)) (node (lf 5436465169) (lf 78067875872782) (lf 5436465169) (lf 5436465169)) (node (lf 69277286588502) (lf 1062934181702942746) (lf 69277286588502) (lf 69277286588502))) (node (node (lf 100615985504407) (lf 954865386523361338) (lf 100615985504407) (lf 100615985504407)) (node (lf 4094124059) (lf 90162369667092) (lf 4094124059) (lf 4094124059)) (node (lf 103367511432038939215151126) (lf 9076680867865308987406) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140204578889919) (lf 9224263839749136498724) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 52228882915351) (lf 7379409277394614468624) (lf 52228882915351) (lf 52228882915351)) (node (lf 96718788214909369626001440) (lf 134151224066086) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1126020317460381850) (lf 135247849373716) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3391829) (lf 891820483057057842) (lf 3391829) (lf 3391829))) (node (node (lf 3288703013) (lf 8043564128240474112028) (lf 3288703013) (lf 3288703013)) (node (lf 15638143177) (lf 8707538819708075819020) (lf 15638143177) (lf 15638143177)) (node (lf 1117020816129196200) (lf 909809593067290646) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 878296495538143256) (lf 9076861061328427384936) (lf 878296495538143256) (lf 878296495538143256)))) (node (node (node (lf 96217938911371) (lf 918828892922937388) (lf 96217938911371) (lf 96217938911371)) (node (lf 134153036538020) (lf 7822257255745224917044) (lf 134153036538020) (lf 134153036538020)) (node (lf 8855378520966094717072) (lf 7748308128972945932302) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 9372063017957968363734) (lf 7748542322750639390746) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 10330573028833030774804) (lf 1117002669690388552) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 137451571470490) (lf 725164212468531222) (lf 137451571470490) (lf 137451571470490)) (node (lf 1108004270018969750) (lf 9002956941965119864846) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3457297) (lf 9076861023945032040484) (lf 3457297) (lf 3457297))) (node (node (lf 855771900802154638) (lf 8043708236831480463376) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 1613893) (lf 1098986069003108385) (lf 1613893) (lf 1613893)) (node (lf 8523603999) (lf 1126007667169984532) (lf 8523603999) (lf 8523603999)) (node (lf 3539297) (lf 1062960569982206002) (lf 3539297) (lf 3539297))) (node (node (lf 1062952877965025444) (lf 8043735265026314502172) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1679437) (lf 7231862344203410636812) (lf 1679437) (lf 1679437)) (node (lf 16175177901) (lf 7305793441184017317910) (lf 16175177901) (lf 16175177901)) (lf 1116982327987077144))))) (node (node (node (node (node (lf 1597579) (lf 774708756574732316) (lf 1597579) (lf 1597579)) (node (lf 1433647) (lf 6862945487022662680606) (lf 1433647) (lf 1433647)) (node (lf 59928551710733) (lf 8707601870102859120652) (lf 59928551710733) (lf 59928551710733)) (node (lf 8523751471) (lf 9002893895968383074326) (lf 8523751471) (lf 8523751471))) (node (node (lf 927828394321764490) (lf 981879287706239020) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 65424767508519) (lf 8043699252721969889338) (lf 65424767508519) (lf 65424767508519)) (node (lf 6040485971) (lf 693632411296284686) (lf 6040485971) (lf 6040485971)) (node (lf 9372058511608756486326) (lf 9224281848650087874586) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1269787) (lf 954875284275494988) (lf 1269787) (lf 1269787)) (node (lf 4094124061) (lf 909815645481811990) (lf 4094124061) (lf 4094124061)) (node (lf 8120901719) (lf 738672804676943892) (lf 8120901719) (lf 8120901719)) (node (lf 3424537) (lf 108856349179942) (lf 3424537) (lf 3424537))) (node (node (lf 270353) (lf 6862891440528599253016) (lf 270353) (lf 270353)) (node (lf 46184589230149) (lf 909835987185123398) (lf 46184589230149) (lf 46184589230149)) (node (lf 761945) (lf 1098987168514752532) (lf 761945) (lf 761945)) (node (lf 3506545) (lf 1062964968028782642) (lf 3506545) (lf 3506545)))) (node (node (node (lf 13423149200) (lf 1144003926019784732) (lf 13423149200) (lf 13423149200)) (node (lf 3288719405) (lf 8043564129339985739806) (lf 3288719405) (lf 3288719405)) (node (lf 936861435992506508) (lf 945832893065084940) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 132506990543024) (lf 9224480004834669281302) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 14026940557) (lf 1116988376039227438) (lf 14026940557) (lf 14026940557)) (node (lf 1107989974287310998) (lf 738667307118895116) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 48933972369429) (lf 8707601871202370748430) (lf 48933972369429) (lf 48933972369429)) (node (lf 1121530463204868280) (lf 1044925280483065892) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 102815008776339) (lf 1080980469741125716) (lf 102815008776339) (lf 102815008776339)) (node (lf 4228341807) (lf 1044923634571608090) (lf 4228341807) (lf 4228341807)) (node (lf 14564270233) (lf 891797393312530452) (lf 14564270233) (lf 14564270233)) (node (lf 3424553) (lf 909835981346619430) (lf 3424553) (lf 3424553))) (node (node (lf 98967590576290) (lf 6862999526919656341528) (lf 98967590576290) (lf 98967590576290)) (node (lf 8486466157489772093634) (lf 639588115450806284) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1925283) (lf 1108019656671526932) (lf 1925283) (lf 1925283)) (node (lf 734170311808974864) (lf 9076707919149887209540) (lf 734170311808974864) (lf 734170311808974864)))) (node (node (node (lf 42334217805837) (lf 963859941058854942) (lf 42334217805837) (lf 42334217805837)) (node (lf 16174686381) (lf 8855274911780210950174) (lf 16174686381) (lf 16174686381)) (node (lf 114912858267791) (lf 9076707888363561631756) (lf 114912858267791) (lf 114912858267791)) (node (lf 16443662549) (lf 945840589646381082) (lf 16443662549) (lf 16443662549))) (node (node (lf 1237015) (lf 927841589735833654) (lf 1237015) (lf 1237015)) (node (lf 16711622839) (lf 78073982926862) (lf 16711622839) (lf 16711622839)) (node (lf 134154714497220) (lf 909805195020877838) (lf 134154714497220) (lf 134154714497220)) (node (lf 16846266557) (lf 8560172045895129923620) (lf 16846266557) (lf 16846266557))) (node (node (lf 85837127663781805736280084) (lf 6346364587667236257808) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12819226783) (lf 1062939679260966945) (lf 12819226783) (lf 12819226783)) (node (lf 104576584825608357357961290) (lf 1098968476816801812) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3522881) (lf 1126015363751493670) (lf 3522881) (lf 3522881))) (node (node (lf 12416524453) (lf 8043492070646436053020) (lf 12416524453) (lf 12416524453)) (node (lf 128107132035271) (lf 909804095509004300) (lf 128107132035271) (lf 128107132035271)) (node (lf 61579698176040) (lf 7305649325995941199894) (lf 61579698176040) (lf 61579698176040)) (node (lf 963859940119330832) (lf 8707908146763358076998) (lf 963859940119330832) (lf 963859940119330832)))) (node (node (node (lf 43432789811215) (lf 954870334661230632) (lf 43432789811215) (lf 43432789811215)) (node (lf 64324987412501) (lf 8855220876281263800364) (lf 64324987412501) (lf 64324987412501)) (node (lf 7583965201) (lf 945833992576466958) (lf 7583965201) (lf 7583965201)) (node (lf 136905775538359) (lf 8560172040397571784730) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 118209782210711) (lf 1080966176089964602) (lf 118209782210711) (lf 118209782210711)) (node (lf 4228341787) (lf 107756703195156) (lf 4228341787) (lf 4228341787)) (node (lf 119311441748119) (lf 8707754993589701623822) (lf 119311441748119) (lf 119311441748119)) (node (lf 1056895) (lf 9224281854147646013476) (lf 1056895) (lf 1056895))) (node (node (lf 86441664369572614550798358) (lf 8855148803294062952464) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1548473) (lf 115459526115378) (lf 1548473) (lf 1548473)) (node (lf 6241820701) (lf 115454224252948) (lf 6241820701) (lf 6241820701)) (node (lf 3539287) (lf 1107993268392067122) (lf 3539287) (lf 3539287))) (node (node (lf 7315365933) (lf 6863008536317934354460) (lf 7315365933) (lf 7315365933)) (node (lf 5235114059) (lf 7231817308207136849932) (lf 5235114059) (lf 5235114059)) (node (lf 1941613) (lf 1107967979624382486) (lf 1941613) (lf 1941613)) (lf 837759151089598488)))) (node (node (node (node (lf 172045) (lf 837759151358033948) (lf 172045) (lf 172045)) (node (lf 3154436111) (lf 7527046288075924013086) (lf 3154436111) (lf 3154436111)) (node (lf 100344827939109294114897932) (lf 76969169698828) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 8456634414) (lf 8560181045397803286550) (lf 8456634414) (lf 8456634414))) (node (node (lf 1187857) (lf 810743601377476654) (lf 1187857) (lf 1187857)) (node (lf 30239992635415) (lf 9150566947541339553850) (lf 30239992635415) (lf 30239992635415)) (node (lf 120410819158163) (lf 7748326143371455447054) (lf 120410819158163) (lf 120410819158163)) (node (lf 66528440295481) (lf 9076743924857162055706) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 50031738740763) (lf 1117004868713644108) (lf 50031738740763) (lf 50031738740763)) (node (lf 12685107381) (lf 1107974029086474262) (lf 12685107381) (lf 12685107381)) (node (lf 5973385241) (lf 891795194289242132) (lf 5973385241) (lf 5973385241)) (node (lf 3375389) (lf 129749620244518) (lf 3375389) (lf 3375389))) (node (node (lf 1319057) (lf 7822122132363240767512) (lf 1319057) (lf 1319057)) (node (lf 116561655931074) (lf 1098987171535028294) (lf 116561655931074) (lf 116561655931074)) (node (lf 663585) (lf 1062960569982205972) (lf 663585) (lf 663585)) (node (lf 3449251) (lf 1099005860212703282) (lf 3449251) (lf 3449251)))) (node (node (node (lf 10403029131) (lf 783715955963707422) (lf 10403029131) (lf 10403029131)) (node (lf 3288703017) (lf 6862999530218191224862) (lf 3288703017) (lf 3288703017)) (node (lf 1695823) (lf 1125976880844259340) (lf 1695823) (lf 1695823)) (node (lf 16846332147) (lf 7305649328194964455450) (lf 16846332147) (lf 16846332147))) (node (node (lf 10403111059) (lf 900818892459933748) (lf 10403111059) (lf 10403111059)) (node (lf 3825655849) (lf 882794047046451212) (lf 3825655849) (lf 3825655849)) (node (lf 46734814781461) (lf 78068681326606) (lf 46734814781461) (lf 46734814781461)) (node (lf 69277487677498) (lf 1125990074983694372) (lf 69277487677498) (lf 69277487677498))) (node (node (lf 120409073901723) (lf 981902377450422358) (lf 120409073901723) (lf 120409073901723)) (node (lf 4228309023) (lf 1125988427864424474) (lf 4228309023) (lf 4228309023)) (node (lf 51133398278219) (lf 1062934181702746132) (lf 51133398278219) (lf 51133398278219)) (node (lf 3375413) (lf 1098987168514752550) (lf 3375413) (lf 3375413))) (node (node (lf 3624206375) (lf 8043618169236979400728) (lf 3624206375) (lf 3624206375)) (node (lf 1035945575865442498) (lf 7748272099076415275020) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1089999768120737954) (lf 693636808537489430) (lf 1089999768120737954) (lf 1089999768120737954)) (node (lf 878288798419763216) (lf 9076743947946906239044) (lf 878288798419763216) (lf 878288798419763216)))) (node (node (node (lf 112711552835723) (lf 1080953531370700830) (lf 112711552835723) (lf 112711552835723)) (node (lf 8855234388183685070992) (lf 8043699237328807100446) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 114363102478478) (lf 8707908114877520871436) (lf 114363102478478) (lf 114363102478478)) (node (lf 16443416757) (lf 1107970178647638042) (lf 16443416757) (lf 16443416757))) (node (node (lf 47832447049751) (lf 981884785264377910) (lf 47832447049751) (lf 47832447049751)) (node (lf 12416524441) (lf 891790796242821134) (lf 12416524441) (lf 12416524441)) (node (lf 65426915254355) (lf 1107963581577969678) (lf 65426915254355) (lf 65426915254355)) (node (lf 16779149500) (lf 9224254832549881741348) (lf 16779149500) (lf 16779149500))) (node (node (lf 87971467575436) (lf 6346382602065745772560) (lf 87971467575436) (lf 87971467575436)) (node (lf 516157) (lf 107762944606246) (lf 516157) (lf 516157)) (node (lf 120410684874907) (lf 107756703236116) (lf 120410684874907) (lf 120410684874907)) (node (lf 3490121) (lf 1126027458379579430) (lf 3490121) (lf 3490121))) (node (node (lf 15637881001) (lf 6862945485923151052828) (lf 15637881001) (lf 15637881001)) (node (lf 15638012103) (lf 1098955282677137420) (lf 15638012103) (lf 15638012103)) (node (lf 136905372803273) (lf 8707601875600417259542) (lf 136905372803273) (lf 136905372803273)) (node (lf 1144003925214478352) (lf 8707908148962381332554) (lf 1144003925214478352) (lf 1144003925214478352)))) (node (node (node (lf 42884040622095) (lf 1116985077504344104) (lf 42884040622095) (lf 42884040622095)) (node (lf 93091568025198314593222676) (lf 8855256906177794457646) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14027448465) (lf 5682272792713718054926) (lf 14027448465) (lf 14027448465)) (node (lf 136905775440055) (lf 9224254827052323602458) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 963870386419859607) (lf 918844288233209928) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 8254873627) (lf 115454224113684) (lf 8254873627) (lf 8254873627)) (node (lf 135804116164807) (lf 7748542316153569624078) (lf 135804116164807) (lf 135804116164807)) (node (lf 3449251) (lf 9076743930354720194596) (lf 3449251) (lf 3449251))) (node (node (lf 105014032031895) (lf 7527046280379342618640) (lf 105014032031895) (lf 105014032031895)) (node (lf 1515681) (lf 891820483057057825) (lf 1515681) (lf 1515681)) (node (lf 8523604059) (lf 135247849472020) (lf 8523604059) (lf 8523604059)) (node (lf 3539291) (lf 1044943972181000242) (lf 3539291) (lf 3539291))) (node (node (lf 130304007577765) (lf 7822257242551085383708) (lf 130304007577765) (lf 130304007577765)) (node (lf 113813212455051) (lf 8559982881516640485388) (lf 113813212455051) (lf 113813212455051)) (node (lf 61579966644268) (lf 909809593067388950) (lf 61579966644268) (lf 61579966644268)) (lf 927831143637172248)))) (node (node (node (node (lf 565269) (lf 927831143905607708) (lf 565269) (lf 565269)) (node (lf 3154436111) (lf 8855211861385427648542) (lf 3154436111) (lf 3154436111)) (node (lf 130305886871749) (lf 945832893064986636) (lf 130305886871749) (lf 130305886871749)) (node (lf 7584194665) (lf 9224281846451064619030) (lf 7584194665) (lf 7584194665))) (node (node (lf 10035389090458612408332) (lf 918829992434565166) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 65424633159703) (lf 134151224172660) (lf 65424633159703) (lf 65424633159703)) (node (lf 133605361344659) (lf 9224065669270903930894) (lf 133605361344659) (lf 133605361344659)) (node (lf 113643749955257345633878072) (lf 9224416956638909235226) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 87421711769747) (lf 963883580894396494) (lf 87421711769747) (lf 87421711769747)) (node (lf 12685058221) (lf 88521021112346) (lf 12685058221) (lf 12685058221)) (node (lf 14564384981) (lf 1062931982679457812) (lf 14564384981) (lf 14564384981)) (node (lf 3490077) (lf 891820483057057830) (lf 3490077) (lf 3490077))) (node (node (lf 3020234789) (lf 6420178589958019465240) (lf 3020234789) (lf 3020234789)) (node (lf 47284235075655) (lf 1098989370558283850) (lf 47284235075655) (lf 47284235075655)) (node (lf 1712289) (lf 1044950569250865172) (lf 1712289) (lf 1712289)) (node (lf 3416479) (lf 1108019656671526962) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13624369291) (lf 837759151492251678) (lf 13624369291) (lf 13624369291)) (node (lf 7583703081) (lf 6863008537417445982238) (lf 7583703081) (lf 7583703081)) (node (lf 43435743043599) (lf 8707745985290935238668) (lf 43435743043599) (lf 43435743043599)) (node (lf 16846315731) (lf 8707601877799440515098) (lf 16846315731) (lf 16846315731))) (node (node (lf 1946361877) (lf 963869287243235380) (lf 1946361877) (lf 1946361877)) (node (lf 3825639449) (lf 1125988426924900364) (lf 3825639449) (lf 3825639449)) (node (lf 102762974726248130400518164) (lf 945833992576614414) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 17114816699) (lf 945846087204618276) (lf 17114816699) (lf 17114816699))) (node (node (lf 8043618172539944263818) (lf 1080983768276009050) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 8523341855) (lf 90170758414372) (lf 8523341855) (lf 8523341855)) (node (lf 67626206978075) (lf 90162503909396) (lf 67626206978075) (lf 67626206978075)) (node (lf 3424567) (lf 1062960569982205990) (lf 3424567) (lf 3424567))) (node (node (lf 31338833174565) (lf 6641539521041959993372) (lf 31338833174565) (lf 31338833174565)) (node (lf 57729796874311) (lf 9076437672385918910476) (lf 57729796874311) (lf 57729796874311)) (node (lf 135255501365446) (lf 7453178242589612261398) (lf 135255501365446) (lf 135255501365446)) (node (lf 810737552788455440) (lf 9076861041537218084932) (lf 810737552788455440) (lf 810737552788455440)))) (node (node (node (lf 112711552966797) (lf 783718705078321192) (lf 112711552966797) (lf 112711552966797)) (node (lf 3892756531) (lf 8043735266125826129950) (lf 3892756531) (lf 3892756531)) (node (lf 5436465229) (lf 675618010907705358) (lf 5436465229) (lf 5436465229)) (node (lf 69827109511223) (lf 909811792090644506) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 87421443301523) (lf 900822190994817082) (lf 87421443301523) (lf 87421443301523)) (node (lf 1531963) (lf 1098956383061966862) (lf 1531963) (lf 1531963)) (node (lf 47834326425623) (lf 7748515294555805351950) (lf 47834326425623) (lf 47834326425623)) (node (lf 69827243728991) (lf 8707755005684329529380) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 1302559) (lf 6346391609265000529936) (lf 1302559) (lf 1302559)) (node (lf 466977) (lf 108860308766758) (lf 466977) (lf 466977)) (node (lf 120410617757850) (lf 127550328455188) (lf 120410617757850) (lf 120410617757850)) (node (lf 3457357) (lf 1108019656671526950) (lf 3457357) (lf 3457357))) (node (node (lf 475180) (lf 8043555121041219354652) (lf 475180) (lf 475180)) (node (lf 14564270277) (lf 675616912469835788) (lf 14564270277) (lf 14564270277)) (node (lf 1117024664621465800) (lf 82466727837718) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 878288798956634136) (lf 9224416987425234813010) (lf 878288798956634136) (lf 878288798956634136)))) (node (node (node (lf 96217938927759) (lf 819749701120606252) (lf 96217938927759) (lf 96217938927759)) (node (lf 1098981675520925860) (lf 8043708253324154880046) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 16174948553) (lf 7231799294908138962958) (lf 16174948553) (lf 16174948553)) (node (lf 140204310323383) (lf 9002902905366661087258) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 10330573015638421454868) (lf 963880282359513160) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 104466222637210) (lf 134148203487252) (lf 104466222637210) (lf 104466222637210)) (node (lf 1108004270019068102) (lf 9224281842053018107918) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3375377) (lf 9076843009546522525732) (lf 3375377) (lf 3375377))) (node (node (lf 720663361889681550) (lf 6862999522521609830416) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 1630403) (lf 1044942876494856260) (lf 1630403) (lf 1630403)) (node (lf 6376054815) (lf 945863679390810132) (lf 6376054815) (lf 6376054815)) (node (lf 3473761) (lf 1126008766681628722) (lf 3473761) (lf 3473761))) (node (node (lf 130303739076749) (lf 9150422815860589019164) (lf 130303739076749) (lf 130303739076749)) (node (lf 8634004080183119200394) (lf 9224065668171392303116) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15906726093) (lf 1098960780235522070) (lf 15906726093) (lf 15906726093)) (lf 963877532842246168)))) (node (node (node (node (lf 13490266257) (lf 981874339434151964) (lf 13490266257) (lf 13490266257)) (node (lf 104465417232526) (lf 7379481342685233922078) (lf 104465417232526) (lf 104465417232526)) (node (lf 114912724033677) (lf 1107962482066243596) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507057856721) (lf 9224317875248083648534) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 11879456911) (lf 954870335063883822) (lf 11879456911) (lf 11879456911)) (node (lf 104465954168982) (lf 88520081440780) (lf 104465954168982) (lf 104465954168982)) (node (lf 8929206032956583854226) (lf 7305649321597894688782) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 136905641238745) (lf 882795691481808932) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 102814874558611) (lf 1117005968225271886) (lf 102814874558611) (lf 102814874558611)) (node (lf 1548461) (lf 891801247240732698) (lf 1548461) (lf 1548461)) (node (lf 14564368585) (lf 738675003700232212) (lf 14564368585) (lf 14564368585)) (node (lf 3440927) (lf 1062957271447273510) (lf 3440927) (lf 3440927))) (node (node (lf 99517413531813) (lf 8043492068447412797464) (lf 99517413531813) (lf 99517413531813)) (node (lf 5772001351) (lf 1126015366369067090) (lf 5772001351) (lf 5772001351)) (node (lf 1892547) (lf 1108013059601661972) (lf 1892547) (lf 1892547)) (node (lf 3441023) (lf 9076689904751377694788) (lf 3441023) (lf 3441023)))) (node (node (node (lf 24740957921293) (lf 918823944785068062) (lf 24740957921293) (lf 24740957921293)) (node (lf 11879702673) (lf 7600896314765679738910) (lf 11879702673) (lf 11879702673)) (node (lf 5302181903) (lf 8707754992490189996044) (lf 5302181903) (lf 5302181903)) (node (lf 8054022196) (lf 84665751093274) (lf 8054022196) (lf 8054022196))) (node (node (lf 46732801155093) (lf 1144013272338382900) (lf 46732801155093) (lf 46732801155093)) (node (lf 8120639513) (lf 693632416597884942) (lf 8120639513) (lf 8120639513)) (node (lf 134704738771141) (lf 1107963581577871374) (lf 134704738771141) (lf 134704738771141)) (node (lf 140204578660539) (lf 1125990074983792676) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 33537051025429) (lf 1144046257687216240) (lf 33537051025429) (lf 33537051025429)) (node (lf 17114325179) (lf 891802890870751265) (lf 17114325179) (lf 17114325179)) (node (lf 67626072694859) (lf 909817289648668692) (lf 67626072694859) (lf 67626072694859)) (node (lf 3408193) (lf 1044950569250865190) (lf 3408193) (lf 3408193))) (node (node (lf 10920724719606218145828) (lf 7526983236581629083676) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 114912455614661) (lf 76968364245004) (lf 114912455614661) (lf 114912455614661)) (node (lf 62129453998121) (lf 9224065673668950442006) (lf 62129453998121) (lf 62129453998121)) (node (lf 918823943845543952) (lf 8707773038774536716358) (lf 918823943845543952) (lf 918823943845543952)))) (node (node (node (lf 918828892453707914) (lf 900812295390167080) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 33538661834789) (lf 9371927861033094037534) (lf 33538661834789) (lf 33538661834789)) (node (lf 5436448841) (lf 78068681179150) (lf 5436448841) (lf 5436448841)) (node (lf 69277286588470) (lf 1098962979258777626) (lf 69277286588470) (lf 69277286588470))) (node (node (lf 118208171548823) (lf 954870335869190202) (lf 118208171548823) (lf 118208171548823)) (node (lf 8254890043) (lf 90170758299668) (lf 8254890043) (lf 8254890043)) (node (lf 103367511432038939215052822) (lf 9224254820455253835790) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 17114808566) (lf 7748542328248197529636) (lf 17114808566) (lf 17114808566))) (node (node (lf 34636696870927) (lf 7526983229984559317008) (lf 34636696870927) (lf 34636696870927)) (node (lf 1564861) (lf 107756703334433) (lf 1564861) (lf 1564861)) (node (lf 6241869909) (lf 137447141064724) (lf 6241869909) (lf 6241869909)) (node (lf 3424597) (lf 909834881834975282) (lf 3424597) (lf 3424597))) (node (node (lf 7315267629) (lf 9150368772665060474908) (lf 7315267629) (lf 7315267629)) (node (lf 8560262142083443769540) (lf 9076473701182937939980) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1117024664621220008) (lf 945838390623125526) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 783715955561054232))) (node (node (node (lf 113810124955787) (lf 927836092177694764) (lf 113810124955787) (lf 113810124955787)) (node (lf 1098981675520925860) (lf 8043618184630142189620) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 1728595) (lf 9076473702282449567758) (lf 1728595) (lf 1728595)) (node (lf 9372063017957968363702) (lf 8560199061995336056858) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 12416393367) (lf 1144024267454660680) (lf 12416393367) (lf 12416393367)) (node (lf 137451705688218) (lf 88520752676886) (lf 137451705688218) (lf 137451705688218)) (node (lf 1108003719927611542) (lf 9076743918260092289038) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3490065) (lf 9224434976534976888868) (lf 3490065) (lf 3490065))) (node (node (lf 1318945) (lf 8855391997673941401616) (lf 1318945) (lf 1318945)) (node (lf 46734412161093) (lf 1098986072023400516) (lf 46734412161093) (lf 46734412161093)) (node (lf 778333) (lf 909835981346619412) (lf 778333) (lf 778333)) (node (lf 3375473) (lf 1098989367538040882) (lf 3375473) (lf 3375473))) (node (node (lf 1062946280693858444) (lf 8043744272225569259548) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 59928820162635) (lf 7305649320498383061004) (lf 59928820162635) (lf 59928820162635)) (node (lf 132507057627309) (lf 7453367393773962166294) (lf 132507057627309) (lf 132507057627309)) (lf 1144003925751349272))))) (node (node (node (node (node (lf 1335443) (lf 783715955829489692) (lf 1335443) (lf 1335443)) (node (lf 3288719399) (lf 8043537107742221467678) (lf 3288719399) (lf 3288719399)) (node (lf 59928551661581) (lf 9002749775282748817420) (lf 59928551661581) (lf 59928551661581)) (node (lf 7583948847) (lf 9076680872263355498518) (lf 7583948847) (lf 7583948847))) (node (node (lf 927837190414786698) (lf 1080958479508570156) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 65424767508503) (lf 8043708259921224646714) (lf 65424767508503) (lf 65424767508503)) (node (lf 6040502355) (lf 7231817309306648477710) (lf 6040502355) (lf 6040502355)) (node (lf 2039929) (lf 8560235090792355086362) (lf 2039929) (lf 2039929))) (node (node (lf 32437673631771) (lf 963882481382768716) (lf 32437673631771) (lf 32437673631771)) (node (lf 4094074925) (lf 1044923634303172630) (lf 4094074925) (lf 4094074925)) (node (lf 5973401625) (lf 82465922400276) (lf 5973401625) (lf 5973401625)) (node (lf 3473689) (lf 111055640870950) (lf 3473689) (lf 3473689))) (node (node (lf 1319071) (lf 7379400274593406222360) (lf 1319071) (lf 1319071)) (node (lf 117111747322053) (lf 945864784204152902) (lf 117111747322053) (lf 117111747322053)) (node (lf 761937) (lf 1107994367903711252) (lf 761937) (lf 761937)) (node (lf 3539313) (lf 1098993765584617522) (lf 3539313) (lf 3539313)))) (node (node (node (lf 13423149208) (lf 756694358199435294) (lf 13423149208) (lf 13423149208)) (node (lf 3288719401) (lf 8855220868584682405918) (lf 3288719401) (lf 3288719401)) (node (lf 1062963875027697804) (lf 1062926485121548300) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 132506722107568) (lf 738675003834531866) (lf 132506722107568) (lf 132506722107568))) (node (node (lf 114910844559501) (lf 1144009973803499566) (lf 114910844559501) (lf 114910844559501)) (node (lf 135252682399894) (lf 738678858970333196) (lf 135252682399894) (lf 135252682399894)) (node (lf 51132995625029) (lf 9002749776382260445198) (lf 51132995625029) (lf 51132995625029)) (node (lf 2056315) (lf 1062939679260983332) (lf 2056315) (lf 2056315))) (node (node (lf 120407194820755) (lf 1117009266760155220) (lf 120407194820755) (lf 120407194820755)) (node (lf 4228341791) (lf 1062938033081122842) (lf 4228341791) (lf 4228341791)) (node (lf 16711884953) (lf 909811792090447892) (lf 16711884953) (lf 16711884953)) (node (lf 3457321) (lf 945864778902454310) (lf 3457321) (lf 3457321))) (node (node (lf 30239724216359) (lf 7822230218754297856024) (lf 30239724216359) (lf 30239724216359)) (node (lf 963883583378350274) (lf 639588116256112652) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 1990851) (lf 1126034055449444372) (lf 1990851) (lf 1990851)) (node (lf 878285499884830736) (lf 9224281871739832057924) (lf 878285499884830736) (lf 878285499884830736)))) (node (node (node (lf 86321394720907) (lf 963877533244899358) (lf 86321394720907) (lf 86321394720907)) (node (lf 11879653521) (lf 9150422816960100646942) (lf 11879653521) (lf 11879653521)) (node (lf 113813078204559) (lf 8560235083095773691916) (lf 113813078204559) (lf 113813078204559)) (node (lf 16712114389) (lf 1044919782924927002) (lf 16712114389) (lf 16712114389))) (node (node (lf 30238650343447) (lf 954863187500105782) (lf 30238650343447) (lf 30238650343447)) (node (lf 12416622761) (lf 88520215904270) (lf 12416622761) (lf 12416622761)) (node (lf 134154915848388) (lf 945833992576712718) (lf 134154915848388) (lf 134154915848388)) (node (lf 16443613373) (lf 8707745998485074772004) (lf 16443613373) (lf 16443613373))) (node (node (lf 85837127663781805736280076) (lf 6420151563962208682000) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 17114325167) (lf 1098968479837356068) (lf 17114325167) (lf 17114325167)) (node (lf 104576584825608357357961242) (lf 1107975676205760532) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3547567) (lf 1062977062656868390) (lf 3547567) (lf 3547567))) (node (node (lf 128105521160357) (lf 8855148809891132719132) (lf 128105521160357) (lf 128105521160357)) (node (lf 14027399367) (lf 945832893064839180) (lf 14027399367) (lf 14027399367)) (node (lf 65977744687144) (lf 7453223278585886048278) (lf 65977744687144) (lf 65977744687144)) (node (lf 981874338628845584) (lf 9224434995226674561094) (lf 981874338628845584) (lf 981874338628845584)))) (node (node (node (lf 43433863553039) (lf 963862690173468712) (lf 43433863553039) (lf 43433863553039)) (node (lf 33538661720085) (lf 6862999537914772619308) (lf 33538661720085) (lf 33538661720085)) (node (lf 14027448525) (lf 1098956382188765198) (lf 14027448525) (lf 14027448525)) (node (lf 140204444672231) (lf 8707745992987516633114) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 819742003801809042) (lf 1116994973108994106) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 3959840795) (lf 107762944606228) (lf 3959840795) (lf 3959840795)) (node (lf 135804250415303) (lf 9002902898769591320590) (lf 135804250415303) (lf 135804250415303)) (node (lf 1056889) (lf 8560235096289913225252) (lf 1056889) (lf 1056889))) (node (node (lf 86441664369572614550798350) (lf 9371657637358869921808) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1548465) (lf 127554154201138) (lf 1548465) (lf 1548465)) (node (lf 6241755165) (lf 127550328553492) (lf 6241755165) (lf 6241755165)) (node (lf 3359067) (lf 1126007667169984562) (lf 3359067) (lf 3359067))) (node (node (lf 7315234829) (lf 8043600157037493141532) (lf 7315234829) (lf 7315234829)) (node (lf 6040420427) (lf 7305604284502109274124) (lf 6040420427) (lf 6040420427)) (node (lf 62129722466349) (lf 1125982378402299926) (lf 62129722466349) (lf 62129722466349)) (lf 878304192119652376)))) (node (node (node (node (lf 303117) (lf 878304192388087836) (lf 303117) (lf 303117)) (node (lf 385063) (lf 7822194193255813709854) (lf 385063) (lf 385063)) (node (lf 114912724082885) (lf 882782497342275596) (lf 114912724082885) (lf 114912724082885)) (node (lf 7516831790) (lf 9076689879462610255894) (lf 7516831790) (lf 7516831790))) (node (node (lf 10035389081661512728588) (lf 819750800632234030) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 65424633258023) (lf 9371927876426256826426) (lf 65424633258023) (lf 65424633258023)) (node (lf 133605361377491) (lf 8559982882616152113166) (lf 133605361377491) (lf 133605361377491)) (node (lf 66528306077785) (lf 9224317877447106904090) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 49480036745243) (lf 1144026466477916236) (lf 49480036745243) (lf 49480036745243)) (node (lf 12685107373) (lf 738675003700289562) (lf 12685107373) (lf 12685107373)) (node (lf 8120901705) (lf 909809593067159572) (lf 8120901705) (lf 8120901705)) (node (lf 3391773) (lf 134148203626534) (lf 3391773) (lf 3391773))) (node (node (lf 1351843) (lf 7895909108658213191704) (lf 1351843) (lf 1351843)) (node (lf 116561924366530) (lf 1126008769299300422) (lf 116561924366530) (lf 116561924366530)) (node (lf 106390194915959185433296928) (lf 1098989367538040852) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3473785) (lf 1108013059601662002) (lf 3473785) (lf 3473785)))) (node (node (node (lf 13624254603) (lf 878297595452440606) (lf 13624254603) (lf 13624254603)) (node (lf 3288702993) (lf 7822230222052832739358) (lf 3288702993) (lf 3288702993)) (node (lf 5436465227) (lf 7453367388276404027404) (lf 5436465227) (lf 5436465227)) (node (lf 16443662547) (lf 7453223280784909303834) (lf 16443662547) (lf 16443662547))) (node (node (lf 14161207443) (lf 918833290969448500) (lf 14161207443) (lf 14161207443)) (node (lf 3825655833) (lf 891801246301208588) (lf 3825655833) (lf 3825655833)) (node (lf 64327135158293) (lf 882783596853903374) (lf 64327135158293) (lf 64327135158293)) (node (lf 17114816755) (lf 882795691481907236) (lf 17114816755) (lf 17114816755))) (node (node (lf 6862900449933387776138) (lf 1080981569252753494) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 8523341879) (lf 90162503909409) (lf 8523341879) (lf 8523341879)) (node (lf 67626206978131) (lf 1098962979258581012) (lf 67626206978131) (lf 67626206978131)) (node (lf 3391797) (lf 1107994367903711270) (lf 3391797) (lf 3391797))) (node (node (lf 3624255527) (lf 6198817663272125448220) (lf 3624255527) (lf 3624255527)) (node (lf 1646665) (lf 8559928838321111941132) (lf 1646665) (lf 1646665)) (node (lf 16577798375) (lf 693636809342795798) (lf 16577798375) (lf 16577798375)) (node (lf 756694357259911184) (lf 9224317900536851087428) (lf 756694357259911184) (lf 756694357259911184)))) (node (node (node (lf 95118293082253) (lf 1116982328389730334) (lf 95118293082253) (lf 95118293082253)) (node (lf 32439284441139) (lf 8855355976573503766558) (lf 32439284441139) (lf 32439284441139)) (node (lf 114363102445710) (lf 9076842996352382992396) (lf 114363102445710) (lf 114363102445710)) (node (lf 1117027414004367540) (lf 1125984577425555482) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 47281013456919) (lf 1080963977066709046) (lf 47281013456919) (lf 47281013456919)) (node (lf 16711622825) (lf 891801246435426318) (lf 16711622825) (lf 16711622825)) (node (lf 52232641470535) (lf 1125977980355887118) (lf 52232641470535) (lf 52232641470535)) (node (lf 16376496316) (lf 7453376408669798318116) (lf 16376496316) (lf 16376496316))) (node (node (lf 103364831715482) (lf 6420169578360718196752) (lf 103364831715482) (lf 103364831715482)) (node (lf 516145) (lf 107760797122598) (lf 516145) (lf 516145)) (node (lf 138003407855771) (lf 108856349081620) (lf 138003407855771) (lf 138003407855771)) (node (lf 3539273) (lf 1099008059235991590) (lf 3539273) (lf 3539273))) (node (node (lf 1044936280432255140) (lf 8043537106642709839900) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 128107132035269) (lf 1107962482066096140) (lf 128107132035269) (lf 128107132035269)) (node (lf 136905372803241) (lf 9002749780780306956310) (lf 136905372803241) (lf 136905372803241)) (node (lf 734172511369134104) (lf 9076843030437243453514) (lf 734172511369134104) (lf 734172511369134104)))) (node (node (node (lf 42884040736783) (lf 1144006675268616232) (lf 42884040736783) (lf 42884040736783)) (node (lf 134702591025317) (lf 9371765740242601426990) (lf 134702591025317) (lf 134702591025317)) (node (lf 14027432137) (lf 6051207674188580175886) (lf 14027432137) (lf 14027432137)) (node (lf 136905775308983) (lf 7453376403172240179226) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 963870386419851410) (lf 927851485340483656) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 94905178124558541550665754) (lf 115459526115348) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 118211661586583) (lf 8560199055398266290190) (lf 118211661586583) (lf 118211661586583)) (node (lf 3482023) (lf 9224317882944665042980) (lf 3482023) (lf 3482023))) (node (node (lf 105014032031887) (lf 7822194185559232315408) (lf 105014032031887) (lf 105014032031887)) (node (lf 1450145) (lf 891820489163980868) (lf 1450145) (lf 1450145)) (node (lf 6376087583) (lf 137447141163028) (lf 6376087583) (lf 6376087583)) (node (lf 3375457) (lf 1062958370958917682) (lf 3375457) (lf 3375457))) (node (node (lf 130304007577741) (lf 7896044218846057807900) (lf 130304007577741) (lf 130304007577741)) (node (lf 129207314800843) (lf 8707556834106585333772) (lf 129207314800843) (lf 129207314800843)) (node (lf 7315488812) (lf 945838390623223830) (lf 7315488812) (lf 7315488812)) (lf 954852741401444376)))) (node (node (node (node (lf 565285) (lf 954852741669879836) (lf 565285) (lf 565285)) (node (lf 104465417232526) (lf 9371720695450234617886) (lf 104465417232526) (lf 104465417232526)) (node (lf 112713566560397) (lf 1044912086343532556) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584194641) (lf 8560235088593331830806) (lf 7584194641) (lf 7584194641))) (node (node (lf 9731956877) (lf 927837191689322542) (lf 9731956877) (lf 9731956877)) (node (lf 93696104730989123407757334) (lf 137449759055994) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8929206034056162730178) (lf 738668406764765198) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 136905775554793) (lf 9224434971037418749978) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 87421711769739) (lf 963883583041880142) (lf 87421711769739) (lf 87421711769739)) (node (lf 12685058205) (lf 88521021210650) (lf 12685058205) (lf 12685058205)) (node (lf 14564384969) (lf 1098960780235292692) (lf 14564384969) (lf 14564384969)) (node (lf 3522845) (lf 909834881834975270) (lf 3522845) (lf 3522845))) (node (node (lf 3557105701) (lf 6641539518842936737816) (lf 3557105701) (lf 3557105701)) (node (lf 47284235075655) (lf 1107996569813041226) (lf 47284235075655) (lf 47284235075655)) (node (lf 14497218720) (lf 1062964968028782612) (lf 14497218720) (lf 14497218720)) (node (lf 3359103) (lf 1126035154961088562) (lf 3359103) (lf 3359103)))) (node (node (node (lf 909811796654784651) (lf 878304192522305566) (lf 909811796654784651) (lf 909811796654784651)) (node (lf 7583703057) (lf 8043600158137004769310) (lf 7583703057) (lf 7583703057)) (node (lf 6375989323) (lf 9076680866765797359628) (lf 6375989323) (lf 6375989323)) (node (lf 2007157) (lf 9002749782979330211866) (lf 2007157) (lf 2007157))) (node (node (lf 29139004497941) (lf 981883685752750132) (lf 29139004497941) (lf 29139004497941)) (node (lf 8120639541) (lf 88520215658510) (lf 8120639541) (lf 8120639541)) (node (lf 119311307530437) (lf 1044913185855160334) (lf 119311307530437) (lf 119311307530437)) (node (lf 16846315739) (lf 1044925280483164196) (lf 16846315739) (lf 16846315739))) (node (node (lf 8043618171440365453450) (lf 1117012565295038554) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12819325111) (lf 882795691481792545) (lf 12819325111) (lf 12819325111)) (node (lf 52232909905995) (lf 90163309215764) (lf 52232909905995) (lf 52232909905995)) (node (lf 3359035) (lf 1098989367538040870) (lf 3359035) (lf 3359035))) (node (node (lf 57727112241189) (lf 6715326497336932417564) (lf 57727112241189) (lf 57727112241189)) (node (lf 12101460473106039095364) (lf 675616911396077580) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 1908841) (lf 7748326147769501958166) (lf 1908841) (lf 1908841)) (node (lf 819744752043212816) (lf 9224480030123436720196) (lf 819744752043212816) (lf 819744752043212816)))) (node (node (node (lf 774704907479523466) (lf 810740302842593320) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 1482805) (lf 8043744273325080887326) (lf 1482805) (lf 1482805)) (node (lf 5436465225) (lf 693632409685622798) (lf 5436465225) (lf 5436465225)) (node (lf 66528440148023) (lf 945840589646479386) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 100615582834835) (lf 918836589504331834) (lf 100615582834835) (lf 100615582834835)) (node (lf 4094124083) (lf 88520752545812) (lf 4094124083) (lf 4094124083)) (node (lf 65426781003799) (lf 8560172033800502018062) (lf 65426781003799) (lf 65426781003799)) (node (lf 8523800639) (lf 9002902910864219226148) (lf 8523800639) (lf 8523800639))) (node (node (lf 17044242358287) (lf 6420178585559972954128) (lf 17044242358287) (lf 17044242358287)) (node (lf 1056825) (lf 111061479538726) (lf 1056825) (lf 1056825)) (node (lf 137453652033690) (lf 129749620146196) (lf 137453652033690) (lf 137453652033690)) (node (lf 3490125) (lf 1126034055449444390) (lf 3490125) (lf 3490125))) (node (node (lf 475182) (lf 6862972507520915324956) (lf 475182) (lf 475182)) (node (lf 15638012101) (lf 7231799293808627335180) (lf 15638012101) (lf 15638012101)) (node (lf 1117024664621465768) (lf 882787994900414486) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 756694357796782104) (lf 9076897078030818508882) (lf 756694357796782104) (lf 756694357796782104)))) (node (node (node (lf 113810124972175) (lf 837764099630121004) (lf 113810124972175) (lf 113810124972175)) (node (lf 134153036562613) (lf 9372026949020989390894) (lf 134153036562613) (lf 134153036562613)) (node (lf 14027399313) (lf 7305586271203111387150) (lf 14027399313) (lf 14027399313)) (node (lf 140204310192311) (lf 9076689881661633511450) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 84628054252200188107210772) (lf 981894680869027912) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 137451705696443) (lf 134151224066068) (lf 137451705696443) (lf 137451705696443)) (node (lf 972895731106496662) (lf 8560235084195285319694) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3408145) (lf 9224416962136467374116) (lf 3408145) (lf 3408145))) (node (node (lf 855771900802187414) (lf 7822257235954015617040) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 1663171) (lf 1044942874347372612) (lf 1663171) (lf 1663171)) (node (lf 8523604047) (lf 1044942872669356052) (lf 8523604047) (lf 8523604047)) (node (lf 3490145) (lf 945866977925742642) (lf 3490145) (lf 3490145))) (node (node (lf 130304812884109) (lf 9371783744745506291740) (lf 130304812884109) (lf 130304812884109)) (node (lf 8634058123378647646346) (lf 738667307253137420) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 15906726061) (lf 1107967979624480790) (lf 15906726061) (lf 15906726061)) (lf 981874339165716504)))) (node (node (node (node (lf 13490266265) (lf 981891931620196380) (lf 13490266265) (lf 13490266265)) (node (lf 104465417232526) (lf 7527055295275178770462) (lf 104465417232526) (lf 104465417232526)) (node (lf 130306155323533) (lf 1125976880844161036) (lf 130306155323533) (lf 130306155323533)) (node (lf 132507057856689) (lf 9076843001849941131286) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 14026940559) (lf 963865988708352046) (lf 14026940559) (lf 14026940559)) (node (lf 135252682408119) (lf 725162012774154252) (lf 135252682408119) (lf 135252682408119)) (node (lf 8929206034056095482002) (lf 7453223274187839537166) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1121531563521933496) (lf 891802890870767652) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 120407060603027) (lf 1144027565989544014) (lf 120407060603027) (lf 120407060603027)) (node (lf 1548445) (lf 891797397272313882) (lf 1548445) (lf 1548445)) (node (lf 16711885013) (lf 84664945688596) (lf 16711885013) (lf 16711885013)) (node (lf 3473695) (lf 1098986069003108390) (lf 3473695) (lf 3473695))) (node (node (lf 810742502202319010) (lf 6862972505321892069400) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 118211393167559) (lf 639588114242846732) (lf 118211393167559) (lf 118211393167559)) (node (lf 1892515) (lf 1099008059235991572) (lf 1892515) (lf 1892515)) (node (lf 3473791) (lf 7748542345840383574084) (lf 3473791) (lf 3473791)))) (node (node (node (lf 42333143965709) (lf 927831144039825438) (lf 42333143965709) (lf 42333143965709)) (node (lf 16174686383) (lf 7822257243650597011486) (lf 16174686383) (lf 16174686383)) (node (lf 6375989263) (lf 9224263826554996965388) (lf 6375989263) (lf 6375989263)) (node (lf 65978550091828) (lf 882790193923670042) (lf 65978550091828) (lf 65978550091828))) (node (node (lf 5704491029) (lf 837769597188259894) (lf 5704491029) (lf 5704491029)) (node (lf 12416639157) (lf 738678859104550926) (lf 12416639157) (lf 12416639157)) (node (lf 1098997070630109380) (lf 1125977980355788814) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 9372076526007534436538) (lf 7305793448880598712356) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 51129237069845) (lf 1144050655733727352) (lf 51129237069845) (lf 51129237069845)) (node (lf 12819292335) (lf 891802894830452772) (lf 12819292335) (lf 12819292335)) (node (lf 50033349713947) (lf 945846087204503572) (lf 50033349713947) (lf 50033349713947)) (node (lf 3440961) (lf 1062964968028782630) (lf 3440961) (lf 3440961))) (node (node (lf 10920940896786848227366) (lf 7600770212876601507868) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 119310502125765) (lf 76969169551372) (lf 119310502125765) (lf 119310502125765)) (node (lf 66527500509225) (lf 738672804811276310) (lf 66527500509225) (lf 66527500509225)) (node (lf 927831143100301328) (lf 9224281872839343685702) (lf 927831143100301328) (lf 927831143100301328)))) (node (node (node (lf 918828892453732493) (lf 918826693899681832) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 33538661834773) (lf 9372026940224896368670) (lf 33538661834773) (lf 33538661834773)) (node (lf 5436448785) (lf 882783596853755918) (lf 5436448785) (lf 5436448785)) (node (lf 65978684325942) (lf 1107970178647736346) (lf 65978684325942) (lf 65978684325942))) (node (node (lf 118209782161559) (lf 963872585778118714) (lf 118209782161559) (lf 118209782161559)) (node (lf 67624059232283) (lf 90168610816020) (lf 67624059232283) (lf 67624059232283)) (node (lf 103367511432038389123694614) (lf 7453376396575170412558) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 140204511772862) (lf 8560199067492894195748) (lf 140204511772862) (lf 140204511772862))) (node (node (lf 52228882915343) (lf 7822131135164449013776) (lf 52228882915343) (lf 52228882915343)) (node (lf 1564857) (lf 107762944606258) (lf 1564857) (lf 1564857)) (node (lf 6241869901) (lf 107756703334420) (lf 6241869901) (lf 6241869901)) (node (lf 3539285) (lf 945863679390810162) (lf 3539285) (lf 3539285))) (node (node (lf 4094009381) (lf 6862999529118679597084) (lf 4094009381) (lf 4094009381)) (node (lf 1663051) (lf 6051225687487578062860) (lf 1663051) (lf 1663051)) (node (lf 16846266603) (lf 1044917583901671446) (lf 16846266603) (lf 16846266603)) (lf 878297595049787416))) (node (node (node (lf 113811198697611) (lf 954857689941966892) (lf 113811198697611) (lf 113811198697611)) (node (lf 1499191) (lf 8855392017465150701620) (lf 1499191) (lf 1499191)) (node (lf 50033618231379) (lf 9224047654872394416142) (lf 50033618231379) (lf 50033618231379)) (node (lf 9372063017957968232630) (lf 8707773014585280905242) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 14563877015) (lf 927853684363739212) (lf 14563877015) (lf 14563877015)) (node (lf 1548349) (lf 88520752775190) (lf 1548349) (lf 1548349)) (node (lf 1777753) (lf 9224317870850037137422) (lf 1777753) (lf 1777753)) (node (lf 3522833) (lf 9224471005331995918372) (lf 3522833) (lf 3522833))) (node (node (lf 270367) (lf 5829873772398985314328) (lf 270367) (lf 270367)) (node (lf 5167980613) (lf 1107993268392067105) (lf 5167980613) (lf 5167980613)) (node (lf 778329) (lf 945864778902454292) (lf 778329) (lf 778329)) (node (lf 3441009) (lf 1107996566926999602) (lf 3441009) (lf 3441009))) (node (node (lf 1062952877965025420) (lf 8855419025868775440412) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 59928551710789) (lf 7453223273088327909388) (lf 59928551710789) (lf 59928551710789)) (node (lf 15906480301) (lf 7748515298953851863062) (lf 15906480301) (lf 15906480301)) (lf 734173611149213724))))))
set_option maxRecDepth 524288 in
private def p39884 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1dcc2c7476f8ee2163a3a1c76f0b1d0d6e3a1835a8e831d041ad50f786e63f920b2c17f02c9059e0bf816682c705fc0b14093830a024a0b4c17f02d143b60c690f6a1c3063487650cd83164332867c377219d42f60c290bca1031ba4840506b830e41aa1c5c373071502ae0c680aa829b06240a64151831205421fac37707e905ee0c3817a82ef061c0bb438f86e60e3a24dc379093512661bc8498892f0de424b438986e60e221d5c37507550e9e1ba83a687530dd41d4449d86f2127224fc379093d0fc61bb83f087f30ddc1fc41038316040a1f9c37707e50fde1bb83f68343063c0d04fe3815e3f8a0cfc18f033d06960c781a482eb061c0ba4179830e05e2848c37321211e2e0c590e08e4b1e34392474586b6163c3c58744a29b3acc8a5c0131ac5452675a9147802635928a2c53f07d11cee39d835aa2870a3c0cb514186b61d1c3a2513f851e44f60db81aca27705ac04251398056025c02d51379b8a38b489ac0ad02d641e2899c0970109065e0d6819704a1443e018910ea263083c65b42219e521854795421b84360d84110512f887a0e72896c4d5073944ae31a85aca253095c129512785d63fe2892c4d90739448e2a683f8a24306c40d5511f8a56121a356c6d30d5944762a183e8a23715042435119815a05ac0775117841e06ba88ac59f0015444e1468254a2231b4c308510f82d6022a886c4c90739442e02c81150105442617681d6a20f16741c55105842641b24b9c60312e6019451351038a56440621c83e8a1ff0fec1f250fd840a074a87dc54307cd43e60c080b9057203ea861c0fb07721c2e861870a8c8b19142d650f7848602aa87ac28f035d43ce18f86cca09f119c827471982ce1c643cc86f50e1a02441a98146a1e311bc2cb50ef831603740bd50ed88ee02aa875c64d0d9543a616586490d41054e0c48152a1cf090c0ff50e5a1361c02871c6310b5e40b2870c0df0586433286fc51721bb11a42cb50db8b9a173c01250d986fa117420650d782fe1154034909f8b1e427c0b450d583020c2c01e8148a1a7098c1348d60a1a30af428986fb8b1e1bec07b50cf805e0fca866c51b0205432e04e81c30049432615d81c0a18f105c862c02f00b1430e3a3874ea18302c485750bf8f0a1bf63bc86fca17b08dc2328090a047157c81150bb8c5616bc2d650b989de03a285bc37507860e2a7f0c183057a144c07b90a50d291c563bc8714951f18ac2d64a038786009a4fbca8f140627dc08689ca951f42dc5248109151d1c8e1ba80af0c5e3f82379c6f30e45407e80f861aa16f042c0838a5ca16b0bb40ea50b386ea0f0c1c6470f8786008a375c50b03020af405c81450e1e1bac38180faa10f00c484341bd837a1c1c393c7830e4d42660c19098a16302b4857c02d00151cfe1ad80f90e7e1c163c68704a15b038400550ab8e7e0d6a1d6c3ad06b542a60c180fb012a429e382878d0df11cce3cc87328eef1ddc0a350a58f221c263bc8708a14708ac30d50a18b1e02443778774a13f426c3b7509d8b1e1bee382878d0ee51bbe37786faa1371e6438c509981f6423c0a4509785d6095284ac4c90905424e024800a8347063c0d1509187ae0e2a37fc6f30dfd1c460c08710a11f1c3c3ca87028f031bbc3c0508d8f1e1d2e3c1874aa11342241dd508b832209f2844c37b098d1cae379872a833b06740fd5087815a002a842c0350015420e026800aa10308dc232861aa0ff1bcc385507d833a073a83dc0b1001541e60188138a0ef0ba45445075851a06ba839c4ef024141c6058906f8062002a836c1d903a541ae19d812902f141a62e786a4a0cf0d6c34983ad8dda1cfa090c37507590476090811d00154196016805a8eb70c5c0a7c189029d12d62c7875b0969418e372855d0d5241862c786d90f2e1dba82fc3170312047c0a7505d8312165a82dc37909ed416619f823b043d415e0c48311066e0dc2824d0490aa941561b5835f042d414e31685ac826b14742614133826a0004099504386e611a4821859707d614741c7505185220a54606504f87d6112a39ec73d06b5413630a860ea09708340d5504388d2410c2cb50498932126c31a8558a08f0fac213504586e60e32821c3bf08951a0e1ba800a8cff19fc2cd8682a0830a346ad503f805a015a81ec6310cf540ee17482548f171bcc3bd46ed8dda1e2a3bbc58f0e1e1e543b8475b8ee21e543ad46f18de21ddc2c750399db2135477647578ef21d5a3cbc7990f2d40de1f58554a06b3bbc29f8ee48e5f1e5439750338a461a8a818c5d30d491cc62ef86008e23052413687110f1a1cc2817c6310b5905ce0c38172a05b177c2d6502b886a0e62814cae106e1409e19b82f4a04b0dcc2d647378f321cda811c3e108110e961ba83a4a0431e54387501f86b61e043c18740a03b1ba42f5501b800a0eb23b0c7990ec1406610681d2a02f08340eb5015885a0fa2809c43507d140461d78398a01f134c1ce500d89561212805c377082e0e3a804c13b0221401e2648486a00b134c2435003836206b2800c2e71ff93ffe10a81ae9ffb0a3c12a4ffb84c6094a7fcc26504a53fde01580869feb0fec1f34ff388660fa27f8c3ff07cd3fbe17382549fdb00ac7f5c097010d3fa6219860e9fcf0a540d645a38b4a168c7f2c02b00153f8e2d185a11fc313bc24f4fdf88660e727eec20f03ad) (ReplayFast.packedGroup 6 0x126c2708596a48f0cfc10e52458d7e0c4c367524386321b3a920c2c50d4148ae9158058a47f02bc689523d9d8648ee00a8d3ea47310d48aa5237802e48d60098d74a467004c6ca52318c6a001c91851838992460a918d045071e126c153c51721e10a8e153835f054545568aa83989fdf02c40578e2b1b863fbc757522f9b5640046e0522d954e06c40138025208a148404f8596a4570c6c0fd4fef852a3fba913c0b1015e489c713522985220952913cdbf1d36484e1488fee872f0ebc1cb83e90992484a912c4bb2089484e2959212a4470a541478c72a443004c62d521f816e03ea90ec5d90baa0b3c350521b86de0da40c4818d03f6017a909c63506f2484a90cc0131aa5485e367835d0dc548561738f0aa4274824908c0070b59483e78c820d19a9483625d838ea41739141738f08a41318d424f5207879a0ea204cc09900ad48161d783a8a407079c5fc520184ae09428efc43307c9475e2358624a26f18542e2474ba0ba04c239bc26104a513460098d70876f0a448dc429387ae4112143c4a109090a1626883b7050e1d2c353820f23f644dc86883e503a6075c0ee81e50bd21ba43018661051e0a4c14282ef0e6e475c39d801515b544de26b84c9041e44dc1f383e503ae14ac29f842d08720b5409085b123bd134614383b70e9645741ff8b371676132426984cd09a23afc2018ec523ff16c48fcc3cd07551d2e8e88287876e47e45978b331d3a0ffc8e68437085e1d2c1f38dbf0a5a135c24184a309561dc437685e90c2a180c330865b050e1a528fcc3b703c6074c8f283ff0c2f004c6a643b7876e474430b91f922ba44da8fec23d043144de10783e50866476489b51f98c2e083c26984d723f244de1f283e703ae10e4295853f05aa44dc64e51fb8c2a17a28fcc4d3167e2cf426884cd06f60fec20190911da547de25090b2a3eb0ef41d446178c2e083c86881d705aa45741f283e7085a10e429585e90c2a180c330829523be47ce2d883c10751477e7198dcb226a328a8aec20f03a6179c8e7860e9687196430646178992083c0e981dd03ca457426884cd23e61ba430a86170bce2d0c8ef83e6a3e7183432c81aea3e300c4887816b010647b62368448a3a3078c8e0c20f03a5466e10981d2876f466c1db8e9f09a610cc8aa91e2876f466c8e8839106f60edc75285b123810ede8f78b33165e185436b91ed23d6100c0ee81e507ca0f9c217852d076d47be29b843707d147b634585c10a12120a8e8c39116662cbc1bd84c9099a135c2688dbf22ba3a94201874aa2bb16c48e844038c2a47ac36b81dd03ca100a3a5c3e507ce10b421c852b0a7e325c8ae8e268807100c3a546d784221b5c30651eb8c2a17aa3a5c3fd076f1d143b9868d0e960edc2e04b5583a6134c26684d709a2084c6588dd906e62d528f4ccb11c8230440188097221643da8f1c433072d466e8f1919aa3830f041d4842d2381466e0f181d3233647961f286070bd9478e0f1837309a6133426b84d123c6167c0e991e523ce37641098cb116ab421c5aa8f04a3cf0fec85b51e583c617ba8f1c4d321b213248f0c3c30755477e29691d3035d477600a8d34a3b7005c78a51d9852a06ba8ebcb3b166e1cea8eac72106b5474e14982850e8947461e083aaa30346048d451cf87c2121a8e6c3ff07c9472e82291c98a2a165a8e3c5d90baa0b3c8e2c5190d41470e16a9134a3830f941fd9191071146fe86c8e9ea37b003c60851bb8a7e38fa8dcc26304a146de0fd888aa36b0a7c16180e8a36737541738daca3630ebc8d7c4a1208946b671591ab802a34728d4d1912089469e29583e6a34b38cc8d1c0131a55468629f919f87ce12148cec3fb09420e3a8cdc3fb23220e3a8cbc1d9232e46660d881a0a32f0fec2f3838b075e17128cac6890c7d464e21a83e4a3231284241518f8a7e0f9a8c4c2f12311463621683e4a3170994128518985e60dc28c3c6af0b59461618f8152a30741148c0c3af073545fe250917d84ae193a8bdc4d309ae37128bcceaf22ef005469b5175895612bc69c51739d9212b46a251719d7e005469d4e0d89a6135c706516fa1a245b61f484c9085a04828b5c53f202a0ea28b4c31d0d9d459e2578482a2cb00546a0516386e6414a8b0c2e722b5435e18781fe8c3318640ee85ec96ab39045aa853f05ce0f9c1f4811303ae100c19890d6a2bf1bc43d0515da21e44d410282d503ad456e12981d504ae07640d25159802a3c528abc375031e42c28aac3e522a70ebc8a8c3fb0715453e0c790528187030c128512386ea42c287cc40507c943660098d4ea1a314fc24350c3886a0e72851c7810ee5418e33084870da214ac35f471983021c627f0c511218525ce19490628f3318244b9479583064342388c3090e211bae2b286ea8f1b00d489147838a1a43e23bdc6e71fc11de62b190d88eeb1ba4851474785820a7234ac6e70d291a4e3738692828f06040a34145830205120a4c18102911b6637286d8811f061404746918dce1a4204ac185012902460c280908c371ba430d40fb830603ea07ac18301e903de0c180f681e7060c07940f9830603e238bc7470e2d1d363bc874c8e431de439047558f061d523b1c78d0ec51d763c6875c8e931e343a447358f1a1cd23b4c7950ed11d4e3ca87528e731e5439c47678f321d9a2c7c77b0b1d1dce3ba858e8ee3)) (q (ReplayFast.packedGroup 6 0x67a706c375251a1a2c14281a10346076412b81d304a247941ff8437015a492a5aacb0706e12c6e30486608d170a143458b1b24da063c0ea81d3041e47941fd838f071612841e0920b16aa120a58dc68b251a0a141b9818f00162c6c70681d903ce06840d88f6d0dae30540158cb49edb468436b8be10056320a706c18f06e6002c58d928d03aa074c10791e507f60e2c1d783c124a62d548d091e31c812c6e946802d00622c6c0ec81e7034206c436b8ba49637074c10791e5080a2e92345c2851c1a485494781d903ba07940d081b11eda1a2c8cb81b11e7a1b5e10781aa8d170dcc8d091ef25260f941f38433085e14b472c8615226e170c36b83af0dce1a34345838d0e8a12848b78b1a9edb02b47b691971f053db68cb83731be2135c24184a1071a0ebc8f183c31ed94a3e90a8e0d03a64794947929125270fec1c583af071e12848d08483090a0f849498e58a51f0fec1c583af071e1284056928f252347ac7c1528f8906121426b83e1252637c290ace0d251a0a141b9818f001648540f3928f252232148d08cc6a51f00b40188ba6a42b0a140c78373001638340e991e5080a4854947929180562f8c8d08c24a51f074c8f2928d198e0fec1c583af071e128494691a10906121464783e1252548560e9820f005a4a42706c285251e38340ec9197034a095c1298251051e0a4490a818f06e6002c0568dde9c1b0a140c78373251e002c94b80ad1c194a5e0e991e507f60e2c1d7838f0942083c0ea9161252e47ac7435297890612141f0929324294a5626b84829c1b074c8f283fb071e128410781d5216e482c24191eb1c194a4e30a85c10ca6182a947d28f03a6083c949528fa51e0a148b0928d03ce465c5f6cbaf00622fb2949d28f050a45840e991e5080a4a448f58beca523074c8f28405251a00c45d2528f850a4584946802d0056323c30a85eb232f465c8fd528d88724a2e1099289a2a2074a943c1c9079a0e5c0d083a9048a475a942c20d24c14a0e0f381d4a5030a3c0d6527f86760bd293bc63524ed49f62a780b1241146660ec9198a4f7067c93cc36706d609da93bc37924eb063c2d650c186f24302838c37920e149ce0d7828f1ebd49c600a8d52a4df2c8c1b8526d83b249ae0e481a0a4d30a3c1285267851e06a2930d12124c149962388628a4c744841429261a0da068292fc595031206342118058a4bb12ac6ac525b880a0ffc60752598a42040a92bc2450c494956147924f835a06c492752518392068a8c0c4d32301493e90081a2a49b38fc00a8d1ea4973c0c1488dd6a46332bc917c01518b548b62398024a44f07640ea521b83b20682903c53f1fe147a6269839aa36716c41e683972196189423583a8824b0494005516f87ca43b6241842d1fef13241d34fef8a7e45ba7f4c24b010d2cf659e8f14838f071c59fc26f03452cf600a8d4e966311cc8764437831e10141ff8c0f1fca32ba1cbc1c9079a1762142c437050a0e5c7f78b3103a6075c0ee81e51fd247ec1f283e7086610bc2958b3d167e3afc2f486031fee18d4904849d09921284330865b070a0c8c158850f22821d3c1dc4fe987fe179c7f48ebea2a30f942f3860e9fef02c405792509fdf10dc14283970bca194459881d303ae079c16a8fef07ca0f9c21984390a5632745fe8e9f1fee02c4057924f245d3fde87b85a524b53fbe2f3860f08663a7c0d7828f1d612cc621b8285072e083c74f922724b12a9e2168609024213243304437850a0e5c21b83e507ce10b42958aa723f617a43018b311fee482426484ef0cc20a541478dc09663479c7524aa787ca10e42168205041e479464b81e71fda2fda21bcaa7050a0de41cb83ff1d3a2ce47f7820f03a6179c307842d086e10e45988ec50b62492c8ec8dc296630ffc59b8b3b080a0e44201868b0b820ebc1d4859f24992a9e1cb8b31154e0f948fd842d23e63a940d7828f1d6d2a9e59881d303ce0e5c1fd85e70c1e1834216843708721b9455391509fef02c405791d9245d2a9e8f983fb072e17947fb8c03072e17941fd8ff7154a2a9c1bd8391080613fc34585970b860ef49164ff79fee486c8835151957e3fdc883c3bf24ad3fde88383a896630a1431a8397040a083c1098c971662489c8a883e507ce4794216852b03ce12745fb84b71fee026c2cb5151966210145fb90f72462454425b9256850b0e5c14291b31da210cc8e691551d8546ce1cb82851d460e5c14291b31d860ffc8e691fb085a3b9c8f3c5b1240d46ce1cb8285041e074c0f38c012366328401581d90786025c02d83fb07ca47ec2168ee70b620ea28d9cfff051e3ad21cbc39703c6074c8f283ff041e185a1cbd25503c6074c8f2840507f6084c107820503aa479c1cb8007016202bc8d991e9086644928f4d1e905ce3c1292dc635093a1afc25d9216872f19440f181d303c647941fd90910b6a0e5a92cc43307d214ac2d1d20909923f7a1cbc1e323ca10141fd8213041e47ac7948c17226210cc2d183970715485690a8e46a4af0ef42cb520b9e4e10cc8928ddd015a482a92ac1e303a647941ff820f050a3c640f181d30426083c0ea828523ce494e16a8cb51e4e10cc89283e91e12377429582e7226a39128f3c1e303a6479c8f2524b89de41cc1d58469249549466e2924f9c5a484c758524d97f63f9464d524b87560f242cb52498c6a) (q (ReplayFast.packedGroup 6 0xe6a9cac2130c1d4e4e0728176a72301540a9538f8596192c352538d897a165a9c5c41507ed4e261d5846902414e1e18a8272a70b0c7411c81f8a70718c42ef86bea7030fdc23383f8a6ff11ac313537d83fa21ea998d04508de4cc29bdc5a1093d4de620b83f2a6ef178c922537588ce18d490491c909394dce25b9044a6e316bc8125011a0220e2a95cc36d030e0d8c0c580e7257203a29b7c4d7090d4db626a9166a6d706340c38084a6d306340c58020a6cf06340c39365888e02129b1c3af004542e60c3818b015e42e2386c14502ca426c3865361830e062c01680e915f54d7e38290aaa6bb15ec19a8166a587051c9618090a67311b499c535b83ea06929accc5902ae3472100cb57052a2c120fec1fd06ce08029abc2bf03454d5601380210a2e11dc2cb50a7857a144c07c90a701254d4e031833102d14d4622f85630ee14d3e1b983770d82108a9a6c2bd0d2107ce2a0848483e3147428a83aa83db07cc0f6837083d707ac0f88370a62f0d0c98b534b863243aa9a4c033088e0fd29a3d3250c4e11e4012534589aa120a9a1c24303414d062358620a67f10640fa805aa67b1b8c35f4cc3998610e421e8f68a6770d240bc4cc3998610cc6625339847a01e4055438d8a46147c1c65337868e1b8a99ac6bf0c5a1b3a999c3430dbd4cc62cb85170a2a0e3286ec38f0716147486e532f9baa02b471e532d87520a9c090532b8a7a1212994c1c503414c9e0e281a2a64b11d4313532383420c540d15321861a069298fc46708994c7633e86850a321a9298dc53d07d14c662a59208a62f19dc371531582a604ca989c4ad1a6d4c461a080e502f54c3e120830f06e14bb62d992eca61b0bdc097530b86321b2a984c4750c414c1e2cc83c3216e41141d583a908ce4722982c54b07ed49060158097227219b602c831b029d199692086650cda40b2981c66f24814c0628c86a2a5ff02bc2788633093540c61679030a5fb02dc28380f6a5f70c8c155873ca5f3036c08152f7868619dc36f51cf882a473a97ac31d0bfe1b32979c5170a4a03aa978c52702054bbe84884c6a5db13cc09052eb8a4e1a92974c59f0bad4b9e210838a85fb37bc2558de885f70ba41768d2084f70bec1ae82fc84f309ec1b28278a5cb03fc96452e3806a0bd2970c05300494b7e21683f4a5bb0ba412952db8c2a46662e291990bd94b660f38e0ca5af105c84852d5888e0fe2969c4af090941862bd833520c14b46264916693f327e4526810715094b3e058854f026128264d88a1302162822966c4890aa94b2e03283e4a593025c01152c7812e0162962c147217a4b0e37787128917122c261500787f644e21f1d00707c54b061f49007885a401c09052bf851a094295ec14f00b144ee018913aa5770ba480b52b989e60a7a95bc2e903ad4ad6277849ea5671bb43b852b18426075a957c0350a9a0fda956ca41146a032c4cc52ab805e002a954c02f082e0fd2953c4d309050e5632983948cbf0a4432f52a589864112951c3fb23bd4a863c487970db14a7e0a9812e8eef060418580450eed4a760b286f30b1d4a6e114816701264a66377871ea52f06dc0d552938206008a948c1cf00494a3e1d98398a50f055c037528190d621bc3028854a4e7229c30188a2a4db025c02b5263a10242fc85e52618a7a121a929c3eb0aa5492e13b81a2a42b0ba47fe520b88660e628f8c5df229d47be2f0802f08320fd28e7c5e107e946ee16286a2a36702ac1238026a32f00cc005515d863607fa8a8c23f0c49443e1a28178a03b0efc8224e0d8c2a17b25a1c6350a9e02c424e4aa787f64242345c6d10c1513361d785d883cb0cfc0eec2c3053d067e142819f251a07740f291cd0866133432dc20f24c113362f28cb523663c9a0f2c1dd0d163c64107927283bb0a140cf81dd07fe473400a843303ca17a43098397050a49846a743978b620e5a0f2c1dd239a10cc00a819f041e353c21691e683bb0a1434584cd03a6454421981dd24c23c520eec4cd03a64544216819f0d1616c409084c903a6454421781d703ca07748f791cf07ce14b42f486e90c06198432d83230562120c285874516960a3c5ae44cda51a067c3458285040a083c65784cd085a10cc78a85b1154e048426490d11c7e443c92544cd899a403c78a44cd8bca100e2d89286833f1a2c0cf840307fe47ec21bc0151b29100e9468fa91e32335410791fb03a60fec20281d9227230c20d4c015177d067e3458285033e3834201820f03a6076414281a1036206a421b83e723f614fc72c4437841e074c2f38b4322b9100e21b8433249a47bc29f90d107ce13341ff8b4b169e100c78d4e0d9c1a3db610790f49c1b10dc2198f6d03b206840d291610362095c723825104a618542e181d10caa183221bd1cd23760fa20cfc19f0d160884107926284433c0c00a8d4a833f1a2c142819f24aa179421b81b11c1a10cc78a822107fe17a2706d1ef201e383221bd28d050a0f7c0d081a303b2095c0e98251040a47941ff8caf23e2492a0cfc68b033e06c49408375072247bc94682851c1a3db40ec81e7034a095c1288291086e02b49258bed802a341a21bc105031e002c21b802d23f62fb27b6d1ef03a640748f283ff07c22d2c78d8487099a100a706d1cd07ca2d2c5a78f1b0c2a44dc2e1850f0805067e1428e0d041e49a40e9825703b2) (ReplayFast.packedGroup 6 0x16b2101c19d02b204340c48187021620043ff83630ad215b429d85390ad6270c4fb8645137d05660c681870b2a0dbc0ac8959040611943128a44840716541b78625033a4ecc10193b50a2605f40c3818902b226e42b08a070ce227dc2b68a608ce306749d98203276a144c15e8a07030e06240ac89b90ac206344ac817d0b2a0dbc338858f0c4a296a530c58f057a06344ac8a5ba76e203e83f86ff152519c60ce818702b215a429d85390ad6290451e8187106a20dc1b186458dc61b8433986710c8a178c2d646458b2a11242768b908407281c0c38159033a06244078645040615a42b68a41211627da503c18702b220d441b93a903120da42ca836f0dd21b9454b8a4513ee18a49e086ce8c8b061c0ac8189033a4ecc2838511148228e484589f70c8a061c52289ef86de0d8c3028219143519162ca836f0c89203e0c3818d12b216541b7846508c6291451c86458b9a18a2101c19d030e06240ac89b90ac205f42c7907f033a05649d98187031226e41b486cf0c8e192451f8a2d056a4efa0acc189033a04249de89f3030e05644fb860503ad05660c4819d021216541b781590c4a27ca0acc19d021206240ac89d7031a25442b793b306d20d8c37186e10c8a19449da8513101e1b3c358863704064d3433986750f1227bc4f2909b019a4d4a0acc159033a15bc08493b303120da41b783630dc61b843288645276a144c40786cf0d6218dc101934d0ce64d6433a878913de01844f2909b019a05a2407c19d2766144c15e818d031204244a884650dd215bc0be83690de21e4434886370d9d19161b186e3031204249d9836d030e0da41b7818b144a422c4f280ed018e2c2430a8b550d2e1b3a101c189101e20341b4855d13da19143674159831a06240ce810912a24ecc0c3834f066a05740ac832d13ee27949de8a2513e64ed423290a6833b06742ca836f140e062c0ce89ad04062a3428982bd14c206244f8818d12f2061c521817d046e119452d8143027a05048544a5b831626b40c68979030e290c0b0c15d02b2429a0a1c16108ca08dc3a2835b027e050c37e8709217a055c07b4161846e05840af815b06b61bf438493b0840729840ce818b135a0da410182b514b529860ce859506de1ba4503c6251515080e0ce8b671506080c0c589ad031227c40be836906b61c245038a610f062a2432386ce940f06745b38a83040606344bc93ab140e11945454b67830e290c0c48335065a27dc5128a80950706240ce89f106d20c2452dd3a714f9281e0c589ad031227c40c68979030e290c2c9817d06b61c244e78a832062191c54485650a1a02e43a2815b01ed273e38486fd0a222d9a101c18d12f208cc11b8a6127562a2a0ced3a9031a061c0be8189275a0674083830512c6080c2bf85890a1a141c288851314aa295c5258a5b139e422c4fb921f278645041198237140e2e4c52c53c38b26061c15c82b5140e28cc3259030a43f164c1b687a30db21944864c6470d41422e1b18a018cd21b8a4e7c18703120c8c1948a370baf28944fb4203830e0674083818d12c60c149d6836d02fa06241b485d7140e08cc15c921f13ee4ef452c86e908ca273c1918a37144a296c2dd82032152025405b86f914661bb43928695219218dc8454203857208cc0c3818906d20dbc01c803d0276282407d82030e0e064439390c8939f0ae4119835b14021bf44e7521fa75a0ae40c68187020e258c119830502fa16541b786e5065228041ad813b0dfa0254232921e8baf061c0ce8107275a0da42eb82bd056a296c51993a78c921b3a512c3630cd61b8a2ebc19d020e061c2eb8325274e28922ebc19d020e06340c389630b2a0dbc2eb8237243f189452c45d7833a041c0c3921f14664eb40be85d7060a42ac38283690d9e19349df8a54a43f05f40ce81070bae0c148558705243e4eb29dfc0b901f52e4e2ca836f0ba218a25b3c463152703ec4e7c13b0129175e0c386e90dce29649d58a5a833b4eb40c6818702fa06241b489c512a60c9c367819d0c92191c4f189fb06020ad405e850d152628044e793ab13fe08dc2eb4a018466175e9af80fa833b0da40c486cf030e271419393ad0b2a0dbc50082bd0a26175c31489ff17264efc181830105b227544f1819d139e16ec5b3419d86d20dbc0ce53bf831206344a982370a260af4373863702fa0d8c8a08793277d2e4e0c4818d12a60dbc2ca93ad14020af428985d70c5227fc11b86e706d21b34367862d0c6e061c4e2832702fa1afc4fb85e305b645043c986950c2a180c1f48b928baf062450086e706d21b34367862d0c6e061c4e28327031a254c40f881d02fa16541b785b70d2a18943c989ff046e4504181830113aa278c9e086bf0b3206742eb53c186c61ac485d86e2a77f4d3432886e2a77b16541b78624a7771dc49dcc76309b54ede0c6818712b208dc52253b5830e0624523810913e94ece0c38189031626140848998a76342f409d80f6a75f28040838a5aa75b061c0c4818b133a041c4c853ab8b2a0dbc2e78628a7530da435386cca74f0dbc1b18218a74b024c3778740a747031c15791d502d14e865908aa3080a2c9a9cfc41725520fdc9a4904307154e762699166a3c741141d791e2a73707c42cb5359868e087a8bad3591a0945ce8ba9172a0df167c2ce906ea73306040c2817f1296006c4dd53978766)))) (q (q (ReplayFast.packedGroup 6 0x19244f689df0aba143415a80bd0e7b2be42a084b30ebe41fc07d472f80fe1b0409981870312042c086853b13ee1aa40c3818b031225fc3238649138226d405e8af884d7061c0c48133138a0c9c9d6863702fa0b7c17586470c9227ec4f182b5017a1cf4397826a93af061c0c489ff020e296238bc7170b260db4351818d0316173c4bdc5cd00511c5e2ca836f0d2e189a101c13304062a3229cc13b13ad0b6e2c9836d06d202e405b8277098629ea101c18703124eba0acc133030e06245408a3502122792099c07f030e062409982db154605642ef82030a72292438b8b210d82293c4bd4539831a0624002853892f70d8c1b4836d06de49bc3188b290bbe294c5148a5b16222c5c131897b0c81296e0c6818924ea07d42d98057163a13549b04a2986c60da41b6836f24de28a45944a53965213245144a4fa41213242768fdf1639080e03f81590bbe0d8c1018635267929260c68189000214e602b85ff00b1080e1b6807f02b21b040c3818902662cac594836906de0d8c937853904062bec26b8a2992f6120a101c187031204cc16d8aa300fe06340628a2900ae01640fa8421040528a60009360944f00bc1fb45398b2613d40c38189026601fc16d8aa30a72285621090b693df164c261497b895e2b624bac5df230d0b6e16d8187031204cc03f81590bbe06340c58011163210541f8838b085a0ebc387897a85b7061c0c48133164225d41f28187031204cc590818d06de0d8c216821908720b6a4bac187031204cc5908b1507f6100458c897513de0e2c1e08433163927be1fd838b075e0f044bdc399163925d64ba897783b247024bac07f02b20fec2ef859506de189c3004971831a061c528897b00c629d24b7c63309da127a4b6c655035d25ae1b78363043925a62f885ac82b3061c0c4813302b22c5a4b2c6d30cc105660c3818902662cb40ac819c8edb178438bc02f08320fda0cec2e903a905660c3818902662cb4174815900fe067401d8aa3084214e658c801515b106760ec818d0312017c5518041007a27aa0acc187031204cc5968159162e06340c381890266062c174894912a214e44ba415986d2061c0c48133165a06340c590eb162e0ba44a48951033a25da03fc717031225940ec807f031a061c099815900ae00bc59090ff00bd1c5e0c381890266056403f896503b2063402b802b157600bc21c8b208a770d8c370407f93de05640c3818902662c9c0c683690b2a0dbc55181ff03ce01fc21393a112d901fe0c38189026605644f7836f06d207fc5938aa303ce06344b589710a761a9c4a683050ac201fc2b7818b128a0db41ef85490eda1c5c0a280b7017225a44b7864d04ed27be0ac8187031204cc03f8b2713de289c5908a29005e00cc5518abb03ce2852514c3fb06d20fdc2f186cc944f0fec0c6818907be4e8402f81d900b200ac50a8aba93df061c0c4813302b22c9c03f818d12ca07640f38aa313de015a50bc189031a431c2c9859503164d9c964802103920f72503c18d0312281a4b2c187031204cc0ac896503a5285603181d293df00ac0178abb25962c824b3c6970ba91ac629e83e6840727bc588407f82b2061c0c4813300fe14ec101896706ee1ac2503c02f00ad27be00b8b188d631ac41b486cf164e061c1b783630dc6185459285af2782453c58881fb03c620a24b3c2030a7601fc0c381890266056435786b106d21b3c3098b27031a06242ca83630dc6185459285af0d2e17544f7896703b2078c0f38b111546453c9a7805e93df2c84593818d03120da41b783fb27420ffc02f8b1903f6063c8124967964216543388967157600ac9b5925f078211224b3c18706d216541b7842703fe2832338c43907c9191615e851320cd080e03f8187040627bc5244203830e0624099815900fe14ec1b493350bc6080c0c6836f06c60c1433885610c8a259c503821d00c24b1401c803d03fe285a503c187145225961078b148c8b2c843228b268ce32c9c590818714ba19163028603251114ee1b486cc85b7022455d407f86d201fc366419d81722b6203fc07f033a1a2a03fc19d02b2061c0c48133031a0da42ca836f266a18942f18a4514a6113403f8a270106074401581ff142901fe590818d031201fc1f283fb00b24e820cec159030e062409983690b2a0dbc1b1842d033a4cd431285e314b2297c3048b21144e0f8410e82db149d06762ca836f0c4a10b40c6818712ca14ec5138089033914ee36882050c1914e605b8ad885b7109c015936a8407061c0c4859506de080c31289c68407061c0c4813302b22c9c30a8b2510021ffc1b486cd0d9e4f044e593350c0a180c2f19289164106760338aba82b3061c0c4819d02b2043408593bd138e20040c5897f0ffe0d8c101859905b614e43718673217619d407689c3136e032c5848615160d14e6101859906d24cd436642db86d21b3a101c3690d9e080c0c4819d02b204340c681870216252c9de89c708ca08dc3748801031625fc3ff817d06d21b3431685390c9219344e489c10b5a0af4289855d0d621bc44fb832905b60d6a29cc3690d9a06240ce8159021a06340c3810b12964ef44e382370dd2062c4bf817d0b2a0dbc1b189b506020ad429c89f7266a0ca42f1835b0dfa18144d9821d00c242f401c842703fe26f40208a088a7306240c383690d9a18b440087ff0d62) (q (ReplayFast.packedGroup 6 0x5662ca836f0c4d04fe09e813300fe17942c9836d031a061c0be8189031604fc0848561021625644cc8a4702ba080c81886a520d228e42db815b148a4edc28886e921021e144e786f1055e15b42eb8158840704fc099813d021604240c3873d148d057609e8133027e04240c3810b148e281439e8133027a04fc0858187021206344ac8233148e01fc2f2859306da0624352815b02ba025401e803f141217fc51d415d830e06344ac836d0b261a940ad85b70316266411986f90dfa1c143a487850f06186c51f8a450b9a28e4288908882b711942318a450b9a28e209fc13d026601fc2f2859306da06340c4815b0ebe1a9409f8203276625440ae826708ca118c4f985cd13d1099e0c6818912a2273411982df012505760c6818912a2273411982b9030e26e41b685930d4a16dc2f2817d06d2055c0ae835113e61ba48408a2d0f0a1e1c384872b01e607040c8826704fa277a1a8c18d031625ea16fc18d031225444e6823306da164c35285b703161bf43c2861b12f627ca101c36d0b2604f43af86a50b6e04cc0c681870312062c08689af040625ec4e3426b830e06241b7836300c2085410f89b28407061c0c58189026604f4086897f031a252c11982b900fe179423290810f0a1e1c37e872b012a003c0e0413f826604f40ad836d0b261d7c35285b700fe179409f903104d606340c493b312a227cc10189e884d70db42c9813d0ebe1a942db813300fe17940c681870312062c086894b12fe271c4dd8203846e119484085110f0a1bf43a6809500220eea0adc18703124ed408689c8827f04f42c9836d031204fc4fa875f20d104fe09e81330b260db40c38189021a27243979068827b04f4514813e8293055c0af909d01f104fe0c4813d027e01840c389c5031a254c031896b13b5050e28982bd0e7d050638280f8827f04fc0c4813d13e204cc0c389c5064e062c4c8818d12a605f41b481430d4e0b7c365853b13ee1b941358140828704fc0c4813d13e2061c4e28327031a254c03f859306da05f404986fd0286056c10186a1029243a436089e3152e0c041ad415b8312063409e8953027e061c4e2818b13220db41b190a7018a031c15089e6828706240c6813d12a604fc04986f50f2e1bf44f88187138a0c9c0c58991026619440a18203214e031c064815b13ce27f436c867713ed050e0c4813d13e2061c4e28327103a207c03f817d029215fc1ad8303060227544f185f70286198c1a8457f831204f440e881f026601fc0c386e5152e27dc2ef86af06a3199c2d641498316062409e8991055e0ad44f3814913c5050610182bd274904fe0c4813d13e2061c0c689530266050403f413d826604f41a8857f05ca04fa2bfc18d030e04cc09e810712c601fc0c486e913ae17e42fd8a4d00be00fc5484351831a061c099813d020e258c03f8189045e08dc4ff8a08827f061c099813d020e0c149d6817d03120da409f857f0a0e1434289851114ae29541018a4b21164f0c4fb9141243e1a9c32386ca827f061c099813d020e4eb409f82af057a0ad451b820314660526512814380fe164c1b490e90c924e0c365413f831a061c099813d020e258c18293ad02fa0d6c38489cf028605241a88745027e03ea1a8c133027a041c0c38351149510fe2e8862686a301840c38133027a041c424884b00fe06242ca8363087e2944227839f0742295c2b989f702c325d4370414982fa04f418281430e821bbc0c681870266041c4b1807f0312024401e803f141217fc4fc4143831a061c099813d020e258c03f81890283117c23289f90bf2275a09ec18b135a0d4410185130dce052409e818d12f2061c521813302fa0504545823708ca05840a14141830e290c47088e3026601fc0c4859506de0d8c0a0833513ee189c37090e30dc51616318902c8283062c4d683510406144c0a48141027a06344bc807f02fa16541b785850b1316dc31345858dce1a543c985fb228208bc53443518292050409e818d12f2062c099807f0bca164c1b6817d16ce0d4454a86a50b6e28b4545906912f50d460998b67029204f40c68979031626b40c38a4300fe05f40c486c10a7627dc37287171516050c2868647151105260c589ad057a0ad41018a7d0c92062c4d682bd04060abc0ac88e111c601fc2c983690cca1b2a0a0c18b135a2384471807f0b260da431b86cb02820abc15e81590cca080a0a0c3690c6e062c4d6836d028202dc0a44141831a25e40a08a69045e04f40c589ad026605f41a885890b0a144c86a82030e2a2d9c1ad4351831a25e40a08a69007a08bc0c589ad06a2161c8544351831a25e40c589ad028229a401e813d2131050631b8140829309dc53e4141827a06344bc818b135a01fc2fd85ff15162a1401f856702821c4c0a48351016e29f21a8c36d06d209da0a0c18d12f2119403f85e50b2a1bbc3aa90bd0816018421c83df089a2a1a09ec13300fe0d441a9830b02820c2409e8a6914fa17ec545818d12f211940c589ad00fe17942c9809521521bf428685130f0a2a24101861b0b6e4e3a516c23708ca407a514c189031a254c4f8813300fe08bc11b89d513ff17ec4eb49fb88ca428c84049e588be00fc3b7875308151cf60c3813300fe1b04397875f021215849d986370c8e192451f8a2d0a1a02e415a873c8ebf04cc39793b300fe1b0431b81890c8e) (ReplayFast.packedGroup 6 0x94a4f6c261257d27ae107929693d30bb47ee466d8cda016a31fc6870c7d26de0db8fe692f726dc4bd8cfa936f12ac4db49e784c649a24f2c0af18a9278e1ce89db885a447c1fc49d78a961abc9ba83f893ab098c95f49d389e60eaa4e7c2e91ff5273634d867a9377155c01d49b985d6094a4dbc4b118c926d600b82de935b152c3b6937692f712ac2568c6692f3060c9d141438306050a4bac185145919160c1864492e71484977496782fe41823bbc5670eed1d2e016874a92c7060c7f049538ada25ca0acc32302b12546017939e91c706149a8484b86e64cc240fc30125f5207686e83f48543119c150480f85824d5a3cac18f26f91e3615a92fc8f0f1154811407f8a2601fa3c1c5af12cd1d7e2f0938a8e8f0f4c9b9473f8a264d3239ec03326c91cce05792b48e5f00bc9bc4717805e4cfa389c2c325f11abe2f193048ccf079c0e9466586f21e32331c33f0e8d17de1a093928baf0c6c9c845c980664d9a2bfc3490dbd15be1a4817a8a770b44975438d86e60e3229ac51926050e7e16892f0872b14ac264849e870f002c01180ad06a30b3408142e588da02aa16fc01518b10b6e20a90b6854311a41c5427d86c20dac14e42678ac6102a101c4d90735058628785b90d25057611c821682b707d40d0415986020aac3a0414999c610cc677413f86d60d9c139413d81f20a5c399870082671664207838b08d20fd203fc2bd0d2500ee0c38189026605644fb813d00760434085807f027e15a44e181490ffe20044ba853a82930d8c33986e2827f04cc01d82e5030e0624099815913ee04fc09e803b0216062c086897f057a144c3ff818d12962004373807f0bca164c0be859506c6056c0ae8a09060605242af855d137a27042fc89c7145a16dc2dc89bb0dc21b8c1c389750b660f720a4c17d0292163a0aec189031a061c4a5817d02ba163c22f8465137a17f44e3415d830e06240b0415b827e04cc09e803b0216061c0c58189021a25fc15e818d12961b9c03f817d02b628240ae81618abe17fc4de415d826606240c3813d007604340be813f0dce042c0c6894b031625fc15e815b1412144c03f85e506da0dbc0a487730f0217ec4e3823713f605843a285b7135e0c0483e89b482b70c0c117914082b300ec194813d0ada1aa409f81330216061c0c58189021a25fc15e818d12961b9c03f85e50b2605f42ca81590abe15744de89c10bf217fc4e38a09046e0c0c51691410b6e16e43d189bb0db20e1c301865307ba26fc1cf89c282b301fc099813d0076042c0868149065215b4354813f030e062c0c4897f057a144c373836d02fa0d8c3a1858f0f2e41fc36c86510caa26dc07c80c5054105260c4818d030e252c22f8465137a17e44e3403b827e1b9c09e813300fe06340c3817d03124ecc28982bd00761b040a481090ac2256429d89f70ada056c0ae8159045e17ec504415b827a061c0c4813300fe00ec3608149021220d441b853b13ee15b40c689590ac218dc09f93b30a261b9c2f2817d1472056c1fd845f007e279437885430a7e0f843c88ab5173a28f49a6805f0c5e0e542fb85ad07422e3a0adc13d026605240848187031201fc01d86c10a7627dc2b68561027e4ecc15e85130dce28ec2fc8159830e06344ac817d148a4edc1014149830e0624099807f027a26e42b7818d12a204fc9d982bd0a261b9c0be815902b627cc0a4822f0bf6274a0a4c18902fa4ecc0c68951030e26e42b7815b13e60b6c0a4415b846e11940a44159831204cc03f803b0d8204f49d9855d0a6a27b432689df01762be201dc13f026604f49d982bd0a261b9c03f818d02fa06240ad856f021225440ac89f3046e119401d89d30292157c2ff89ea807701fc099813d04ce056c08481890abe27ac2ae89ed031a25440ac89f308ca08dc09f93b3057a144c2f2827d02ae03e438386ef0076025213ec18d0312254423282370b26024c37e8785210216e4263838713d1099e0c68189027a04cc0ad810912a205644f98465046e15bc09f93b3057a144c373817d029105660c4813d0266056c084856f027e4ecc28986e700fe05f41a881590b1e1bfc2fd89d304ce06340c48951045e010404a4159827a04cc0ad8109031209f44e6818d12a2118c4f485d102b109f603f8133027a04241a8818d031225442b7813f27660af428986e702fa09f416f43518312157c13342df846605260a4858f0dfe024a16dc18d0312254413ec45f04cf17e44f5415b80fe06340c3895905b6061c0ad8a05031a256409f813d026601fc13e93b3030e06344ac8233031226e441b8835057a144c2f2836906c6203c3c386cb0d5e05845228159205a16bc37141618b7642020adc187106e20d40c68959026601fc0c4859506de056c9db822f141217f451d845f04ce0584313415b830e06344ac807f02b60b6e133827d88be119451d85f91489099e099813d030e06244fb856d1372158409f93b30dce01fc2c9836d06d20d8c0c586cb0bbe4e0c35f863505b61e5406282a109f24ab20aec46302b9056e09e8187031226e42b08837106a06344ac813f02664ecc15e85130dce01fc2f2817d02b6099c2db816113f629120b0c3630b920582133c187031226e40c689590b2a0dbc13386271489099e0be820388ca0576407858e82b7061c41b8835027a01fc1b1856914821b8c370867312e9))) (q (ReplayFast.packedGroup 6 0x344c9db94131b2a4d94062918ca8274e4c6898ea2a7270054689939325be3594927940aa72700546899413274645849c95413a78e3ad28c6c1c9079a463452b540ba67e38c291fc4c10c9d46361cf85da9a274edc00a8d130b62355491f8d67249e3502689c015015e4edc2f28d13002a02c48c694131a3946362f2918d283a00542018007001244ac69b8d49281634d2a0ec015276e50746b3518d802a02bc9db85e5231a344e9a684031a25463600a93b70bca463469b84031acd463600a85e5283e100c69e83ff231a479aa0fc015276e50766a0924f1aa9506e1748e4ea83309943205415851a462aa05c28d212d4ed634093b50cf54ede00a93b72816196c6a9540d80223052a05d3b7281300549a68eb5267e38c4a038ea2a76f0054a0594090162505405793b7281a4584684540d8b664584a06540f80222ef29dbc0af000e0024895940f0c2a4edca0c93651a12501468c54198c2a4edc0578007001244aca079419036244dc1d783a9085a182c3698d5b278e35b2a0cc1a304ae26e4a06cd4b280235b2a05c015281602bca06941787fe47eaa0ad2df28273484a08d24f26b1503e6b78d5d249e346aa06cd0f1ac6493c6a8540b802a50269a68d350162347469b940785ce444a138c2710349493e146924e94b7178c52d540585d63ff2a01cdbb051a3932a00c20f23b14ffe148903aa257178c89553b78c6613b49db53fd9dda02c471c53fb9a1a02bc6bf53f9802638b29fbc2651dad050e3738142a7074e0c6e753f385ce3f749f953f5802e4d329f9c1d70426325a9f8c30d04ed4fbe0088c00a7db0a546b653eb85ce4ac29f4c0151aad4236349908d07714f9e0f181d2a7cb076480353e3950a0f1c2cb53e1a2722ef29efc4ed02414f762228596a7b715443b64387870e00929ecc36103f54f5e1069296a7ab15441fb53d38c2a338a9dbc3ab276e04821c2c4c90a560eac1fb83af07f60e129e8c011173d4f3e23e819ea79b120c264918d02414f2e29f83e2a7934efc6a853c785ce3f729e2c4e727870f2c1d553bf851a445a9dec68909ae197a996d349088e172499653b7875e10b42e0860b0d0e1b4433d53b586861b829d9c29112c94ec61e493af89ce0eaa9d6ceb5015e37029d5c5550d7d4ea600a926ea74f00547154d038026340a9d2cded015a39529d1c10516210b1616286a4a7430cec0bb539f8026342a9c9cd65015e34229c8d391016202bc6d553919c6202b46e4538f9c6602c4773538b9d8602bc6e140bf817e04429c1c0ad1c6d4df66e180ad1c554de66e380ad1c5d4dce3aa8772a6cf342c0578d74a6cb341c0578d52a47f48fc6ca5081a102341a9b0c10501654d666a980b11a3d44ce0aa9132a6af14fc57c53519a5602c46ca4db9a6a202c40578db8a6a33a1c0568e16a69f01fc85280f8a69b34140578d3ea67f02c469f533d9dd202c471a52dfa67a4b7c0578d02a67b041405892de8ebb1d7425953359a4e02b46875331802e00445ff5305802a00445dc5303802a00445e252fd802e422a97dc01117bd4be600a8d3ca5e300440d452ef801a35d2975c00d1a7d4b1607892c4a5bf34440568d28a5972f1c0578bb6a21b10b488652c5875e009a95fc00d1abd4ad600792ad80262efa90fc00f243d49be8748bfaa477004c5e452339d5e003c61050e9801e43a290fc0131781461e00b8a749f2309a47c850eb802e2fe2874c00d1a71438e011802721bb091c17250a9a15200440068d0aa1532f5c00a8bb6a14f429c008800d1af5429e61c801517a1428e2a082eb0d55427601090e1004d422e00880151775422625684ab179942060568d1ea0fb2edc0568bb8a0d309845e650678ece1522830c2e91ff1417e71590318026348a812c51d0a424b22811c26513e1407e00b8eb49fcf083483a4fe1971e3aba6c5c01722ed34be00b91dc9a2b1abc7274cfb802a3592677d2351d85332e00b923a973b15441fc4b93802e2e3a5c8c0b124652e3e0098d5e96cf0fec96f839896ab12e424b468b885a1a2a596c1e315f52cae73682e71ecd2b660db8ad89643025c0104b11818a02ca583cd09015a348257dc2e703a92be668280ad1a392b6614681ac81a7345c0568d2e819f033c06982af01f52a5654a8e28956b38cc0568dca954734b40568d14952f344c0568d2a952b02b46e04a9384c20942548c2eb1ff52a360098d8a9517005c6b94a85812e2a12544c35d06c22a1e0fd8a5c950b4b241a8c35100492a0e52f8020950308f41b84a7d8002025c7f6808514f30d140bb4a75802a3412534c4d50735298600b8a6085bf0b7c64d49b5936a326c530c01318bd297e0818525004929760a7805694b700bc521859708820fd252cc2450496016a52bc3cd004d294e18a81fa94a30b2c3524a4f8312063402b44c78a2a131a526c30d04e9292e82f805c883f107c524c0a500b5291e1ec8024948b0d1c33e4a438826165a520c6890cbd28f61af817a946f0c440a74a3385220942518c2e71ff528b61ff91de94534e042cb4a258b22131a4d1ca79145603244d149a9991610cc6444997932e28c406389a8941331cc1738c6c932f03340658996940b016418d805a93ff131c24d49fd886633c24fdc34502f527d64fa8c6704c2332a4fcc3470dc127de379879283ef07dc0f7837093eb098c1348c5c93e7146c01349f185ce) (q (ReplayFast.packedGroup 6 0x6c426640d3802e034c1f780c526c229ca1f7c0d327ea0fbc069c015002e034a4b2c2c1053d09561a486e281a725940698255231a50046a3518d95f245b68008d469a27009c0118247039d2f46309860e964f0024003868a92cb005406980171a691a2e2ef90528cc31a2c68d426d83b21802069c01501a619842d88bd107be095492780c503224d846aa826d1ab5034e00a866117a209545938965019e41dc2cc8001088e0fe42959161015a3fdc551828f207640340698d32964f09545938965a0ee45847fb868d12c92c9e06782550cc22c9c83b859917a2000422383f90a564d846894da187960e9a689cff7051e40ec8068d1b01a71b040694b279bc238848008aa28e5b055c10a8a188d1b0a3c7ff4661964e493c00a8d13164d09b626b8291252a4ef491482512076197c25382d70d1a121c330826d0ada419c3964b27802a2c9c6d08bd122c20a3c0678aa30bc24cb47ff89649b4300545e88255164e36842f0932d1fee31a4844c2e7202d368606780151b412c9e00a907696132c240568b26a0ef45848404bd184aa2f4483b859b0b62493c00a8d5b1aaa135c1489295277a094432f84a104ae1a1c3278d58a0ef41dc9278bd0a0ef00546898bd09b47100460c4d1384aa033c6ad8d571a2603646aa4d13852200249de903b1ab247c46ae4bd1802a2f4252bce43015a376a06cd18d23f2072406c8a5697a309545e88d13070714fc8c783830909344e7fb9255210125de4bb81a497a3458499a4aeb8aaa00ea12ac01504a91c5e31591dc84ab095406293610e2e095400b8a73a822502a4ddc00103ea056c00e805a8e2f16cc12a8017137600445e88a73278a41dc0c68a9d0e2e2b72539c5b304aa005c003800917a216b43188aeb1a2629cc6d1842d26364f226d1d0950241344e2d98255000e00245e885ad0c5612ac4bd8fe71ab12bae2d980170022001c00485ad0c5618c40628a731b46121429e8aeb1a262f126d1c4ab1b4541de2d9800120ba0ea487883f4a0bb11042cb4da3a1122bdc6894bd184aa005c2d989bb0b0a29cc2f093bf17a23542689c5b31a252f4629e916c94e735249278d5c9377033c6a1924f1aad1c460d8815a883f16cc9da4255802e005412a934d07df458496f425587de001c2d980090b5a18c43158011002e0054388841f04aa001c2d980090b5a18c40678d4917a2368c9ad825713e1107e0088017002a001c2d9800907de16b4318862b019e0dec57c8aa3278a26ec056907d098a34cc20f855b20ed26ee0678aa315f229cc83e841f800207d420f841920ba0172388d0811ab212ac0f98d5c87df00544dd942307de005400b93cd04ab0bac2a08015002e004412a900d090a0a0425381110e22094a9e6d1611a910fbea11801513760414067942525da10b41f793cca84b00549b089baa847005c00a89bb019e177c8b08d42937716cc0678aa30b0a178499a89bb015a4bb4699941d885a4c6a4ddc5b32102033c55185851375505e3b084dca82709844dc516da2da498283bc0ad1a4e034c29e84ab04f641da2c2c009000e1612539ca73002a4cd4069853d201929ce00a8d1a9377005410781d705d2346a1f7c4470bc20fbc7a98cb904f6086c17382130a8229ca17cc36306d20be44dd54038a7e3cea9e6c0151aba35442a083e8a7974c2c0d243ad875a1a42067c017019d4ede1098cbea40f0a44a015205851a0a447a151dd89824eda8ccc2ed0d5944ce175922892cb31540568c568d1702b469944378d2e1e0c2ed824923ad0e1618c8272819f00544b28d3712ca0e1406785b10b66166c2cc84371a8e00046a08615240e34f469a8ffd24d20b5417582571a9244cc242852b07f21a2c35f5133894212ac6a2864f0d0e17041be85e892cb00544b290638cb6352a4b2d161070b005406785b30b36166421b838515f234dc69a8d4709ae0a447fe82d520c625946a44ff79a6202b468c4385886e033c2d985b10b3616641c28ff7233244cca008d4aa267033c2d99132a333493c6ad84d7252a128425591dc9fef00045839081152e083c30a904d283a10b49a483f907f614ac8cc8487075e3fda1c2c437019e16cc2cd847d070a44cc26b9295090e128425591dd1ac6067c29e8d6ea3bb493c148865f1ab209448bec68722f944ce32d8d5a870b033c2d89335282e2a5a067c385019e4772201ce39015a3742067c437070a100c0674adf8bc60fe256dd1611a95100e00a8adb0bca100c6aa4adb8002185456d842d088e4e5462d4adb875204841d784c92332504c24344a3802a2c1a067c437070a033c21783ff0946481c84084ad2799128e00a842f018a46341ff8d550c2a47342169205233110be00a8d50819f033c00a8d3d15f20ffc9e5843687c7374c0568e3a819f005469e83ff019e19c462c40cf886e0ffc1f193cd0a5a14dc23f84a300022b6c56f91cd085a10bc2c7907f0022033c8998bbaa84318ac9db541f8ba640ca379c6f30f4550760d581af03620a3c0d081d9203231f40568c92a82714ac1fd83f2a7c7178c81753b78d2e193a9abc5c9054e4d22689d3c527c50e1632d80151a262be400a8d37086e4d5c1c290a31a910e1600480070002178c2d6862d1a8a12ac241838509094e4e34b867aa6af005421b8d131a7a0ffc9ab83e29a2700549df8d36886f4edc68993930b6210da9c9d393002a) (ReplayFast.packedGroup 6 0x4741a0818302fa0d9c188924702f2045c3ed417d823a25244ab87e7008e0d040c1817d12b205441b881170faa1f6411e823b004125264ab87e7008e04741b58365058242744a48959823205424a4c021128f01d403881830fb71f543ecc7db0fb2002a4a2c947128a07444a449578fce011c08e834102fa0c6ca33880f86d6203c0fc47e7823a0d043f34793837e1cac3c94943954a2d140f08ab0808f04741a080470fcf0b0c3efc0db0539011e08e834103060614023809700561e9c3d2800b01c204540bb411f84760862023c11d068205f408f80a3008e0dc40a58178808f047408f80a328d2011c027834103061f7c08a87d50fce002c10b87da8fcf41543ec47df81460d040c1817301c2491c3ea87db289e1f663ec81d10fb91f6e3ed81d10fbd1f563f287e70015047e08e8341030605f40c2946f0042251482c894703a251a44a4411d8306047c0bf8185128646140278993012e51d43ea87d3023a51c44cc4837867e2a02417c4730849047e08f91849057090c0fc47ad88fe151a08fd47505861e2c4ad811f030a05fc41587ab0f5a42c408e8a5f12b2198c0e88956905751d4161878b12b6047c0a5817d02fe006c051805120ae0dc419f882b106e0744417482b82fe287450f802d058609fc4158a230a42040c06b90b128ee25560e8882c905712841be838915ca030c5ae411f805a06140bf8955105220ac508801b00a242c4860800b1416283408f92591426283c1c48b7a92b751d4016878b058606140bf8055009e25743d587ad12c242c408185250a42256c1c48af512be0df45808b7109ae13545bf8b6d0b660eaa41dc8391076002a50eca3903a22872511ca3f03a2288a50fca1f03a228ea552c1e303ce2a92a3bc835106e002aa3ac31f029d087611e821ca8e3060c0bf947103a22652a39c05102a151c60c2817f0306250c11e9246a89f025ca27546f80420b04a33544f868242b40b9507b8a7e043a5ccc479289d2dee1be847f16e12bd61bc907a95db2bd45b88aed09622e6257acaf515ca12bc5bd4af5895612b457a546d83860682a35c31704e5519e18d83710482519a8aec24122b951a608c8311204d519e1218020a8cb0c5c0a949a38662059a4cbc99713453e7e7cf853f0a823e9a7cfcfaf0a863e7a81ad0351c7638c429e8e2ea06b40d42a185411db9518e81c8dd0a7374e6c2275403a8063d1472285431e65500ea0185410a7a390aa01d4031c9d51861f58558a8bf17f492b545da4ba3c6478f84af1a994976a2e925d1aa5517625884ad1e81516e27e84f90a2e0ea2a2cc177010551561809454a8af11e4313545585661ceaa29c367029d514603b8174a89f092c055544d8c5e1272a25c33f047e0dc2a24c601063a1b2aa23c62f0976126aa22c59b0b32127424f94438a2a28a2a20c341053d50fe13d82f7067604c2a1ec30d04e550ee13c88a8a87322b44588393116950de0f48878a43b167c90e5435882e0e2aa19d3810855501e2d885b31de910de2d7843692f30cb44bc49758dd225d24b3c6e512cd44ae1bb912a81b316c406c49d78bc6275a4d6c6351359285e0178a169097212c1c753c58b664f129d8c5b1276143a600890e8a05f00d48174b9d806a2e724e9c5b313a54fce04b8024a32f0ddc8cb4ff786ee00cc7fb53e3859209d2972c0151aa936269e483831b12501c217520186ea3f926c4d2e52402063c6c4837509464aaa972c01125ca4f1c1c18c12a5cb00446c48375094648040c7800b00664f1c9f58ba4a403005c6c480112402128c9728383266b4f1c75052e586ea00bc005859f0b4a4cb49f95201a78e2fda894c0151779445690081a49b13005ca038d88a1030ddc9f1507d831e2a3a83bc241063a07fa829c30f05e93fde88a932c97a3178c8294b67831e40b256ec01515b92a8e9e38e9e952f4f1c65f4a73888e0482266c0111745128e00a84cd14e6128c83b9129266a47c47fb44cd899a29cc25190772252005499a8a97145b10cc94744cd8012001c2668a2d0cc10fbe5e883ee945b44a483b84a314e613342ef8015266a28b45514a73a0ee44a453980152799128e5b3912920ee128a5b3c01520ee44a4840912920ee005c57c8a73279a1334008907d14962a8c5b392551fed2d9e2f18009000e00043308a9707662d9a8eec3db25c941de00a90771a96196c8ee4a4b8002292a8eec01523ba41de00a9076a86310b41ce5077802e44a49ea9077002e196c9ea43ef87320fbc0d553d585ce3f7469a4b6796ce4b6a894c01514e644a4a19502f8bc64f525cec5e3173936268b08e9e960f083c0d585bd0c1d19862d7902e899b13345838d89002a19826c4d3c914e63624583c4cd14e60054a188b0728674f246b05431899a005c00a912915f2456e174915aa253005400b8a73279234ec9278d4ea24344a489081a2a85f38b40568dc4a85b1454340542b88e25092a14c3af14d1509e2ed9425849218929e6cd25015a3432266c4cd279a00546b753cd899a005c00a93cc9b1300546c444cda1461332a11c4d52235504625681f2a817458469a50bb8bc242ea9fac0151ac14f2626a8483070229a29b0c1c902b54b7e26a8fdea3e310cc8074a7388fa29ca8eec0171a6d463600a8d6c94971db420c81f514964d6a831c62b0d2e107a539c0d3099b005400b90631a6d034e00a80d287df))))) (q (q (q (ReplayFast.packedGroup 6 0x25061b4836d04ee164c261818d0316203c25684af16fa1c3c5c6480f830e06244f08a2f020e094a3a7c74f170d2006591818906d20d8c0c582f505ce269453d80b913bd1d3e3a7818b031a1c3a3f3c2f9030e06241b483630e960bdc01a812e8fbf458c2f1848e8fb3061c0c580e704fe2d643ccc18d0316400c010477fa1020a923a7caef002a2dca3a6c63116cd0e96109911084031d345824089840207648cd818d030e1654224836f06c6086404483a489f302b409842a5815e0a9224ad1df159d123e1b483630efd08061b1848f04020dbc10c81d9031a061c0c583a5092a0222247c4f90402076424780310749123e0ec836f06c608640c68187091d1d2e2a9874e8be7061c0c4836906c602c4967930c89f308041b7836304320dd43cc818d030e0da417a803b0ab2155431a8b6703fe13e4015808289f32b0c56393c7157512561d08022891f020c1d2d1c1158508062ca8061089a080497685b306da0da41b1829d074a1b8417b848f0d0a00ec2768552874b1654030844d040216cc1ba879906d20dbc31883a509da125427c8b6703fd13e6000802d0e95125610085b306ea18c40c6836906de062c24a85df03fe1c3c92f4495a4ea1e621d2c5b3024108062ca8061089a0dd43cc859306da0da41b787d90402189c92b85b10be649d4247862d0c6a13e41d285d12495123e0c3818906d20d8c17b803b0aa6156424a848f203604ba3ecd0b925720a961b48363015a1dfa100c3630dc6084c2ca8061089a0dbc10c836d030e062c15282011342288453580c7161a2bf41478afe8f330da41b781fb03f21f643b4420186da0d8c152818d030e10e43cc8b97040229ba3ecc18d25ce0db41b7818b07ae073c01047a7886610e4567474b8aaa1d2a3b4c7690f4d1f462ac874e8f4f2ce40098ae68eff0bd45754769802e2b72395c04d0e5300540088a9c809b0764026872903ea0dec92f8a17002a1caa3a7c03b06d20d8c17b472b86da0da41b78363156e406481447298e560da41b781fb08321ca23a6c67115711d2e2c9818706d216541b1803b0e960bd224ac36906c61252395c59506f60f7c212804d084607d41fd818d030e0dbc1b182190106005c3388abe892b02c424a82f500751ca600b8b408e4f0b34866472583864d0c01446758066022a2c6c6a32602162e28f849a8b1310f430843b98a36148424d4381871e0f721acccb3086632c21aac2ed05d238a20e0c35f06ba09ca0dfc34101d605d20bec0eb02ed04ae35a857e82530b24081412587161302038c377210901ae1f0855f00931dbc3b48548808f0124161804706821f7a023c06b008e06040c2817f1296027403d807081af0e4c1dc407b867e0862038c181008e05fc0248185129600644d7806b013e02743ff9399100216342c5835906aa26cc03889c70b1204a4328807b024a26fc039800b01ae0a8a03dc07b077104a60bf8181008e01240359399030a252c04b809f003226bc03889c70ffe2004161858d0b160d5409489bf00e6002c06b9259138204ac1dd837b06fa26f42fc842a8257035c3a68791025504a6023818102fe26cc0248185129600644d793990b1a162c1ac835502fa1e3c34989c9025201ee3a7872b00f504a61dc8129072619bc4e1417d8e4e01ea095c693073e2722094c125077216dc2df89c90a4e46ea092c2c30726270c06f90cc80e306040bf89b30b1a162c1ac83550b7a01c403dc20f037d01c62de87ff0e521d341dc8607072226fc30289cb06861b8422486e30cea4202035c049008e16341ac8181030a05fc035812512964e6400c8b99135e271c2de8071137e0b9499c8243136626c403d87250efe186c10981e7153101ee1ac8355037e070410681e1153101c60c2817f0302252c30189cb0686181c10e89b280d7012408e8049008e06040c2817f12964e6400c80a5014626bc03585b70b7a189c4e3406b8302011c0bf8049030a252c00c80a3273201ac0389247041e26ca038c18102fe26bc3ff8801058616342c5835906aa06fc394874d07760ee41c88451005e002c06b925907022702035c06b030205fc0238049023a1e2c4e1406b899201c40248047030205fc0929399137e0e4c566818502fe01ec0354125809204761a0811781b605ea038c0490586011c1d38121075e16cc9cc834101b60a92024c047030606040bf897f068201c4024817a80f708345a84049808e01c40c0818302fe25fc988898f06821f3c0c289410fa20384005807b1302090c02480ab05ca4384239898b074e261c0bc8989072600d40958b8307c2264203dc1830302011c3e787d102fe25fc0708071001606144a0807b08ee045c0558367047a260c0e889850252409a08bc1810306011c3e787d102fe25fc0388341216205e203dc1830302011c3e787d102fe25fc07080710016009c82c898303a241ac4c240718302060c02387cf030a25040bf897f0fa201c485681810306011c0bf897f06820a740c08183008e06144a0817f12fe01d44c1807b130207444c280710f9e1f441b28125204d01ee0c08183030a011c4a0809700f60d94407407b8302060c023817f12fe0d0414e4047823a011c03d8115029901ee023811d0682252408b807b02a205ac14e407b822e255c3f3811d03060614188817d0f4e1e944a2807b001505f64ab87e7128e047208bc9570fce) (ReplayFast.packedGroup 6 0x125205dc04d007606240c690c70112293c015903f0b2a0dbc1b18201042e113405d818716ae2c5421c815704262882100c04d007606240c690c7011206840d8904a809b01340068ae101761e641468ae2809b2aa405d804d0f322aa2026c28d155500ee026872900761cac2ca8201140e10aa100c04d0e521064247404d86d2165439484250076013401684230fa20db43b4935b0d8209da01dc7290b2a00ec2128089149e19e401585c9159500ee29c82010a5600ec16a802f244e293a100c4f9155a164c5b9818d03121dfc565874f163208043a5477f89f22ab40158a4f01122b9c0098a1716711d3e05d81570b932b9c030818703120dbc1b1818b042e2d3410689b3016a26522c9c4f9155a17243a78593011219e605d818d031240fc5278b19005619e23a7c5c9155a11f42aa818d03121d2e044903e8b2711f42c945c9955a17243a58aca8b2706240c389c5031626742c98ae7098202e452a45c9817617245b784d5090d1d2e0178a4f03b240645a64729831a0624394874b0e9e4314556474f8e5213e23a5c72905f214e2394c74b0e520be60c6818905f11d2e008818d0312431400a8a9c8cf3055c565453989f22ab2247c48f002213e60068ae6891f1ca45564201816214e205dc18d031202ec27c8a9f091e00bc044805f07f600ac05d8200891f02ec0c68189009a293c2478b028a73061c0c4854d006a04c227cc0bb001a2b5a247d0c7011110fe8728162854b06340c583d70045066e0db819a850f18bc24d40ed8872451205dc0ed054a02ec33c8b4884d71b8c9bb40ed81da00ec0c3818906d20d8c17a826b09f103b605d8187031603b4056874f16c60a1c29c8ac7091e03a2143c0bb01da02b43a7828716be2d8c044818d03121d2c3bf903f1556469c0d0859506de0fec202838b16d2177c21f86008eff03b4056874f011202ec59a818d031240fc0078aaa8e9f15342a887e6850f02ec0768287155614ac5b1840107cd123e26480bb2172430c5b04287805a0132076c0bb031a0624076848f050e00bc8638b5f009b06340c48a4f009a0162143c0bb15561d3c05d8aab01da2d942ab848f0a561dfc0f38b69082a0a1c1c7477f81762aac247836906de1dfc0ff8415071e1b044f7477f891e02ec58b818d030e0dbc1b18ae302761dfc019821901051dfe0c38189136206344a68ac712d6018c4e8474f80222d7a2f9c1e103a914e601885f285f3022402f40bb817603b6057836d030e0d8c0c580e701da03a2135c36906c64b8a10fc415071503b6278829e817702ec0768b9b0b260db41b484c304ee2bbc132821f100102ee05d853901da03142c9836d06d216541b7874f000e02b425184c304ee09ac2d786270efe12bc132880f14fe2c645928615071e0be4584477f8b26130c5739045071e0ebc5789369036244dc57982f9882a123a135c26b05f11d3e0c3818b01ce09fc05d89410f322b8205dc0ed01762d6c0568679830e062c073827f0f3102ee05d80ed0cf2061c0c580e906d20d8c26482f5223e00ea33cc5930946130c57b8b7d071e0fec33c91df172919e60c68189218e251a076c0ed043f02ec10f8b590316061c05680e704fe06341b7836304323ffc56980310105087e0c3818b015a039c07484c904fe252c01a87991fbe2d5a076c0bb0316061c10f80ed09920e6c0c6818b26c5087e13f821f06da06341b7818b0042008c1eb81cf05f206340c4836906de123c86386c103fe445229cc0bb072214e210fc18b030e0be410f80e909920da41b182f5007614ac24387d884d74204247421f81760e4413585390b5e087a29cc59306da061c1b1818b09ea0a7c076426b8b2602ec1c8818d0b2a062c1ee8022843f001c3bf40bb8e9e02ec29c8007001202b425182f9043e09ac2d989d309e61f7c59383af16f24da40d88679226e2dd233cc697278240f2135c21f0e9e14e4056818d03161c3c2518b81163240045a6421f8a7202b417c874f0946001c00080bb06da061c1b1818b15d22c745b789490cf203b414f8187163a06342ca836f06c616bc5c4826b170a1554224853f010a2b3c10f87a712e119e62c9818d030e165427a85af171209ac5c28449010a1e9c8a2426b831a061c0c490c7155e04ec135936b010610b4102904d0d822e2a135cb53031a06242ca836f06c62b3c227821f042a09ac4a7806513b114e60c3818b01ce255c1bb853901761d3c1b6818706d2062c4ac862b01d2132433c866f12960be42f1914f04e62514250864e92b30db41b1829e92af4ae429c874f030e062c4ab84c901d1255e5c2894b21a22c7229cd2b915d202ec2c981870316000c00287e701ce03a427a86790a722e144ab8b8b0bbe2a3a29ccb53000606241b4836f06c601c4019802f163a2b3c17a9247155e0b9c106853892af255c00a8b6e92af000c4a48031251a2b3a4a5c1870312447c09849498fbe0be24a2c1870316425407440bb8e9e02ec57492b9031a062c251870f15cd02ee05d894504c209945a38b8d22ae251e0068ab2928b02b40c3818b01ce09fc1284941830e062c96880e881770da41b682770b26130c3a78189031602ec5948265095e278405a89a68177164c261874f030e0da41b1818b128209945c680bb016e03044cd810705ea26aa05dc2650b26130c0c4818b128a02ec4c649458b26130c25690b316f9)) (q (ReplayFast.packedGroup 6 0x9949344b83884242425c0c35d06ce085a5bfc6330936138c1004b7d881e2b8a5bdc13902620c440a94b798a9a01c420785a9093e12542404b75a3de106410f82a1071e2dce28e820096e31a242e34b6f857e0a7c1ae827496db009c92c904496d32aec14c868096cf04c457e813696cb0d9c1b5827496c713a49e14b618fb212725afd38904012d762a5849c96b70d240bb4b0d8ae62c3257ac57315e92d6612482c106c52d5e0ff8b6703f1161e03183310afa161c94d46fb8306159405c86fa96a701dc2b747938b761e4c4ab4b51865a15e40b44b4d95562b4c6834b49868e1b7a5a3d3850c012d160098e9e96834fe469246f986260d8a1abc6f90dde1c143b9835701f12ce616783628ba309242e89324966b14241be84b4965317348194b2787a64112592c6470d492c8e34d8200963b1acc36f87830d912c661b3835d0dc21b143124b17864e059a58ac5f90c492c3632986d8961317e493282930855260e4c18bdf03ce38d2582c0630452024a581c0c714df0abc07c450b8a1629ba2b4c47f0ad24eea580c579213d2bfe08385750eed2bf619d817a850f318466884ad096233841438ce6869f036c0bb434d869e0d349614af78a4e0b443504af58cb21b62579c66923892546232895095e32bc476a81e717f92bc60f181e11879269e15a89a695df43945734aeb8a360802574c467208d2b9e06480f895cb473c3af8369043d2b8e25b820095c3105c24747a7852a136406844998f4e4e0427784470efe126256ec52315af11a41004abb859e0b4455d8acb04012b4e148904095a30dac3134acf912e246c302891e955f169400183f912322abc66147db800e000c3ed4acd8432021a565c02108ee009a563cc971ff632ea561c06706b12afe107888e95770b3c1688523004d2ae61478ab79bd6134c6f74ab39bee37441318e22956323bc23b87be955f233445b824f11c123ce286851111e52ab642a819310e12aae146828f1a312aa643e839311052a9655288c9018e2112552c0c9019620ca54fc81110360e4c40a4a9d817a02dc40b4a8f9bb237942698ddc950321d4027880a94cf0c14185830914cd0b86170857b05ce0ba4379c1650de61b6253fc6e9046a1cea53dc5750af624ca537c639056e1a42535c18f04e5296e0778a5581d20cdc0ee494d800e000c13d83391299290e1068a42949f0a344474a438872225a50fca1f1ba128a62d48007145128fe2cf83ab09d21d2a51dc13f031e070410c4a3985860d0c14f4a2f91920e4c4604a298a3a145c24d4a2388420e3a0f2c00701d207940774a21831e37440098d18943f005c7034a1d831e000c00c82cd01fe073c1008241142f119c02d4a13818202f43e749bf937e21ca508c18f05920e12507c007000623840849476941b167c23784710ba9282e0c78d371a6a4efc682486b90d621b42dc885c940f24741c988fa837f06fc0bc49ef86260bda4f0ceb91df209946a149df91d2182444849d99c6e099468e49d78afe0d242788176934b063c4d249c9831e27224e9c2651a7127466a181e7177527261aa89c8939745cc7618eeb096234fa4e4c18f1d7a0b9c71d49c785ce0ba44e2c0131a65270e1348bbe8f2b17940f484050f2927062a189bc937f21fc0608804937b0bb447049b380060e3c02e8c3518a212c45e5430f831e090418749b1831e0c3e18781f8935f000c00c8058935726ac13082691f1926ae6cd82631acd269e05e80fa8bf70c740c785fb134b09140fd49a1934209847c849a19ad2098c6cf499d9ade098c6d3499b843222324ccc20f10e126560038003287d264e0c991c0932308e410c498f83c230624c6c00324d9262e4c58c2d05ce2fd24c5c2ed05d22f8a4c4c18f03c62fec1ff8bfe930f0b9c613471586b61c540a24985902e0df4409498383c2078c5f7498190fe01144814771807a00fc43d475d8ad211fc280875d0ee125fe03b844c92e315ac4b5c45500d525860c781e11d8e1004770495f831e257661a8017180904fe0c7813e92b7345c6ac828d1ad525662cf93c292af0aec2dd869292a308dc049494f82d603a24a6c13112970c4417b460d8c2a18324a4d4312551251e2338945879e0e2a4a0c38b08ce1202476c559093d23ae31784bb1001212e1ba818f24d6072406c9093106f0f34012481d8a2a13d2407c5e3265920062ca849a8fcf23ac47685ac807700ec41b47df8076512a3ecc03b28851f4601d8a288f4f00eca224799807647223bfc03b27351da601d94668e9f00ec82e474b80764f72395c03b14b51ca601d89d68cf300ec52141f7807607da2fec03b2719172601d895083d700ec0f541ed807607b22cbc03b26a90a9e01d82a68b2b00ec425459380764dd229cc03b261d13e601d9306892b00ec883448f80762072240c03b23950e8601d924886e300ec8c4436f807643c21b6c03b21bd0da601d904286c700ec1b842f9877a0a96207838a84db00ec8e483a6840300ec2cb418d8342068c1c590450bfa17642ee85af0a3e192c16586a0831710f4109939503a6184c136418980760f0c27783a7075606248228467096e165a0c4c3a10715061e276927c8177178c98c854b00020fe2044d1b109010136219911c8077013401d836d031a0dbc0c58021054a073a026c04d007606240c690c705f20fec0c58089149e00ac05d8ad10e1e) (q (ReplayFast.packedGroup 6 0x1a1481e8abb053a03a406286b90ca2000c35384dd00864eec2b9857d028e1944353833522e6041c3d088d90e4218240b4889100c2086a2bec6a70ca203149dd857309ba001c07480030de6051ea3b83290db21e7c377883f0006007c00d88270f56021422d82330436024c033882c8087194435c859f0b521a1481e8abb053a031435384dd000e03a429388510d7223a40838327060a167c2d48685207a2aec14e80c5126615d40b2871b20420dbc48785670086051a26ec57d12662144474891f11fa15d419381070726140c0b284dd0ec61c722bec57d2776160446a928b10714eee42288df2517041c3794581800e000c281858128ee20fc194839325161b622c0c5030de645cc083879d11b21d8c1c984dc8afb15f42c085730aee4eec47a53dd8a060e4c22b93c1a82e1d0a4f0c83d121e1bce53d83350de526860c789a113c149ce2368024959f2b3c93986090c0e24f29ddc915107e247c2818966949b063c52645098a12140c4904a0f941e042c0838848a7371ba4373893aa733284432750a5a14a32d253bc32b065e29da9c9c47304014e360c7805310554dd619b829ea6e70d24045536b882208029b4c15509922a9406687e2a6c72094403860910294d562c884249fd308fc7f45343866e0a72999c51904014cb628c84f687bb148c1ee531189ae0a5446450a5990632b46388d89195d3e7600b8f9c88c308c4230861a80ff01fc28990a501ed0e9621e83a4a61f0f54822852100454c362d993de87e3178c2a583f0a60f2e8c0f38ca4a603105410f851d071d4b8e614826504c62eea970c66b26654b5624083aaa5a313b42d98add0755442e238945ea1071014706507d84264ada808c633093d26ee973842126b607d40ad801d0eb6017a2d0d09105260f5c93592510392014c014848f85924962245c18f25a2123c7f28c7117da375c2d08ddb091637644dd83fb232526ee968848f031e2fb46eb848b1bb23f9463885a11bb610d480845a1831e4b442478fe518e22fb46eb848b1bb200bc57284171bc242446ef84f984263e42247d2cf091637642479045075e402c9058dda891f12844dd8de120fa377c6ec800109f2376c8418417286a377424783af0c2a16642d085e30906132454785c10d0e4ed227cc9bb1bc2420c27c8ddca107063c86092e2a0fb42441eb926b03924b824ddd2e7084226ea27cc00108664a341f2928918e246841fd8205012e442c6d6448ba5a20f0c85b90b309f24b9ca1a83fb1bc2376c84192d51bca16cc9e2907d0916478296ac18f25aa36b48608ddd033e1ac46f35083a16642dc1e1818f0016420c025932924b2008a971cdad25ab45846ea4a4b805e063c525800aa5a30dcc967cbed1bad4b0e69786178c2e3a7295cc51f164d4a6e015809728b101ee11d807a831b07241eb818ca4eb153401a92af07e61684220849d0f32127a932c6c1084d3bae14a8ffe8317178420a818a94f3021453c80869c3300044754e059dd6099475a4d119a1a499468c44b18962345c70284ad1c3112c693a8d11096237fa94ccdcf1b820994682528b8f3a1d8c26e5275895e12ac685526987260194674526589a6344292fc37506ee01dc225524b80ea443a834c1850de125a632384be870325a4834838106ea0dcc1ee862704960092924c24b28ad25a6291852712d1472e13082691be92ee60078bb8a3130c648c451c98bf2108a59ac8bd116218244464ad1955a064c445860910f902de05b80b911650e061c0852704010e061c0818f1576269c313824b0041269e12481ce8be32aac68443818be20e0431346438a1a269a1c0cad120d20e041688642965311742b18b3495a30e045688b28a0d3092431342d18a4e0b4435142cf859e06940e743818b66189c310824b049217e483491bb0d32191c1c08024a363158c28487730eaa1de24b4c9690c4d41a6310862706d61b0435285230a7625a61248643849600a22f8d1b10be218c431383670c8625a436745f1a36217c431591bb0c4d35ae6b28d6b0956357a6cccd3f1b32098c6b24c29980e41a461451bb86ce1b2a621cc4303c62ffa8d8cad10d3e190e32185f18b5a17c431051af88ba2bb43bc856326e5469e35c86cca3130b2c3248274a2e70cd436c515588f2092c312511f8b2213da88ec471040144462f183f0a20f11141de83a6a1ff10cc8aa50f1881e080286fc5e3255250d480584690bf9431e10a904ca18b12eca2650b9806617f422191cea15b19f484ec33d0dc1424e019872896fb2d0c5be902ea11f166c327508588d211dc042507ba08a1e0c23885fca0d71854305505d88860fd282bc0ff01d5411e53483af235e4d12821c18102fe41ea820c521040140fe23990b6a053167c1d5938925e6080280dc4e10401400e21a928a9f2310f48264f8d80be4194a3a4f6388e6180204cc02b0131369e21a90ff071d367e2c8844a9b3700cc96a4d338b6613b4673c49b103f4e240f882008e7309847c384ad1ec50bbe180824f103e1ce4177435b845a0c1c1ad4cd181224a6458b4c518a4a14842c89045084907b61b181ed187b0c640d2478d867214e20a2c0b706121e348478144986b1acc81e4bf588ce08025f7c5230d412e6e8ff829323ce14544a38200972f0f042d884ed07552e560178728971b147ca164b8b87ae009a5c4c5af27252e1e20b90b6970b) (ReplayFast.packedGroup 6 0x1a9c422885107020a8c419832f15ea1e7438281b30fa62a942838a6e8367010c42882b310860e0426e8329108a1a9c1518833065e2bd43d186590dca123c418871b054620cc155818f161637946e8825d2282081c0ed81b3105a20a441382cd0f191c6e42282a3106619640c7828d1d561c361308b4c8653211415188330cb2001c6fb8aa50fa614843218f7309aa0ca435c920889bb2114353885100860e041518833065e2bd43d186590566210c37280070006063ca3b84dd154a1f4c247883106020aac1278b6b1e223aec8a081db036620a441385fb0032213411b87aa8c87167c5af44dd800e000ca3b82a31066063c6fb824f10621196326827887030acc4218851108a15cc02185a9000e169435380c503ca03bc074882d0586148419993750d7e4324295884f0ca61414586879d06b71d8c24284da8567214442280430b52001c2d284a109360acc35f884908fe0ca452a82a28653211400380ef106619647c48f43051a386a159c0070b52128424d88450a02214402180030d4e1ae4a3b83290566213c3298b0d0f3a1bb4382850b1062284407487d305462a9439f82bd1c3612bc07b42b390a2001c00186b928ee2114021818f15760d6c32c82b310650d6e0c791891062001c00186b928ee16a4250849b108a010c1ad80ef1066093c6fb8f89154a13543e98f7323fe0b421adc00700061ae4a3b818f1576010c159c2a3053e0794074835d06c220b457b86c103f604960e88828808716a40038003031e167c35386510d0a40f455d9189008604944228851106215cc37282b3108614041ad86b928ee0ca436c879d0f421c141c085270c861f4a1c0cbf5040220f4229846d0ac641a43d5435b8a0221442b985a90b4a1a9c35f884906260cdc17a855d08fe0a740828547018a4ee43b542b38086167c81e851f0c8e2fd456e820107162892092c0430b3e40f455d85a90d0a19442d580070d4e049419f829d018a03a4293838106b60acc5fa820104ce11944959049020a1bca232c00701d2149c55d864712e62c92159c6510b3e16a4342903d15760494003833f053a03a4293838106b603142d286a70d7e404418982f5020a1bcc159438188a608021adc59f0b521a1481e8abb024a0cfc14e80c502fe19442d286a706b61afc18982f50fbe04143798933127224f4280855d0dd215a21adc0070b52128424d859f207a1a1455d8125067e0a740748527018a29ec0bf80430ca21a9c35c8bf5040211ac1338555020a1bcc4f0893311d224f42b18501064e1ba494e42678886086a092ca7b0086063c2cf903d23122aec2d486850ca2001c00186a704ce0d7417f831f06260a7406280e90a4e2b741008bf50756114c236808308a24c64092871b11d222f4412892b064e041c2b280c10e19099e53d859f207a2aec2d486850ca2001c00186a706b6099c35c833705ea0a741b181050262031411186f3114e21bc1988b59048e059449e87cd0e3e018c23286ef012200e48c2426786b6167c81e804314f605fc32885a9000e000c2d2818f0d4e1afc56e83ab070208045fa845308d611b41c5808308a20f7c98c855112d24a0426e85b70d2e1b3c2f28601048207e401c87ff22e61e6c3cf87530dde1e043ba826711362c143e1477592161dd444a47ff927a23f4487892b0dd246c226ec0430b520804235845317ea167c81e8add15761a1432880070d4e137406280e905360d8c1208a1d02a21c6c49988e9127a222c487892b104a14043748afe8e371bcc38d88db020e205a38dc71b12ce1426280850911e91c6e2b28563102513762368abb031e09f494843818b3e2b741d5818f157616a434280070b4a164427f85270d36147c34c844901d20e0424d90450d9e0fac13e85e50c02073c0fc886f10ba218c42f80390dca46ba1adc59f008640f456e81b124e6167c81e81b115ba08042938026856724ac32384c280ab17fc02a81fc828f0eac2274043831e167c81e9189157616a434286510006169435380430d7e0c4c19b82f5053a041406281470116137459a817f14f61bcc48f88a7066201a40b287210e3621bc1598acf0bf6222c5688ac106b51c6e19b8b59159d051e001803b010a086a021c59f207a16a4342865100061a9c35c804306420d8419f808b028e1376428883f0c1220b20a3cabb031e051c0e785cf159d051e53d817f031e46240a388e9123e22f443788a7044e01a426e945521362c5c082810728ea209226ec18f1582264c562414782fe1b948b98797028e182411ac88d10aa1ffc11a822d114617ec438414791b222c44308897044e5152021c6b9031e167c81e9189157616a434286510d4e0a740628043028e05fc53d84dd0e361b9419a91730f421e5c390816900c2086c9b18b35063e0d8c11187ff0c122364a2a88608fff2244a2a88548e3723a445e882510de0c9c180831f05661c6c2fd87df0b011c6e48f817f127a29fc84d816900c201a410d88a689bb051c2cf903d15761a9c26e88e9104a0c7c1b1824104761606445857d83a2229a26eca7b0b3e16a43428abb053a031432886f3066a45cc08287a10e4205a4030905928ea4d8a0a3c18f0b3e40f48c48abb0b521a14328800700061a9ca3b884510a21ffc41883290ae60c7c36c83630f2e051c413824104762554414414784461b94194804728a9010e003859f0b52)))) (q (q (ReplayFast.packedGroup 6 0x237c02185a90b3e232434085468afb2aec25988df008616a42cf82c30592232434088b50a8f093c35984dd91be21140038003125a04e40868e5f1b5e0a5471e44b38d6a010a159d259124108261cf87f2836737048e58d088087063c0218209056606cc49984b30546232432a893109ba15168c488b489bb0a8c4648291031e0a3c38644b3836624cc021800709b909664538653114908d6474865311cd06ce1598209036629ec02185a9000e08d4151871b0c8615f43b186590eea096431b86b90d82191c24f88cd118e140423f855d0a8a1d6425980bd073e1f8a2a2c6a70ece15142a39001033e3cfa3bac6590e36190c55d818f287a22a23b1c2a30e36190c55d85a9000e234c14782910ec622f4526864b09360bf45474763831e1c363868dbe8afb0824021823505461c6c32182b3031e46242be88d311d2093c45e457d8412010c11a82a30e36190c2d482fd031e46240d980070cb20964323849b073e0a8c46388a926d21f8c05e8d1084b32aec15185a9000e2bdc3508bef26d2147c822849b0962231a11ac2b3041206cc53d8043000e063c06281e501de03a41619375053e0c841ae836104b21b040fd857d05a216043b19189046a22aa3b1c58104ae08d444889df0c0a23648eb88e4846b1b942db817f05ce059438f909b0dde1e043b1823510e2007c00c85cf11261ecc4518461045e118c0f380948ec70744304860510fa475c44345818b0223a22bec7750ec6194c2be88e88ec7239c0e888a484b30824021800701d22bdc077818f16de20a4161829f06ba1b3c12c82b30ec6129c269876b8ed609841318d848ed74fdc69d4763800e03a407f87de894f063c6cc8e05031e09846cc42b38412010c003818f0566129c269876303ca03bc07482c3053e0d741b0876b0f362dbc3ff8eb51f0e35941348829917a194c45d47ff800e010c10482b3094e1d8c077879b01d20b0c14f835d0b521b3c1dc87df840216a400380e9077227fc3cfc3d108360e2a3cdc04304120acc253876303ca001c07480ef05860a7c1ae83610ed6134c0c786c103f61dd400380e90b52000c0c7879f1d723e140f0927d077208043cd8c268f3f001c07485a90006063c0f181e71d6a2fe493e83b904021e6e0528a5c8eeb222c32988888ed716a42698007031e149c57b90c90d82126c7c281fb1d6a3c240f189988ec713640c787219b8214360098d08894f0acc10481b30086167c28682a3094e0eac090871b15ba190a38dc6530cae234a321c93f0cb22342253c2a31bd6129c9b488d30ca60e7c468450d856608240218007031e079407780e905860a7c1ae836104b23ac432188a70ca6229457b86c11ede07ec0f18870856708240218007056614340f280e9113e0964321c20f1e091436499859f0546232432a84a712620eac55d91ff2065129e6f582951e090bf62cf83ab0a46190a159c1b312660824021800705664c6417e84a709bb079407780e9113e0b0c9ba88df03a2220c2fd8605125d129e49982a3119219544988abb0d421c6c499865512620cd43728a7b018e191c6ea8007263237bc0c78dc102fe2484360850d1be6078c44191e903fa0ebca1a839d203237a422b84a7213d0bf61d882a311921954498851f0a4e148c49087f311ea41140638de905fa0ecc6fa869d1be10ec600384dc856724cc10481b30086001c15983b109bb03fc07443b189fe0cd4372817f0b52001c15188c90caa24c428f85270a46126c49087f311ea41140638de91bda37bc1be84a70762464c58083e485670acc10d84dc8e37040c3f944dd8566227c26e86f3841e32b226ec1b30566227c1c8806908a22452159c2011266000c1ce842d010a11e4301892e8413010c10482b28653063c75d8017001e3d94a1a8c2a8567063c75d80131ad909662cf82b28413010c104825885670eac292864284b3063c1598d47031e005412c8eca8567005c0098d7904b30e3c82283d506dd08260d98a7b000e1a9c1598259065203bc46988c922e61e843d187970e4222fc1709369091e22a418083350dca05fc173935d00c2496415482cd20aa4504104823488cb098c34843298b4a16a412c86bf0a5612840d98043000e1a9c15180c503ca03a41618521053e4324190835d06c20ca41ad82e70703083c448435b831e3aac1738a311eaa1b047a881fb03c621da194ca7b0de60594499893f0e3a14141ad42598086001c52d82b3036629ec0bf80430d4e0a8c46988c90dca0cd48b987a10f461c841949369091e22a41c0935d1ffe01840c78eab1c9a096412e82f32282088c1048217111d0e061598043054606cc4649369091e22a40c793c71d5609846ad432994f60a8c46991730f421c8419a8de50de605a40828061041a0ca444742b38366010c003818f04fe0cb40778381126603346f2828108ca1374082871b15660acc45e471b831e374418986c105ea38841b081e3236d137616a893314f6059438e86ed09ba18dc323871b127d13760c78ab304a511960c788e9049e119445e438194f6063c35391730f3a1bb426e8de51ba21bcc1c0828105c2237c5188e230c8e239c38dc5050d2113760c780c7019a0a343f98eab091e1c3445a438194f645cc3d08721065a063c6f28dd10de605a40828061041a0acc194870d11190ca619c8b8105e90ace0c7830d05ea0d7c13941b38086) (q (ReplayFast.packedGroup 6 0x1fc0778a3901d101fe02180070eb21944151859f00da4e241048043000616940c787890de620cc03f85c709a620a44628843010a022c239847901362d1c57881fd10e9210e63b820d00ca223c3db8347043920a61518003266e11b44478083041a31da2e3c7890546000c70585c711820e4c462933708da223c041820d18f5171e4198003210a11dc23485c718f501fe419859f00da4e241048003031e4c4426c8ed1002e3e6c03f838b210a11dc2348ce10b8f1edc03288c480ff103c20d8fb9033e3f02036c209008616a4003818f0b3e01fc077806d0b8e0eac10085270772148434090450f121f7c3ff931109b23b4400b8f9a8fff16a400383b90f121bcc290818f0ffe37240098d108fff231c23f86b311991f7e2cf85a90a4e1a0400383b907561484822818f0fbe37dc6e88e1b1c0e344450884ad04c222ca3efc521208a063c3ef8f9d1db11f7e29090450b52001c1dc818f09aa3bb400b8fac8f132a3c3c48f2f09aa3d0a3c4c4d709b23c9a379c28f052a2ada2e3c06d036b14941004141951e2ae4510406d8b3e06d48fc804300fe06d42be85b704120ec400380ef0de605042e3850500d9171e2e381b50de6010c03f857d04120ec400380ef0f122a3c6ec8a07263211223c4d337041e2292036c657056237dc6f28e0f0d260a243c4909b269e1f4c3f48575072605a43ef820d00d9050603f87e30b8e234415e82090a0e20cc2ba86f3118206d4021857d0b6e0ec400380ef0ffe231499b888f089e0cc4030816902821c723ffc2bd031e0e4c22b8dc50026258a379c0430d661bca3cdcdf5051e388a379c20900fe0ec40da857d000e03bc3ba8a8f14422adc14786f311991d8e70d828f1bdd1bce0c782010a3a2c9c463847f1b92005c6ff469180061a422e3c07f036a15f410483b1000e03bc2e382008d23086410d823d0109171e2d48007031e167c291851f164e1a741d5849b1a2209e425888b323964a622bec5a90b3e2c8c34041b5836a2aec100850d8a4611960c78d12836b167c2d4807f0d0208241d8800701de010c0da857d07561d6454741b5836a167c2d4807f0d0208241d8800701de063c3b1850d1bee171c0138023048e073c15482c70de6141c07c87090f221e6c34888d108ca22a23cdc84f08ca20c2379cdf70fc2098468c46918aea141c34845c78b3e16a403f8681000e03bc10483b10a1a387c6fb81b50ec6010c3ba877b1c36383c26584cf0b8e216441387d705021a463cd8ae68b8f133c26583af031e007437982810b8e213c3e980f90e121e44348863704c61ffc41845c7899e132c2e38281031e1e6c57387a50fbe1c7437686910c6e098c3f087ff858e2d940e747dfa6a64cdc3ee479b85121c0484d904b02d11bce41987e311a21bcc15e8aee8a1b06d42cf85a900fe1a0410483b1000e03bc021850d0eea1dec55b828f10661f8c46888590aea141c15e8ae7003a4394379477b8b3e0f2c5af477594520802286c07f036a1d8c10483b1000e03bc0c780270046091c0e782c70a1a0a3c3f188d1118222a413082630ef616e4a2b88ce8ec7167c2d4868104120ec400380ef0086063c6e88dc1051e20cc3f188d110b215d428382bd15ce1c0484d86f3003a0eac8bd8dc90eb31acc90446f390661edc9a99337111d06d62cf85a900fe1a0410483b1000e03bc0c781b10042009c2be81b51ba237046e5828f11a216ec467824b268d06d600380ef0762167c2d48681031e06dc0da8e1f1be20a3c41987e311a2141c57387090f221a5431b8263287515f6003807f01de082410083cb14522a3a1d8d369154a1f4a03fc2090086001c1a183b106d60aa455d82c1057e0b0c07482a30ca2080410c807f1452009a03fc59f00fe0f6c2ed407f8b52189c03f802707aa1474327857d09661bcc386c20f28b91bce42180c90fdd15f62d4864f031e12c44598927124a4a642dd89aa896720b406487dc80ff063c41387d710aa032403f820f1b7d01fe3eb885710da16a403f886b0a3a193c43191cb0c72345a03fcdf104c201fa1d8c0430686001c14e80e901fe0802104c20909660ec410045478b3e176c23a92e88967010c003820901de0d0c180889f096613742a2c2130de5137600185448967010c003820901de0d0c07482c3053e0c0444f866b09661ad446f44b388a624c4373884502fe063c19382d703a2220c9c388b5056e0c741b1822301521d043e286ef16090c062598218855b086c44f4209908a010c2d4859f0602137436d829d11921a0410482ac8a8b027c04144b38152000c10d823b210a0092156c3010086137436d829d1192211425988df064e063c2a28dc11baa083c44f8219132208ec11e823f1106219c3e2892f03c6077c15681b712e9151625988df031e167c2d484dd0602010c36d829d0d02232412785448413031c10444dd8546232425988df108a010c00380030a8e1acc496813909ba043490345478966010c35982a31192237c4228007000624b409c84dd021a0c166d6828f1b750c0642284b311be0c9c0c7835f06d60d9455d89310afa1fcc18088b5057e0b1c55288670a8e050c18283031036220c0fc8645809e00822a3c2270432227a180c57d0fe62aec49886e706d60d7c42284b311be0c9c180854705460b0432888670432227c11386450b6e16ec2df892f264a23d22a3cabb0966) (ReplayFast.packedGroup 6 0x23dc021834927121a9c18f83630446028410d933b08a20414557824d0dd2007c12189470252330c02a80a7050e061406b89710c0e227c280889a850f1edc12787b882b315ac0c2809501ae1bd41f0855f20cd029e45a87b5115e22cc280818512e101560c78054803f167c9c4875d11ee1ad40c785a90d0246242d280030d664e04050824d08a2010c99d81050692086c55d831f06c6088c003849f0d4e029c123801f128e04a40ac85e50d9e1a5c14387b52872223403393d282b31a9c47b86b5031e167c2d4875d0d02462455d804306920c7c1b182230b4a000c359938127120284228933b020a001c24f821b155e029c1238129128e007c126859108a605642db86a50d820a1c45a9439116611fc7e041298f7e06140944287a08a086c0038cc30b06093c46487b71182223c14388c68b07411400387b911be224446a88db050f019c1c98286849b114448d88cf11ca22e41278cc282b31ba430d877d0f021d9c1268159116509362ae8509049a06142c187ad0f890936094856b0ee505663e188db118e06140ac40a795760d2418f8363049a029c0a940a18b3e16a43ae86811576010c1a4831f06c60284a3a816b02a60e7c3b4895588de008a3b4c0a11576000c3b4805a928f2aec2c88647164a25a43678947079e106c23d493f8f7a1dc63b880450f6124e6237922c8f270904012401f9576001c001818f0ba6073c00f823b01d61e4a49bc433188523de3ae80430b3e16a447b85310d0123de001847908d60d2411f8087022e210a45ec5a90b3e2da2429c249044d0c060c7886710a62184180885c908711e441cc475004508fe11f821890530d24001836b053208643c9c0870add1d7612a80428e170b34011407f8b4a000c1fa818f00fe21e443e88711552019c6748ce5050a337a03fc38b0b4a000c1fa85a9031e167c578807f0fce0e4c47f407f8082262403f4533831e1f143d887bf0f760c061c98af08283032c0a040d79186242c46b80d7115d0826443888510f621fc374855f0eb904ae003800302561acc09b4129918a246c46c88b101af1ba4046c32305dd01fe62984d3189101b67b984d51f1101ae406880910162a7c1278f728087082403f806b0252010c1518a21073e0ec2021c129157601ac2cf806d2712082402186db0cd60c042988793011a047c00185a509ba14ca046c69109ba035c41f889712361ba4115808d0f7e018c193c20f18e102364628897065605fc046824715620d8c281801905fe1fb458182af26bd035e34884dd08a6063c41c87ab08ee091c0e780190b6e0c9c034888f11261f7428180d70e162c0a3d5c829105a019c3d548398006169463b8c71072610cc1078c79112611bc1fa482980d201943d9479380d604a4036839f1595171e55d818f0f2514c623c8abb031e089c86d89a68603010c094866b0db62aec2cf806d271208240c7830109ba14c42e387938b9e269a2e3c5c7105a21343c98607107d1e4e00185a50a65171e00185a5019a223c4678607118a14ce22886b3270114c626e85c7044e069c066888f119e14cc012846d0a6114ce23485318c0e23120d3c0030b4a20cc41681a70a6211dc234846f0f5620fc1fa8ac28a6321342cf88390bb216f41098cb6844f11e423a8024825301ac2cf806d008616a42988533025201ac03f859f00da4e24104804305460ec411382cd003e00643c980cd11821edc414846b24d22312414c8c111a2063c2cf85d5119e073c2dc823b1e961f1e680820d111d1e4e421859f1066213c41c82b10f26175442685b90f8e3d2a3c9c453031e11ac4d3883f0b6e0aee1c9908c844f0a8c2a385c7057620cc42782b10a0a086c41681a7044e1e4c7a5884d0b7e11d441c47c7851a3e3a15dc547019a234428282bb0436223a15dc2bb044e1b8c1b09347119e16ec3c9820d1a0114ce035806d0a66010a2e3c859019a209a094c06b00da010c094853389ba0d1c2e34129843614cc035807f00da164410487c7054637dc3ac888f112220b4452832d0562093c17385750a0a22340b2871d02521c1407c87dc8f8f01ac03680430b52167c298c6db0a611d666f2820d18f9171e2d4859f0dc6086413e86808a6701b402185a9067a01ac2cf86e30a631a0414e82c105862b2a035c07f0b3e01b49c48209008616a400380c501de03a41a182c3053e19ac3ac849f0b4a000c9c083430d4e1ad4035846d08a20c04041406b8a66000c00381390b4a4e042298691011614c423c84750bf6016c0358849123223dc3e38909110a0e4c0328041175501ae001808b0b8e01ac427883d107220fc3d586e70abe06149ee406b908601ac37388e7140e043458f45318b8e000c2d2938108a614c428288a5123a181c49d4531a736000c00381391052000c045806b107e0c9e4268607105901ae0bf806b11b223fc08683270abe4a72035c17f0a62224444a810d00d514ce2d280032702114c233846f08e211cc50686910a66210e282850311f514ce9cd80030116171c0038139108624dc42785331239210e001808b0b8e001c09c8829108620e441f884d0f5620b42dc839300ce338a421c53311b21efc44b891b11de043403185b9191d14ce29888910f66043403289a88a6305fc1988069213e26a4299853119d920a648c89350c0e22823acc6b30085171e2ba8571107d01fe02180070ca2))) (q (ReplayFast.packedGroup 6 0x129e0c79299094e3a6c9888eb4894f063c94c84a70a8e4c4469a4629916a22a437987888a8f063c702929904ca4c4475443018b3e16a455d82c10d020dac1af80ab039a01d403b862902c31b8c5674117800e0b1c16080eb0b3e16a455d8681031e0d941b581fb003e010c001805702c20c042c181170c8630240098bce86032aec1af85a915d210ac21386e326ee17f432741618006063c1b2836b03f6015c1af801f008605842138b9d02ed05862cf8003031e0d941b581fb00ae16a455d8681003e010c2c181170c861b3c604864f0bfa005c61b411782562d6a03fd2e31852270c5fc401f82c211e423a802302c2214c389847108ea0e2c23c846b003e167c9c48591008616a400183010a8e17ec367805b06ba0c7c29985830432021c08b81790d0a49f435084bf00fe190c47a890712420df461b454786020584429871308f211c400f8043000617ec361854700b624da2a3c47108f226942c1800300b611ac2cf85a906c60d041a28685010e188c11381b10b9e190c60e904b17690c06389816108ea11e4238846b003e167c9c480430b52000c0c7836b06ca2aec16182cd03f619ec321854700b60c0436789370b06302460e81b7189d1c4e0b0871310420b34113482182c218740c789a7044d1eb60c793e28e27210c0b0c01f00861eb44108043003e16440b08abb0e2616dc352859f0b521a8c3428341053a4e2459286c3128e05ac817821b08a22b3a4a3c01f008616ac2d48007000616940bc927f0d7e417482448f791f651d2410c043003e16440b08abb0e2616dc2cf85a90d461a141a0829d01b611bc232479393222b3a3c0c18f06ba4f62389c043003e1c4c233846f11ed1c4e021801f02c22aec2c885a90b3e1a9c3c086850d461a843608793126e063c2cf938903fa160c3898af10b521a14229893b159e11a449f8943127a24bc3e488f91216233c53b88210dca15cc0c2850315ea159c8af49438bce243c3028894927f314c60c8c27051e2afa49dc0030b4a063c10d882900c20fd462184330f7e246c47f85e724c51c4e44588870e36180c414887c8b07160c389887a926f23ec36181508f27000c0c7859f00b6016418d88fb03f60d84120823902f2176423480868f03058455d804306820a7406d87810086007c0b083410f26264455d85910006063c23d808702f223ec02c81fd102b1b041ec86a4807f20543df803f11fd23ee2d485a50236046435f479382c22aec0218341053a007c2d585a9000e000c2d286010f260fd447d808702d608641b390270d7e1b3c323904891f71e4c00f879584362b3a3c9c04302c22aec1a0829d01b61e020b0c01f0086167c2d4867b0f26077432180030b4a063c35387ad02c22b3c1a28991023e4ba447d846f07ea016c30083d1126e3bd46278fcf0f2a3f6a49bc5a50c02000c02d89370c2a1f2448588870082262249bc18f1df627ac7a84935923a16ec48d48fb8086007c3c987ad0d4e058447bcacf023e00920b0c59f0b5219ec0ee87ad2712119c23481611053020410d41618b3e17541c586430b5219ec0b08f4b1e423cbc1d988fd11f2204e302889282c30e2c321859f0b5219ec0c7816110263b2c76c83b3041e224a0b0c59f0baa190c2d4867b1f1e083c453889f114a228c44788930ae60ac414492a102c1204e2cf85d50716000c2d2818f036e21ac16681cf0482016c300871b002e3ed40f38c368e37222c443860510e107761a081dc8c871c6c3218930900b0984a1c47ad88da1ec456747938b3e16a400f867b00861e4c23b85d50f5a2b2a3d8c34523f91eb6003818f0f5a091c07581cf013e28f23c9c59f0b52007c33d8043000e063c56587ad01d6008c1ec811f0f2605ec1af8361039d1c6e38d89330caa23223d6c34112c9047e1a2811e8f531ea449d85bd11f51ea62dd85bf11f11e4e00180870f0311a4011475d88d201562368022803f1d7400f866b11ee167c02a83d90ba9042e00380030f0101560858055003e1d7402183490efa119c2378829053a036c01147818d661ad409b477d87a20e2a085c0550eba007c33588f700860d242c880030b4a063c085846908de20a414e80db159601ec0e7808706ce090499d860124fa1b3c2d48771827e48fa389c5830ee22012191ccf119b210045d8410b80aa007c02185910e26008a02ac8f70eba007c335859f08ee175402185910e262b2c1608464803f010c00380030d661ad400f81372676027c0218349000e000c35986b5003e04dc99d85a9093e063c2cf875d0d02462455d88f70d4e01540858991063a021c1b184690f25042e2d2800327020bbc1048467102a1efc48d88d9118a24644588181045e1ba4085808c85df221c43a880510ee1ec443988850dd208dc191818102160bba104c5a50c02000c02b8007026e063c4c185831886082429f8c490ed3078c60042099212238449a85e7130d01560218349000e000c35986b5003e04dc99d85a5270216a424f818f0b3e1d743409189157623dc9c4859108a610b40438219132208ec1b38099128e00941ec846f07a21a94360863700aa082457845838b0600f449f45838f5201044094209831e260c053893703ce04ec4b08812814f27440f081e3179502860c7894280ab220c40289bf0302082200fc5a500061acc9c080070b52127c0c7859f0eba1a048c486b51576) (q (ReplayFast.packedGroup 6 0x45c0b5829d173a49f4082801f040213fc0c0830b0c8a23ec361836301321b0493281411262206c499891511061e6c483430b8302010c0ee816f0006063c36089911fd607f20c0c04303ba05bc32281810bf61e4a0c0c04303ba05bc08b816b053a191432188fb003e080427f86a70f9e24c4464881b1266245444186e705620604197857706161b643ce87a30dda45043498223046216dc42f8621125d1f3e02181dd02de045c00185a50f9e217c45b8fe90c0122de0ee80430c8a23ec08b816f0f9e217c04c818f16ca05ac14e8643173a007c1008c5112ce14742cf81dd022e010c0b7885f11f6007c1008b9d01323144434c5f90a8d217e36283628f9f010c32288fb03ba05bc08b816b053a2e7493e8105003e08040a0898d084d05062cf81210b521a043c4864309fe000c02e88170e2a160c03a800300ba167c09087890e2a050443e88710c12222a0a0c59f0242063c578885f153e14940a087ce90bf011447f88950c12243a40bc8d1118a234c405887511861e6e373857708aa1dda3bac6f30e2b2f741468c2a8e27089438a46fb851a01b2322c11703ba010c0b784598b3e16a40b58423853a25a2124c59f0b521a043cd88bd12c5077600f8201008607742b780ff03ba045c124818f28d6042a124c1dd022e010c1a480070ade03ac14f866b173a167c00f82010b52000c124864f0d8217f4361851d0846042c8c2836314b2151a124c1dd022e010c1a480070ade03ac14f821b0cd619440628b9d0b3e048400f820109fe092428e864508b21a84488889b0c0e2492350c21b0d4224743f688970c7202f41098c668d43063c661876b0ad3063c21e843313ea327a22cd39b116a22ec3f088b3116222e415e81830ae2116437d8809023622dc2ae85688c8b174401083db24910926003804303ba15bc075811706920a7c335859f0492151e2ea8464849349f4003804303ba15bc075811706920a7c335801f040214a4262818f004e09244d38625170602ac01141dd8b3e007c100811703ba40f4293850d8d36143205bc12b016e1f820eec547008623ec00f8201022e51042b0817b06ba0d841a2864503ba007c100851d24fa2b3c31286c10bf20e2c26241dd840216a40c7827303ba148c327896683bb080429481dd159d191629287df12662454304889e8ac3001c82b45478086007c08b8651288208040a2800701d6190c0bd8345159e080429181dd8b8e009a0a2c6510a4e07743214117822e007c0808200822f0d7c0218007028a05f41608027022e0514021835f000e0d9493f817d058205e400f836b0b5216943ba85610d7e15542a390370bf216ee10c8ace8a8f000c2d2854707e915860a2804306be1a820c9d45d11b621fc0e8889a828b045c360818f04f225c40828abb06d60d7c00f8043040214742dd814510e6191408c88ab03a2266a0a2c117028a4f6c00f894712e2010c55d82010b760f5428e84ff24fa041400186a70326046c2b0805b12fe205c3f789271206244449181830e25205e27f8aed10ae21b4433886910be25ac430456180a200820c9c145003e045c4a38971040216ec1ea927d000601744c6851d15760dac1af82170bf225ca0a2c01f128e25c40218abb05a608042dd83d50a3a04141b2836b0b52063c2cf81530c8a04ac0a28425021619ec151816b21c2160c9718bbe828b49f40c7851d025636640828551028a219c431847f10d1051628e812b10ae24843f7887f102e248c0c98561141603140a2464591761f8443988b310120c2c37545bb92e2007c100851d022e0d941b585ab0b52167c5ab8a230b5216ac1b2836b0b3e2d5c55d894705a616ec151903d0c8a042a4bad45d10ae083c42a4857a8ba063c4e581b707b626aa386c51d111a1c3445945bb92e2007c0218abb128e080428e927d06d60d7c0b582170bf64ba44b988bb10ae22e444688b30b765174106897b19ad25ce974818f12e6218c493889b124a16ec4d58ea5041a328a4b9c18f139651744d589f5036e083442a4971928e009a4b5c5710dce25aa4b4c6810dc5251e93e811715760d7c021800705820b1c075894711f6190c3608967026a13141c5817b0bf21c2c03b8075159d259e00380eb0b3e16a4340896312ce1fec3f087ef0fc618e4095895a92cf259c46888a9118e18e405e8da492cf063c0658de50be22acc05b880892c7001c07589311192248445a86391426256a4a3c2c10b3e16a455d868106be1b8a45ec14111a222a44638639017a361468b84d91b491e6e00380eb0b3e16a434087f30ff61f843f787e30f1218e432b8fc91fae13543cd48438b3e04843c4818f0de6032c7078dd11bee20142f847138dce25c208bc3650d9e045c1af8043000e1c4c160884311f605f2421c5a915760b1c3278007058203ac1b2801f008615bc100851d10434b240a94713822e0d9455d835f008616a42cf8713057e1a040a786e311f51c4e55d85a90c9e009c00f8b728d4305dc45e86e286030c04100412b94262a743f74117803e2aec0958201057e045c1b285a90d9e193c180c51d004d04ae00380eb06be010c0bd871300ea05f4350801f1576167c2d4868106d604ac180471380860d7c00386a101d605ec1b5800315991a8608b800701d60d7c021817b0a8f01dc01043018c4a2b3a08bc043003e001c08b8301058203ac1af809702f5) (ReplayFast.packedGroup 6 0x7428b820108de11d403585a90b4a167c33e81810c020adc1b386cf0c9e122491f83bd09e9060600e859f01ae05f406e85ab0b520c745ab82410b2d035e00e80030a2e0804237805911ee000c00e8517040211bc02d818103de11d42f28059063600e415d81c102fa0374229836d00d61a9c1a486b50d660d8c16980d702f2047c04340d7869203740ee85a500060fd4082816b02ba1b8c2798aaf049a102c06b812907c20d3a205c22b046e1eca1a7c0d70252157c2b5834f08150606001801d0a2e0804237805b00b20c6c01c82bb038205f406e81dd08ea0db403585a9031e1a9c3c081fb044606040bc810511f6046c08c86e301ae04a48b484f109e648fc557837b0ad60f842af8787069f15243b38750857705f42d28003003a0db428b820108de0fd40c782bb00b2016c18d834f0f0207ec0c08179140223ea1a7cabb003a16a42d286c103ee4714579833b02da13c49d542bb9576007428b8201102a2aec00e817d0b4a000c1b68517040211bc1fa84750b52063c2cf81fd05760d9c1a786cf126e160c567821b02d649fc35f855509e241cc35185b708b224ec578445990fa221c301888a869f0aec1b08a0100390aee00e82b70692280215bc01d0a2e080423a836d01f22b3a15ac5170402165c1ec81ce83830ad400e800306da070451d80868383063c0e08178856b05f40b5816d003a000c1b68517040211bc23a818f04f204fc360821714a6016ca32812b82162b3a05bc12b016e20220bec003003a05f41b6836102f6021c08f836b219a165a0bec01d0a2e080423a836d000603e40a2c087022f15bc56740f9868a0862035c01d01ca0d0414e82c300870b042cb401f800611cc02b8428803b007c1008117008616a4003859f00d6051400e92090936147c61a40998ed63dc48698eb0803b010c22c83490132167c2d48117003e08040358145000e05f4340834f2676194427f84a7003a1fcc3fd82b701f21fa4011846500ee16dc3f68457057503e63fd80610a3a1fbc285878f0dde03e403d85d10fba1fe430387ed00ee25443d240f98a3a1fbc12b85a90c9e1f5c1ea8856803b095c02183490132167c2d48117003e08040358145000e05f4340834f2676018432880c509fe0ad42be85290c9e00741ed83d5004203e404e87b10e124d1c4ba8791124a249c4ab8862803b174415a84ff031e00741ed80f9039e1c0c383870906ce090481086ef0f22053c09585650a1624944a887c28acb249c41187cb1112159486a457d8692167c2d48201028a001c0be8681069e147401384650396175458c8362894f010c22c83490132167c2d48117003e08040358145000e05f4340834f0ca2031427f84a70afa147431488bb0fc20af407c87090f221a4c2db84648c53045c0c783848afb092445944a7808611641a480990b3e16a408b801f040201ac0a2800702fa1a041a7818f0942092429484a700f622341ed81cf06ce090493f850d90e6074445544a7822e001c021801f04020264035814508b205f412483490b3e16a4340834f0a52193c1ea80210f621c320bec3490a4e19ac0be44598086045c00f820100d605142d4859f0d0a40f406d850c86b71a6c2324145800e510482b406b8132007c10080430b52001c2cf8b5b02ee0d041a2868508b201ac98c835b28a205142538f891e223dcc6fb820f09aa227a253c043003e080404c93a10b4a16a45ad817706ba0d841a086bf000e01ac98c835b28a240dc0a2859f0d0a23dc001818f00b207e42c18bf3278e30720a2cb5b028a190c291802286b72d6c0bb834506c2000c2d283f5162a2b3a035c4590b3e010c04c8b5b0b5205dc1a086850b4a4e8435f834506c20d7400f820109fe045c2d580070006063c2aa8449209228a425c84b70a3e09d4367814f0c862b3c03585fb0bf20174253861f06b63aec00b8f6486b715f41ad461f918a223c30488d28afb2d3409d8714894f36ec72f9207102d11662d285a9008602645ad93a10d7e05d400f82010b56001c2cf81f1101e41220a0c16b089d0266021814102d6007c04c844f003e25641004141803e08042cf93c3028109260c784a68283050400f8201022e063c22c85250a46147412484a784f21b0c1394249822e010c253816f053a49f42d4864f049111660218141094e026403b84590045129e04c801f000e000c225855116cd11660a0927d003e08042938459022e16a42cf903d0db60a743404459803e080429085a90a4e28443279045022e010ca2084590f121f7c25387ff028911662d4864f1262232440d8921116a0304211c63912b5050604c801f0402045c02185a90b3e23ec18f83490282149c292852114d60eac32786cf08b2108a253c18f0c52129c14a93111b3209a439c88c688b305ac22593db02a5050604c857d08b21dec0a04459803e08042be8523008623ec1a4811708b1173e3ba878883bb06140ee457d863e02642cf83ab104205020eec1830f49050600f844e8133007c1008117008607740b7816b053a0504293852301321b8c2be84648133007c10081410a46149c02181dd02de045c0b5829d173a167c2d488fb0d0a02641b386c30d3e009c2e785ba8133007c10085230a3e411408b85a506c6060404c93550c8a1b04300861f0d3d191629185270d9e0c2e34e84648303000c1218239010d050602181dd02de)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x35c17983a90486000c045803f0b4a063c2ea830d048e073c16380750d9e180423980ab23de0bbc127876b0ad22362186c59f0baa090c0c78159061a159613c8074897f0c6425f454993e6080225fc365003a0bd403580d705e6090c01f8075097e2bcc56744bf86ca0d9c0c7859f0baa073c0ac830d8426063c4488aad049e3ada17ac06b007e0bd418686b5159d0c36001808b031e28dc02e8b9901ae160c5d38bb3174628c45d042f5897e000c035808b003a16a4003859f0a92080428a85190a36145c07383a905de1ad430f867d061a0bd41af8a4d029e1592186c30d0622159605b8b4c8a93063c239846f08e22b3c19e8a0105ea2834012836706ca073a25fc06b003a16a400380030b4a167c39483f507f21af4184911d159d0c2628c851b0cfa039ca2d4075911a22c40348830807f007403a803f05e7145c23b8200848720cc4628069111d00fe01f807500a6090c00e818f07160bcc2a4846506ca07ec18486c1098d0c262d4859f0a92009c1798465058200fc03a804f00a60e2c05284bf031e0074003806b01ce0b1c05b81d90552080427f83090c9e159433e84e709c6090c1b281fb012e415435986b5089e1db417782a5258515965a68d6d1ace34dc68489b71a950c2601c8a8111861f8c4548567061242622a4c03f00ea0294575801c897f4ccc00e42f3807e01d4052801d0b3e17ec99985d485df330c2a28896850f083c6a641f7841e32c2085c8f90c0e23ba03ac01d021601d20acc7a910d504a61078c9680eb00742fd80750b3e04a41b685d5031e0c742ec824103f61b0429a8abb15e600fc0fb80030402119c02c81d902b109361078cba82b316a42d2824d02b21afa126c06b0d7243f41a54161802e3c0a0acc2f3146d04a62fd806b0006021410d8acf00ea17ec00e859f040204a423d85d50bfe1e04500412984020f6403ac31d0bf600fc01c806b003a16a4001818f0b3e1a9c03a8241039e0b040fd835f15761c2c16385ff075e0db404291ef02ba058433e86b50d66080422983c7049a0a1c557840b0252181c0ac882d021a2242094c83f11b204340944075863a17ec01f801d05de01ac00180850436009403a8ace850f1ed45588287198501d60018075040211bc95e44598b7a204c47e42ef86da0092169c4670577113c0d3c4e7040100fe0c781fd0bfe00fa0bcc36f2726008a01fc5fb007d054636b8d4a807f027400e803f0402042e28d80a38a2e008a01fc18f03fa1b042d485ab0b3e169418e8b5716ca09041b58361168e0274051905302a200fa083c8350f72018c448403f8b2201ac0018083003a169401283c706da0f641fa86a5007e209c3d7886110b6200c0328107135100fe2d2800307ea01ac041801d159e1acc3718677034e0934557803f01af1eac1098896807f169400183f501ae24d401f8bae81af181c4d48109100d028e0c781fd0b5216ac2cf85a5063a2d5c1208b47013a007403a802506da2b3a03ac06b000e000c35a86b3027101ae15d80d700ea01ac05181790236042c06b8075003a028c15d806b02f20d3c2c8859f08ee0ea42a784f702da08745cc8ace82f32e64925933b159d01ae06b84590576028c03a806b003a16a4001859f0a3205e42a7811b097e05b427582d300ba1b8c06b8075043a0aec17742d38b3e16a400e806b00ea0aec28c80a302f2153c16984bfa8b615bc33e42d381ae01d40bc816d043a007427585170a2a411415d8b9d04aa0b4a0bcc01d0a2e146c28c8591057601d405180030b4a167c0ba817909ca0d7c1b0855507ea1194253cb150ba90aee03a80d7003a11b410082bb02ea0c6e274844e8577035c03a846d0146154422640a38146007406b8075063611b41a782010576169447d805116a6289c2748d9e8147007406b8075063611b41a780a30402146c2cb85190a2a0aec2d4800700062d9c09b84e906260dc422582c70eda193c367434f8402146c1a7431b85760c6c085831f02a6007418d80d700ea15bc12a84eb08b30294100431b8b4a16a435f831b0402035c03a833b043a11e4567431b81ae01d42d285a90d7e0cec10e801d21de164418d834f8156091c2cb431b857623ec00e85a50a2e1644240800307f20b4c02e82ef8bf62b3a169c59123922b3a15dc0750b5216940bc933b06761afa152c28d096222cc12788da80eb0074152851b0a2e4b2403a409d831e0c74415407580ea00741528349230a042c5ad84eb0dc501d606b807700ea2b3c06b809d012e007415285910a2a2c2415d417d82fa35ac43f42bb8b4a000c06b807707ea063c00e82a50a2a027403a859f0b221894360851b0b2e189c0e68279012e461405b85a90a3201ac33e8517090217ec362836302e2187c5a68d5f177e358c0be840110f50a9606b809f0401035e00e80d7054a037415bc7270049023e04792630dee23e4492890b0ea61de215ac66909f5082628a8208854b035c011420989124b3415284be838311ac23883f4830334d400b8d4c82fb063c5df81e11a6d04ae146828f269d035e06b801d056e0db428b820108ea04ac0be80d702d6086a06bc2b70302035c00e8517040211d40e0817d01ba1694001836d08de0fd403585a9031e1a9c15a927f0d7e4cec043938505de08242788254856b063c1b3836505690ade06b918483031acc0c041dd891204d20c0c2bb0382) (ReplayFast.packedGroup 6 0x21c40c7859f03ba4c7c237889701ae0ea41048c9f08663272104c20903c63392104c1e313f907763d988710006016c44a877d02fb01040c7898912b903d60d8803d007e01ac001818f043608ec10c835d06be073c3608201210a027c0428267086e2fd402d81530b0606ac60e8c19050a304a06fc013275101160bf81830fa500f6022803d05860b042cb801c808b00f400e9317008a0d8414f827d09d6080406f8367007e1694367807500460a9c23a8600808b05f42d285a9007a0d8c19b86cf0d7e0cfc1908045003a14d401f806b031e1e2c07a814f02a615440ee86011f1a11e4a2b8799012e11348f382ef04121a843b5856912210826286888c83bb063c2cf82a70bf20144092c5d5252103d63c58535000e000c2cf812f024a03d41538868824b0774104879881eb1694300800300ba1e2c29a859f016e0e3c13582010c4e145c2ed81b100460d3c03080f50546138c36b819281eb13fc0038003018a16043ed80f50e02426c0b4882d024a51da0b4c57b02d109ae2d286010006017403a847504d505f601e801d00d616a400380030b4a0d7414e829f01be13ac278820106260c7c35f812f0aaa05f4239895482fb0fd41b68054808b063c15f831904e900f601f8003007a05f4022805b00ba11b4178844d205e51d2178c01d007a00fc001817d008a016c23682010a360db496442a984d21ce2152c00701ce20c445488b30fc2031c258428780f2086a022c01d007e00f40be9185008a4ce42c1836d071616940c7827904d6131c05b851b04020a1c2358267116618044d988af131226fa143c18f25c630a41348bf884d7063c13c858307162efc5e68bc125c622b4457837d0c8101168c2801d007a0db40be803f00d6001c0c7826b0402145428c851b02ce039c01181b104f20d3c05b82a507160aa414382f113020c341be804510f10c360c78279115e230c211890c85e3261440842a990e2201c0228894854b1b5c9f0426b8b4a063c236846b09ba160c300824910e2228c44a85e7134215aa124c213041e2e92118c8710f66010444a4223804a165c2368aea83bf0804273844882fb007401e836d00d6001c0018467090205f40ef814d084a0fac5bd41df82fa007401e84670402146c1b681db80a2008a0bec01d007a0db42338201000e01ac28d80e702ce06c428a818f04f202dc28c8481007e16a4001859f03b61094394817d00460d3c99c880f09fa19f435a818f04f2064c15282310355076e00e8467040214641b6803f0006015c0ed835f012e00742d4931f05a60fac20c826a83b7091c233818f0b3e129c0e741678a36165a01ec03f00d600742d48007000616940c7859f007a086c348808506ba0d7c19c834704ea1afc36782f300ea0804240879906121ca42a7814f02ce025c41741678402146c05b800701ce16a42cf85190cfa0bcc2cb81b102a22d3441988c51152234c46088c711a2230c0bf85790dca18e4594407588f23d8a01ec03f00d6000c0c7808b00ea041411181db03be21c44168897111e1ecc0bf832d0af2116c11781670e3e426c3778091007a201c1548249111a0c1c155873b15aa2b241318ac08553001c073824d83c20e820efc22300ea01ac01f81df05aa000c04584bf0251077e001808b02520bd41268007025e08c428682490fb6039c19381df018e0492124c3170f59076e1118075173a000c035808b003a001c2cf81db027214ac17983a905de09240c7888f0afa2242124c59f05e60ea4107835907d232ca118c87503a222fa0edc00300d6022c03a8223020a001c16a82f104620aa455d830d04921eb407383a103b612fe12681df8006022c7fd854483b7000c035808b000e039c1d0803f10e220b444b888f03b622943ee85790dce077c4bc43a1831e325c64c8129149e31ba186c2d5000601ac0458223061a04a40eb430d84622aec1118075000601ac045803f05ea21c44168897111e076c4528aad060e15e437382cd12f21f7217ac54504c60932124c00300d6022c01f888d116220c44548873117604a40bf832d0af2089437389a32136077c39d4231844601d4082800300d6022c01f8a4d06e2091c12582310492093409482631172181c4584129831e04a2124c871105a225c447888d10aa228c0bf832d0af20aac1838a7f2136059a118c18f19321514556888c844701d45ce800300d6022c00e859f01ae088c177822d85e60ea2111c06b0486063c958824f0ac9076e01f8871044608b4118837110aa228c0e6945680eb000c035808b003a167c17a830d03b6035c121847904962e6417982010c4a189c8f783a90a320bbc2ed81cd049201d41278835112201a446c41db861a0bd4001806b011600fc00e8007031e167c0ed8c990a8a3214438882d112204340f181e1114233245d391ef05de4b342aa83a908ea0e820edc2f5000601ac045803f097e17fc438882d112e223c2bc832d02fe0c0c0c782e71906320455e81670502076c8ea45ff85ce16ae1078c82897f2244107818f158d0c3617a803f061a2b3c2d5800300d6022c2a28c85097e20b408686b3114116ae25f85ab10fa074444b45ab8b56221c0e888a28b57063c303888f0afb093c2b5c279111912fe47288910c0e2362186c2f500d600742cf80d705e612fc1868abb0a322bcc352834b0bb2091c1b1430d897e167c00e82f500d6)) (q (ReplayFast.packedGroup 6 0x1c062518eb48d7b45dc8008d2e8b93138c24b44938d7a172438084931dce02c475b8e3320023a92249c707015e124c2f08703019e3ae46e693bf1d4d1c0e38380b127163abc9098e2a892716c400387070012124a380c5c90d7a501c38087030e0f3b0c0698eb48e0700240038703092716b424991fe8e0717843818ecb019e3bea381c5e1000e44ac05884ed20c61c0c0678eaf1c5634e48118ec88e07350c99e8eb920463be2380d4070b921af400480071d8a3b9c77a80cf0c663bc42f085ac8b931af40038b9b1dce1724a038ef522561b1631984ed083e4b4409045c997361af477380af1b9602c47198eb7000e172489591331ded17265cd85c91a811af63628b9b1a821af42e4c5990b921b6e0068c028d7b1b145cd86bd1a823adc55a86db09ae459c77980070d864ecc77b46db8d8a2e6ca038ef5086f10dc31cc63904011b1635e84a31d8a4df48f384a31d5e34e42d884410d8a3b2c9d882008d8b128c26b91671d921b3c9d98ecc8d7b128c35e86c51d923b142d886cf1d9a1b6c22386f799361bbe17692b08db7128c2d886cf1d9a0484264911a8d8b47dc35e84a30d8a3b2476285b10d9e07cc76646cf8012001c5e846c597361b145cd86bd1de6437c35c46c38bc6458a35ec6bd0d9e2e6c36146cf89463abc25189d28d8b07cc77b46c39a82099475b46bd89461af475790231a711af65cd8eb7173626e477b85e30b921ae6601800d1a811ad61df84e107551ace0068bfc8d4b462c62c46a1802635ba33bc0131a9519ae0098d508c8b004c6ac4639877e4eba314c01318b9189e3138f8b0a863dda313c53f0a823e02304c26b004917fe98493410751179e20b902e833b078c0ce45d1801e2f922c6c00d181d15f60098e9c8ad7004c75f456983c6466a2b2c1e721051556107904c8a6b14fc969450d802635e20eec28d03b914268b38d38898f0fec8c744bf802635ea253c5db2856175224cd4270ba91186109820f195d08f611c823d14b9116e8f083c308b3120421bc2a123e90d5e0c18356884b02bc24c413d855e04f217ac2f502510bbe22882ee860b10941824429816249d2136c44704d910960629206866b02c45bc4169866a05a2211c4a10a110e861bb8a4a869b18ac5c443318c6a2d72191c0ad129d0c361978af4860f002490842f38626469a178c51d06dd0aae1a68718850f0c64a10422b815a03a20add2e7084207d40ad935b0ba21cc4115426b83fa0904915422ba6960e3a104d07b071507761488f2081eb39641468e46807b1a14996867c803f0a1c011401d807a16a400e801f0a321454361864f031e03d40e0c2c704e5059e15782bd11a103d600e8167003d00fe17381d6803f007c00e803f06da01ae9398200807f070407a801f007a00fc03582010d8224e400181dd013e02120eec5a500060fd42cf821b10e2225c44a88a30bce0e8413541c1803e089c100417da60e07840f18bb081eb03d4100416384e6193a07ac00300d6081407a808b0426007c01e803f0d8224e400185a507ea29243be809081eb084c102801f007a00fc035801d000e000c2cf836d04021b0426e846d08d6119c02d85d9071644c404881590e52070422084f50cd21164940401f81ea0814035801d0992001c00185a50402137400f87290fa214ac109820f090e32d200fc06b01ea081410084dd007a00fc360801d0006007c1b6846d08ce016c1c580a184260246094824903c221ec1918405080e334a00fc17d00d603d4102820109ba00fc00e8003003e0ebc179846f00b60924303887d1562010447f401f82fa01ac07a82050402137401e803f0d82167c1d481dd003e09ac2f382f1040a035c03484731079007e07a821300d600fc01e80f504021b040be81dd040a137400f847311fe179c1078cb8803f01ac07a820504021374094883f0662167c1d4801d007a00fc360817d03ba0284115861308a611ec3df801f085200e404886f50dfa426c3c28163041223bc2db81e308c1082647785a9000e1c2c89880230b721c9c48e84f10b19058e0c784f509ee1e0c062870b02c6073c08294528143167c1d4822b0dd2184c102820109ba063c1c5841d208a4894239881d01ae1e0c05081290e16082401181cf107e1efc4a8878b027e0cc437788c511620aac183874083bb181c43e417d80d603d4102820109ba00f401f86c1003a000c2cf81dd061a108c2e8846b08f20e2c1d480d700b604a40be887d041e0d620bec20911fe05f43df4423840a1374001884d110e242c211836d08da0e2c02d817d0f91108e2cf891b00d204a410483a1878e0ea2186c20509ba167c98f847108de11cc48d88870752035c178c2090251077601e803f040203d4035801d0b52001c001818f0b3e1ca40e0847117ea11bc239840f12360ea427a87830c121c2c49e81cf0cd21dc20e0c20509ba000c2d283f508da11ac02d88870f92242c020824881eb00f401f806b003a001c00185a501ea077439482010d820bc40e088a285e30804001887105e2225c1b68bf508da0e2c44a87b300b6179c020895e85e3080441680030b4a167c21683f508de11cc1d487b301ae13dc062802312a21e2c37a888f21362d420eec03f01ea21c401e806b0b3e080436084dd03ba11dc239847908da225445188970752179c135c26b087a10e47de426b831e082465241dd89ba) (q (ReplayFast.packedGroup 6 0x226c17682dd190a035c239834f0d72014457588a5100e1bac3ee48b1803a155c244946113f20db4457c89511360df4449488d834e00742ab86270b52001c00185a50936207c1fa888d115b11a45b9488d903e21ec350838b106b005c3c1481f803a167c0d38557000e16a424d881f102221ec313818f07d60bc4446936b0cf2221441a898b03fa07a4554488d803a167c00385a90936207c408818f097209e417d9438910b00740c7936b0cf220d44c581fd286d21ae44b889f0726224a0d3c01d04f6069c470887b0c4e169400183f704ea4bd444241a7803a09ec35086270b4a000c1fb818f034e21ac10292f510ee442471481e103c6005c5f18e5b08423942435c1a70c4e217c350801d04f622444358541041e3c22444c3490dc121ae0d3801d04f622441078e3c834f189c2d2800307ee1a8443d86a904ea21ac0d387d090d7007497a888a84eb00740f081e313161db441a41a7834e189c42f801d0b52063c2cf86dd0dc24ed41ae835f06860d24291851f0d32149c13a904505f60a920d3c627000616949c086a1003a09ec003888d11123fdc0d3886a911b16940018627221a0fe2444c62710be1a8400e827b1ca620447b588698a82238242fc5a9000e000c2d28b61093d189e350801d04f616a400388691112189c43f885f11da22344e08e52911b16a4003849d0a2a00744b7874b10d71b742a2821b114e228435488908c4f222400e86270ab221aa444c8690b52001c00e885f221a23b2313c01d0ab609ec72a88890c4e2382435c01d04f616a40038f071ed22224399896f1bda0a8c7bf8295117d21a643f8869002e21aa444c6a105da395243fc01d0ab121e635082ed1cb121a643486a1003a09ec7288f5d0ab2270217dc87b0d420bb443c82fa90f700744e441b3831e09e40038003115651dc46f87d5019206ca43cc2691cb921ce0c78279003a09ec4088099115521ae350801d04f6063c71489c11d6521a600e85a9000e000c0c7859f0ab2217c40090c5093e12dc3cc91f507a20e2c2388473004a008c166872701ba13c4042921d039e08ec177485f803a1564350827b10be395431389bc90bf063c42f8e2910c7004c690485f8d42007413d89c08d4300740c786a11d79216e00185a515c1215e2d480070772139441fc1bf01d11f66319849d0fb2404241ac83505d20b9c74b48359f260bb472d48318946033c0698f848ad715ac6b8482f9c1a454c89b42c58cf60b143424239847208641ae81fa905712f48054823805e19b2410c0b126f64aba40ec5e128911fb622182008c47084c1078cb287130e243f6421f843e188a40bc479010d0e2625b83bf0711202640b93488d47202435183650d992026404908e902f16645394815a5ea30f4366481399f2185467b481190220b9c1768f749023394c1748e7890130c643664315a4f207fe18a81fe900712ec31784968fff01dc01147f9888e0fac20c936b07960eac2cd84970a42438a1e0d2b907811fbe0d2932927e1091612285dc877b1384878901b077a0e2a3f6c2f904011da63b48c4903c23ba23b4c1e70ed11f8612090d68faf0db4a1a422d806608b453c441d883a0e2a3e9c3bd20891f3e90b92448f97178c17c935704da42ca1e0c5b1078212623dfd0f107e22b5c1c547b5a41a0a9c912474fa6d6178401a874f07e91ebe2d8861d238d1eae019905c8f4f306c344863b0f4e306c34484a1208a0ebc5b881b10346095c31e47a797ee1e960098bbc8f470f44100441b883625123cec73309de166c090479b887a0e62309c6130e611e4e00b93ee8f1f079c57d478796561e0e17682e91ca11e069778c308ef7003460a4775976e003c68247719a6a003c5de476b9a6200547354767998208347814751882a4c041c790b9098518fe2cc863f0cf51d061208b3883330664129473b9e4614f478c4739876647a238fc01317851c6601a80b10e511be60f190188db703740bb433986721be235cc519272519761ba905a89ef0064073449380a62cc2248c51709ed12361bb92aa84071a2432e4133840612440998ec51d3a16bc76590011d5d04ce00081330d7a124c36d83d70919124e2488d410b5e34d48b68d36891b124c359870d0e321ae42d78491091a00348008c08891b123482284a10b321c7c216839d09a6351a38fc00107f214ac2424719891a124c74f8ea5208a12842d792a71d551ace3598d3a8e1b1c3469b448d840600042468d371d5e04cc35e870d801a2fe235ed00b16e650d2246c2030d7a3a74751859900021c348058417091a0fda386c6bd0e13172c69a46bda78e124635e938f092216bc05893fd1c4e1c1e7b68e288d7b080c24986bd1c5a38cc71585af1c72389c7b6870915291af6101859909261af47628ed31a822ad426a89490db51af60568203092616bc35e8ed91d563b2c6e88ebb09aa0a3438380d08d7b02b410184930d7a3abc7588dc11d361c2614a87a70e0f06b407881b117151af624986bd1eda3a7a35ec0ad092645ec10185991eda3a7469a89490b9700345fb44918406166c2cc800727224e3c761937109224ff2101c49309461af49c8938f0b5e4ff41018491a8023a8a101c0b11c5a02c425193910b5e4ff47138eeb19021664000912504061e9c21683af01e20fe40138023092212342e5809f0a52080235ed1650b5e1af4381c0151a8d) (ReplayFast.packedGroup 6 0x804225851b0a4a0eaa09fc01d000616942ab938080cf06cc09f801d04f6000c2d2818f11b2053c1fa83f9043622440ed82ed08261044033825885db00742d480070aae0ee4100406783b2167c09080030b4a0fd40c7841308e6104423780670a65076e0c78aeb0a364dac209847303fa1ee443b806780ce05f20a7c87f003a09ec46c813f031e23840a7851b03b6080410d88910dba1b84334835f06c2188c1f088d7141a11cc237929083b7086c0ed414f8436007413d80070b52127c1c08178827f007413d814f05fa086c0e6813f05d90bf600e8007267603a417dd2f701cd0bb6028801d05ce0ba47428e4f148632520edc01d04f607364ef88d8829f04fc00e827b000e000c0e681db0faa053c2ac88e0829f007413d88d9000e000c0ba9477029e2244034852b05f60bf445f80c705da270463c42fd803a09ec46c80070b52127c97b89de85f723644488069003a0bc61078cbe829f14ac0038003003a09ec0ba9477170208d445f80c7029e0bb602880071b6a0c14636843512de36ca0a7ca0f029e20320edc1cd02ea04fc0ed82dd05da08d400385a90a56127c24e851500a2007417382e91d0a3254727828d118a20cc1f0806511864e4c3db42ed85ba14ac0ba8051003a001c17382e91d0a3254727828d041a090c44b82a312de10d440842dd80a20b9c028801d05d236f20edc175027e076c504887f1232212410d80691141076e09f801d0ab2076a125c4b3113d08d613e924683b707340ba813f00a2001c48c87f71092031c46682a304fa25bc92388a100d20b9c4d441cd827e05d40bc801d0ab6014413d8007000606cc4709477039a076c2a185411c223f9c67641db83b614fc67f81571c39076e67a81571c29073600e827b0ab623840bc8051039a36f47f38c94839b07346468fe71b6d073629e8db51fce322a0d9c051003a0b9c17489c5139105e600e855b00a209eca0188e105ce506a09fc01d000616941fc813f0aad056602890a5277e31f209fc5a500060fd40bc8a290b2200742d48007031e056425c849b0a32193c09f83190d9a09cc8f782c7015600920acc59f14520ea400e8857017a204402885a9000e063c13c8159093650e428f824f034e0a8c33d8343053a0b0401341a7945e23120acc18f04f2169400183f910ae05d451483f50912138c0ac80b703b605320acc2a3031e09e400e8051169a20cc45491752076267205ec59f14520ea42d2800307f2014400e827b000e063c46a87d511b2056413c887311560e4c46f848909c6236c15180bd169a22fa0acc59100a2007413d800709722dfc46d82a3117e51d45a6815181722032028c0510a8a069c313801d0b52001c2ab81590fda0ee40a881a7003a155c0ac80070b52126c45687ff031e05440d3801d0aae189c0ac87ed000e16a424d84b904f2147c2cf93b50dba09ec07482a30366190c17d89971bed05660a880070b52069c00e8051040a155c24d86270b4a3fdc13d800307ea021c40f82f108e6235446c88df04020e4c25c887282a3014410281a70c4e0074001818f0aae12240a883eb02b2022c043847327262bac272817706ba0d7ca39827305b905662a2805082a3189c0d3801d0aae12240038051054e2dfc10084e5054613842d483b9000616941fa836d046a081413d818f0b3e113c36e815904964dfc31285db0362008c03b834b253607340a683630d8e09e40a842dd816e083c6a5424b80060d84125945882b3189c0d3801d0aae12240038051054e2dfc36e80030b4a0fd410084e1089e139415185a907720db411a820504f6167c2ea802300ee0d2c16e81590f524a6c232814d058e054605b815085bb1a8400e827b10f23e3c36988e8854f169415342358b4a14641008235054f1eac2a24235840a000c1f586b9010e1512028c627003a09ec00185a5031e014411a82dd07ea0a9c28c936b0cf2201a153c051003a09ec11a80030c4e169416e83f5054e23540c788e705da4dac100867908e228340fe88e510ee16e43c18eb685db0b740d382350006189c2d283f5054e00742ab827b00a2224427184e516920a8c47488bf0caa0ca216ec01d04f601440d382350aae122446d85a9000e2004448862728c227e41b6826711ae23a446a820116fe0df428c8f031eca25b44734235803a09ec0288891034e189c2d48007046a0b7413385570b16080216ec01d04f6014416e88e9046a0bf431380030b4a0fd446c82ed08de20d41ee85cd0c06239241ac18f082e1054403c1fd10ee1e0c9018eb88f07078c0f08c2685db014400e827b11b2237c11a82fd0d4223541c991091ca50b7600e827b00a227e4448425983fa21da11ac01d04f6014444889f9003a09ec02888df0d4216a42cf867b046a442472f40518c4e000c2d282dd00a2207c1fa405185ba069c313801d0b52001ca30855709361e0c028851f0c8e0804364846b1039014616e889f00a21a842d4859f0cf609641768e5e8f0700740d38627000e16a42ab849b115a099c10083b9003d19d62cf85d50bf2129a16ec01d034e21ec35085a90aae001c24488011069014643d81a70c4e1a8400e85a9000e000c2d2859f0aae223424488010f0622c41fa82a7075220440288b4916fe138c3348885141a0ecc43c40518d4216a40d3801d0aae001c446848910021e0c45880030c4e16941fa89d70cea)))) (q (q (ReplayFast.packedGroup 6 0x7413d88bf017a010c02885a9000e149c28f80eb09360c147128e1b0aae21a208fc01d06420cbc37088e881e3007413d809311ce03c43f2804311be22fc32b82b10a0a019c0288007023e03bc040807711221ee40c2813d045204ac50888aa8213010c00e85a9000e23b4084413d831e083c755412b8dce098c12e83ac823f007413d804311be024c45f8657017a03de7ee8de481e3007413d804311be22fc32b80bd00a2001c07880eb060a37944f48e248127010c03380f700ee0d0406580db012625940104093803a09ec02188df0006001c07b80cb01b61f542838067010222441a086e111d20ccc2b980770f7208a405e80610b52167c32893b515ba235423180930dea0d5c3cb87610db2136c23e852f0aae238207bc27f003a010c03385a9000e167c07b811d276a2aec14e80e90a4e1fb4476911702f1047600391b5054503de00e827b0086001c03385a906ba0d841a1833f1122137407b82a301d20bb424f80ff00ce1fb4084c20f02f103de474801d0c0a23949bf834d0d9502f600e827b0086014406280bd051a22fc065815505860a7419f838081970a8c2d4859f16b60d0433d8abb05390326001808b067e1a4205ec0c50086019c2d480070006169406480f7093e032c1fa8a7908e6080417680bc8197010c00385a9018a032407b849b003a09ec46f80670006167c3f683b90a3e1f549da80cb054622fa07bc0670086007413d88df000e16947fb85a90b3e1e2409f8201276a147c34c852311b64114a2e40c9803a010c2d4800711da05e2021c0670086080404f801d04f603dc064889100ce000c53c8085023e03742cb40f780860804229801d04f6032444889f911d21b940338061000e000c3f6836d08da11ac23388290ab223543dc88e511ae51dc4708185046e157c2bd80f70fca041c85090bd0a1e1bd4473909b157605a406290cc820f235c2d2818f007201045a3823910ed03de0c285110b1e1bfc4a84043803a09ec06488910a36145c00f801d04f6000c003851b0faa032444889f911d2010c45f832f020e16a428c859f0cfa1454a2d849d017a1562021c01d04f60324448833f008503260338061003a09ec00380030b4a081406492f70bee23a404584dd010651dc095836d09fe146c28a85190faa236c47382bd00860d7408482a3018a28fc27281690892155c38e83f70e0a51cc0a880f6821303240338205000617dc045812b00860d7c1ae801d04f6001c28d87d50a32239c15e851511b651dc0bf92f711d20ccc372808309ba16940c784e303be155c1fb88e128e64e342ae880d10ee09cc08480b914ce1c4a021c51b023a010c14e411d8a3613ac4b2859681930814033801d04f603243f2851b02561b6c1008349023904ae26e82008193007413d88bf0656019c00380f10192039c0b886e111d2041c08e8200820f0314028801d04f613fc27484eb09ca145428c85170aae165447388d511c2195409e812b020e39ac7db85411f5904ae73b8fcb0a823f0a083c2af076604aa064c01d04f622fc02880070006063c06480c7051a0a44a3b8b5b020e0474100851509c616540a3cf21002e3aaa08ec01d04f623a410289df0c0a236423588e4820f2d6c03385a9000e16942cf81791fee00f427e40c980a2083c129818f1b7e01441308d0680cf007413d80070006041c0d98175028e1f54a3b8067117e031c10d81be80cf051c00e827b036608d444882a300ce03241b688d5023a000c2d282d307ee0e2c46b8557091211841be88da828f06cc02882dd05ce053c83a8146837f22440acc213064d03260d9811d020e019c028801d04f616a400381bf02b2217c24d9461115a0e2c06488d702aa23541bf8db11bae422463a40c9823a019c00385a902b2126c456801d10be51841c58107037e000c3c38259019220f41bf883a81930074033811d10be51841c5878703660b7408380c90fd60dfc3f44259800e047403385a902b2126c456801d10be51841c58787120e0dfc47a414f80a20074173814e82ab001c00181550fa905660338159023a04fc227424b8b52167c3408abb15ba0d6a0edcaa507621fca0acc007020e06fc0d9811d00ce007413d85a90006167c22083ab04361dfc1008add203a126c20f86dd0546190c0ac81db0faa2244552875883b7086c0d9810705ba084c12541b3820e001c41f806706da041c02a8067063608020aac8df019251da08ec067023a11320a7c259028d0476083875d00cd041e0838067221e055408e814f085a06cc0a392b08367083403741078436041c08e806700a200742d48007029e06cc0a3825904ea0ee442f820128c211a41c5889503b6224a13ac01d1392000c2d2813f05da0fdc13a92f510e106ce00e827b042622420a7c11d00a2007413d8c9519060ba41c04107823a007413d821b036622442d5821b003a09ec0d98067020e11b40a7425985d2083464a414780a20074a0d411d803a09ec02882e7028e019c43f88e1029e11b408e801d0436224408386230a860bc208ec067028e001c0ba811d01ba40a4228414780a20b9c033801d04f616a4003814707720804235826711ca224412c933b0c0a23a212cc05105ce007413d80670b52001c0a383b9040211a442f94610716099c448846108da041c00b8128828f019c2cf813f0402146c292814683b70dfc3c3414f8b3e) (q (ReplayFast.packedGroup 6 0x32c166810283671b5c3c4417f819601ac166817f0207040c0aa80cb00d60064092807b003a16a400384ff0a4e0ee4290864324a628443ef88f50f8a24cc4988921116a24b423181850dca142c2ae856d256505fe0bc80cb00d60b3400c859f00f60eac02180030b4a26bc832811902461e3404183f71b3e040a0bcc0cb00d60b3400c801d0b52000c0bf8179140a29ac92c839f02a105fe0aa80cb00d60064092807b003a16a40038467040213fc29383b90a42190c929904514221f7c496864f11ea1f1449988df12422bb4231895282f304942d4807b0b3e055434280cb00d600641d58007071605e40d984a109361e240e6822f02fe1eec3db837d0cb2088a117c78911a623f4379837d1eca0a34703417f8b52167c34283ab000e128424d8789084605fc11788d482ff0614211845f0ac61b942b986f10f4216a42cf86850756001c250849b0f1208bc460830d05d205fa117c5730dca238c3a4845f0b52167c342837d045e190c111c2231ec908be16885b70775088e9df8e06839b04942d4807b0b3e055434283ab000e128424d87890846032c0358019003a16943f388c30f7a235c48784630cb206144a987df121208042a987ed04ce22543ac828d054d06ce065806b059a04940d99259125506ce0aa80cb00d60b340d981bfa4b2231a0d9c17900f60554065806b059a19643ef810282ff19647b28011185505e609285a900f6167c0aa8685019601ac1668019119224cc46f82b302d31f1447a8463120e0e2c0c784230ac60df40b4888302ef090418e81f882d31b940c2801d008208bc1818c37181e30e436a91d282ab032c092859f00f616a4151839f0cf501ae03d80cb024a01ac0a7c5a9000e063c2cf8527077214842ed867b208a0a8c32187df10ce24c447a8921142216fc32788b51dea0aa46ce4125819601ec09f8343024a149c00e85a90b3e052a092c06b019601ec00e81250402149c370801d0b52167c1a1814b8d021b72092c0cb059a03c62c881028197052c065833d027d032e0a580f10b5201ec2cf86850196009c0c78023048e073c2368125075608040a78afd089643740ed816910b6190c50f414f829603c42d4807b0b3e1a140658027031e008c12381cf024a4b243ff81db02d2190c6e8800f17b9052e0658027031e008c12381cf08da01ec0218007000608040a78177054605541b1814b0ffe0c7c097416982ee0a8c0ed818f0a3e1a74822827902d1052e123817b21ba085c0a541778b52167c4e64155829e008c236859f00f60eac02182a3003e05520b4c2a509622acc49088c70cb224aa0aac34b02de113a0a7c02308da080403d801d027e0d0c12586dc827f007437040cb80f6009c09e859f0756032c227413d88da1c2a065c0cb06ca010c0038003027d0496003807b0b52127c021854d0b3e0eac8f68022817b16a42cf86850ade076a03dc07b0a9249cc03dc72700f5024e6138bb118323f9c5ed407b80f6145428c8093003a16a40c7813d017a05540bd40bd803a049428c813d08ca1b74049859100460d3c0e5801f0a2a02f42d4818f0296053c0aac35d04e605420a7c043003a001c00183630a720c44098805d209e1384929414b8086001c001812f0696052a09ec365003a145428c85a9058e0542092c5910126139c22740bd8126063c2cf82a304fa19bc16081cf0baa11ac15d40938086001c00180bd054609f433780f101260494160829d0ffe4b240a74125817a0a8c337827d0126009a05ec223027a02f41028043003a16a400380030b3e049403385c7040219f428d86e10ffe4b24856814f86ba4a7a092c1250b3e053c10085190a36151a0a7c1250b2211b4949414b82960d8a09ec13d024a053c1ae818f04e6080428a8519003a16a40a8c64f0d95053e09e82010a36009c092846503960d8c189813d0402146c3ff8043000e41e40a781070a9a11220a7c01d000e169427e8ff70aa50496021800700060d7c1b28abb0196049409e82010a3604fe3ff92c9253d049600e85a90b3e049209ec591088a13ea092c6e10cf9042655593ed0be103c60659342817b03c444980610086041408487ff0fba20b4288811f017a223a08fc32d018e10fc58141098a36080423682b6820f13843a540cb803a032a078c079056e008a065c35f06ca0bda05ec27d054619bc0498651003a4bdc0308043020a063c3ff80270046198c16081cf08da1e6445287dd114e20b42db88f3057a4d744fb86928127063c2cf851b0586080404f846b024901ee02a820080a3146c0114043803a010c4e489c700a1019e001846b102d010e033801d04f6001c001818f0b3e010c46f80bd01262364090807b0dba23a406580c9011622fc07786591ba2383c30184330726005c4728e1311aa381c23a91cf22a1032e03d801d0dba024c13d88d900ce032c0b888e913be180c11f88e4819701ec00e86dd04f6024c46c8177068a277a03dc0930086019c2d4859f01e21a1406480cb01b6041c925807b0041041e00e827b00ce024c0e680f1803a000c37089f926e5024e0218067003a16a42cf809301e24ed434289f90dc20d2426e82010a4e092a078c01d04f6010c46f8093117e1b7447486590ae61b9408f80f100ce018456e88d50a0604f43f6820110fe0424229846d08d6119c47088910f72239446b8107030a08dc2af90a0827b) (ReplayFast.packedGroup 6 0x80202ec01f0c3d016645388a50caa223a02ac05900aa00741ae86cb0d9a0d841af8041003e010c2d480070006063c2cf805d03e2147428a934b097208ac03591ef0aa604e419c8337067a022c1778b8d03b6190c6e88e0f100a3462035c05500b2010c02e851504560d741b0835f0082007c2d480070006167c0a9812f06720cdc19e808b171a076c32180ab01ae31f202ec01d06ba1b2c1af80410b52063c0b14059803a0d74365835f008216a40c7820100b20d04020834900d6190c00f859f003a0d743668345008608042d4867d02da0cec0b780550d960d841af80030a52008c232934b097202ac2ea867523de17ec2a9805d003e167c09087db0b0201ec4218abf0f1101ae00e835d0d960d7c02085a9031e1e640b140598a3a058a02ac01d06ba1b2c0208201008f16a429093988083010455d82010a46149c18540419576007c021801d0b52001c00185a50d961b241ae8367063e0c4c09b82010a461464293851f0936154c1fa85f908ca1a6c36f85ba803f015402c8047003e2aec0208043000e080428c822b01d60d6ca20405580b2011c02a405995ba007a023c01f0a4e0104021801d000e000c2d2804701ba0804235846708da01ac02c812f011e18041898076811f000c020804701ba010c003806b02620bcc097406b863e007c293820108da119c001818f00d6054c304805a80d7054c2d2801f0a4e011c100846b08ce18040ec806b0bca010406e846d08a62aec0c7803903de00940e785b7011e1f2487e80cc811f00740c2808f13f202e411b861b217e025205cc925127a23e4426890b0dca15ec8d8408f811e033442680631145011e00f85270402007405c90f3017211b40128467071611ac2298041003e149c0628043020a00742d480070b4a063c2f2860100d60c7c8c2918909361b2c3a08039143a1c5c190816d0b6e07940778343008e0334497893d11f2213445187c90a061b942b980630b0e427a066c40b0c361e1437e8757012a1eec3e187790f7902e6236802508ce11ac00185a5031e016405c81770c0102e602080b90006119c2368059004a11ac00f8043003a001c0c781fd0b061b34364835d06ce0c4c32382cf025e04dc143816b01b62c745c0893f04921c6c4a188a28173007c0c7918880d7119c235801f003a1694323944880a305ac041401f819a02e40358041003a16a40038027003e0d9416082c701d614540a8401f817201042cf8b630b22010c0a08051008201ac013801f036202e402185a9000e000c11580e71282145427584e504fe25949ba835d025e29ac3278153009e06b40c94051817201ac02880b90b2201ac02080430b3e0eac0668323089d033605c80ff008102e6035820108da008c01282cd0082167c03580430172080423585d502d611b4011846701ba16a406d868102da00743708643004a28740c780cd039e16940c782410b0618046298bb50ad2302205cc06b01720804236813d004902e60358043000e000c2cf80b9025e0804235846d0baa0094066c06b0082063c0e7846506ce28740a940b980d600740c7859f040211ac23685d5004a073c1b0836705ed01de4d8836105ed01ae23482010082001c979818f00d60afc1c2406b8a3a16a4327804100860db4292822b02da001c979801d0b3e1b8433d944106ca1b2a020c01d0b52167c020836d00d60a8c56e93b480d701041b685a90b3e01ac56e868080d701041b6801d00d6033429186dd0c8501ae05c806b008201dc0668a290246063c6f28dd1036e0f6c70f40cd95ae010203bc04108d2080405c81b10082149451483db07960084510806b0f1202e4020836d031e0ec481c8077036e27ec3e340cb8d5211fc7ec40b9808211a4100804106da033442c80b90206190c51088d300d62344282818f0a4a28a406587e30762060c0b3817b00ee02043db888f04520ccc1e5903900da04ac128410388d2007410080cb0dbd0336035804108d20db400e80cd0afe08040818a211452048e1e581198df61e22081c6430cb202e443740cd80d60104234836d003a2b7410085250762288432186570dbe21b4065c18f06be0d84065406b80820db400e85a90b3e01ac4998add0295032e1ed81ce80d701041b686d100d62b74321406b80820db40358469019606d403d40cb808600740038003026e0c4c4ca40b99576507a03dc92d0b52167c36886851192007403d88df0d523e5c7ac828d1c4901ee2d4859f0da21a14021801d0232076c4a68de5041e227a035c5a900820db42cf86d10d0a23242348add0402190c292851d0fe62484035881b017235b45558d5a80d716a42cf86d10d0a010c091811b11be076c42282e11bed0106021810500f6032c092806b003205540bc817f061e040c1c580cd11ea1f1449989071106117c02081b3025a048c422881b14f6159c155806100c60ab20d9c2cd00321f1448380410dca117c0c280030b4a0fdc49689890ada46c415940cd861e16a42cf868500320eac00381b311a6243c47e87cd111611742818041019a127c2e740cd80860414096812310a220942ba80cd15421dda0d9c30f0b52167c34282cd00320eac02181bf0cb206cc09185830e2a30720d9c1b10b52001c24f81b2837f15cc372838b0086041400185a511821edc46188750a0611740c280410eee202c0df812323620fdc4c4410380d6))) (q (ReplayFast.packedGroup 6 0x1ac003846f08e6008c01282cd039e0d8411d8076800f001c01c805d008216940c78895168e022c04f821a811700e40c781fd003a022a003c039003e00742d2818f07f6001c0fe8b47063a07e41b08076800f0fec2d2801d0c02001c045d0f30b05001e2d283fb0c02001c001801f07ea01740208477013e0e2c4b0821b10e1001e01c80470082010c00e80070006063c2f281fd0d9a43cc189835d0b0604bc04f817a80f7010423c801f0086000c10d823f02de0212036c047003e000c0a2405d8082007c001820500ba027c043405d803e010402e8043000616940c7806d08f211c4113861d07ea42441359065014101b600f805d23ce01041ec80470b2200742cf85d90baa01ec00c806d0dba0ad497080bd02b101ee02e804107b2167c2ea801f23ce08140238591003a008c567821303ee1b7437082b50d2e0d743d682f52871017602e806b8082063c23a8479044e008c16689a680bb011c020859100ba11bc239806986a2008a02ec2050082007c00e806b00ba01a423b846506be01de3708ace80d7081400f8047022d01a6020805d08ee0e2c034405d803e0814020847b01ae0f44094801708c1011e020805d08f2011c41c405d803e0174567806b008e007c003821b0f620324073406d803e010404f879480d7017400f804322761e5202ec01d0dc20d240238043003a001c17d822a808f007c001805d0082011c23980850b2211c40c7821b01ae01ac33c841103fa05f443e88710c0e221a035c041008e11cc02e801f0006021410d847100d5011e020877d00ba03f40238003003e16941fa804100d2421410d806b959e0174021801d000e000c36e86e1213a0a6c09c80ef09e2154a034c003003e16941fa804108f6027c00c859f0bb2007c035846100d2246c47788610b7a084c898406980d6167c2ec801f07520194036885d104e0ecc03481f680db167c00f83a902160ecc2de81f700d22132035c21b0b3e176400f83a9112e228c44988550b7a01960a4843d08723eea023c003003e16941fa80410086063c23a822708f20e2c4d380850c3a086c13580d720ca011a02ec01f0b3e0374021816d01b605ac02085a901fa04fc342805d042e0d8c03286430a622b3a032c01f0b3e04840208003031e2b3c23a822708f211c40d889a7140a424430e80650426412c4358f2e80cb063c0fe8003003e16941fa859f024233a4048886a80bb010400f88530f29016602080a90396291a02ac28f051a384a023c17d012221c2022c53d1fe5010602a813f00aa01dc0208043003a16a42cf804500ca19f403580470b2a080428b851b00da05ac10d805900ba3d9466d907d1f6d01762d480410b3e019433e804709920114035801f0402145c1d4804300aa146c036816b043601dc02c805d159e01ec10788ae80f7011c10080410a2e17e433a862080bb3cbc8978cbc80b3007402c854500ba025414782e9276d01b62cf801f0b2a16a433e8043000e516c24e811b00f6022c03680268117167c2d4867d0086041400e864f016e1b2c08482ff0fc6234446386eb101501ee0c7802700da02dc0c0406d831e0c640e0404780da0194020864300d6001c2d4849b003e167c090867d008a015403b8043003a08040bd80470116193c05c811b144201ec08c88bf11a6231c06588cc80f701ec49940b9803a0c64366801f0086001c00185a5026e154c1fa85f914762b3a045c01d0d964c2c18f8966808f190c2d4859f0cfa00740c780470a4a1b2c0a787df06ce0d9418f831d039e00644c688df11922484499867502d101b60328561040101ae03280070f3201ac82080ea80d7019402087990c86167c2d4867d1442019402087990c86007c2cf8121003a4d2c2d4867d00aa01dc0c7820100da1474035808b287202e47888eab04c63d5205cc18f02120a347ca82691d7501b600f859f0242128400382010a3a12e429080eb00d6022ca1c80b91bee3e2403684828173007c2cf8121031e2d34127826128c6237a045ce0f1e5e0a347b9406b803e167c090818f1152069c6c38f7304c23b62032c04500aa010403582c105860c04032406b8b52167c14f829d01ca19ea032c01d0b520d9415f8150808b015403b8041008600742d48007000604bc18f86cb0402022c3cc864f008a0afc14f84eb0539011600e8003000e010c03b812f063e1b2c2d4808b0b2a146c28b84c909fe007c2d2859f0612199403580450172019448e8655123d0196032806100d2086c02c40b9909e1954428409591ce1954474406580860414032811f0ff5019602181050caa047c3fe4045808a00740018007008601dc097831f0d9618dc879801f020a23143f188d1117e234c41988c7118215dc0b386e708ae019458b871d21361bb43a186950ac616e406640659066007c462806100ca090c10e87b680d7001c07385a90b3e19f400e8003008601dc097831f0d96011400f863721e601ac29580b9012a23143f188d111a6231c46085770dce1cfc22b87910de2158c30180cd918617e446740b9831e051a04ac59f003e0ea404a8f731fbe3dfa04ac01d051a3894047c2e90d55022e31b801f0086041400e85a9000e000c2cf867b023a03bc321804703b638946fb8de505d2239c3f288df117e51dc46c873f0ae20a244fb816480ef00744f7406b8086007400380030262252c09c405580aa) (q (ReplayFast.packedGroup 6 0x16407a805d2346059431984f1015e23b202ece291c5a38dc0858e370c660dec02e84a113b2190202ec05d093503d602c8027020e053c07e809102a2058c4f58e931cb24d446dc80f52315058e8d1816302cb218c0db816482a318cc0918e331c5a05447148e370217042c9c84165835a0a3468141638c660dcc97f84f1096e127c16286bb0211016608380fd012201645a0410781fa009c0b18107004e03f427686b516bd058e7188e290c66037404e8dab1c6e042e146810a82a71e7c571880082a338d421990c721f2320408b8bde829f053c07e8027012205440a98159819227120a9c14f0122009c07e815108fa40d455383e682a318c409181511c6a083c944842d0866054a0aac69b2549054e8f98e2c819b0f5c066414f804e03f4048814f02a32e6c00980e91a49053e7188b9701d238b20a5c1071c6102360db81e3035606b4103819b011a0752001c0030d85052600190ae80e3000c0384147800648020a2c0030cc10506001912a827f000c840413d80060e1a09cc00326e104c60018fe4825f000c816412d80064302095c00320e104a60019086823f000c891411d800642c208cc0030d05045e00190f68017000c0054109800616b2074c20f01cb10cc1f740b7802e417a013c0270143389c044c0131a3d009e07480a1004e039407e809108b602dc29e808881931ac48ce932a811303242698089073503e608f8292816f460473c402781ca03f401380b710c60a3c0d681b71a56462c74940c98026349205bc0fd01ca009c05b8e87227e395a05bc0a101fa039401380c9015e042489e8e5915264d42013c0b707ae218c14781ad0362176c57b8026816f02dc08b8e5681cb028407e80911c76039422d811d1c59039605080fd1c520a3c08c80031c6202441bd83730c5e12ec04e80c90b5a38b405790451b4e01749068c81100611bca3085f514fa109a064c5592189028605080c901c903ae25091948193024407e80a101d60324092918101f1049622d80fc81930dcc04a845b019103ae05080fd012203ac0948123024904a631a8e8b13ce395a075c0eb014203f406b89eb1d0d03ae05080e501fa028404880eb17360322092c285002634b2075c373012a2e0c07589e7001e2fc2075cb83001e2f8a064c2851ce63f7c219820f222e196430840a181fa024471c80c906e6025471b80eb1c51027604e80a08247000c1b9902c81fb03f482f411f89424caa08ec4d324c104660858e36822f0a3c5498d288217462c68e41038006040a084c28f052a36ba083c0131a51040e6448fe517cd03f600b91aa8127024c1d540f99cea279c72940eb970a3472074ce3901cb004c69840dd89de02bc67340c9850a38d205ed11f0922120204ac0030d15024604886d71c8502460648095012206c40d080dd1cfa076405e91eb1cfd02f606480911a4e26ec05e40dda1220f5c2d7910b0bb1036e2d98436819b009c07f92a4819716cc22c83aa812b032404a8e431d0639548c08e6f21660f0c1478d27170a3a0425e80cb09920e9c3a580cc8197032404a8e83230239bc8c890b280fb0f0c85990b7254a13a49878521074e012c39280e900fa0b9205cc1c923ce212c1cb883700e62e6204ace431caa349c06e8e81012a50546da40959caa02540488d27017209fc14d8299222a07ac05e40b9819239ec04a92ff096e02bc05c80cb1cfa0374075853b040219fc3cf86d11cfe083c30640cb8192024473d80db0195037606480d71cf5036e0018e55012a39ec69380b9015e511c740826525fe1284808863326e218fc35d8558812b032472a8e831cf6390c14780951d02035e033922481974944149848f019503367ff8c8a8197072484883d715c611cc01440c99a4e005473040b99c8602e488b8e42817b00345f440b99cf63954147828d1d0613c46da40b789760a4a054c4bb2165028690686b517ea048204ec4e109761f4c1004095a316349a049c1070751024671780131a4d022e0018377217501ee03d91671a3901ee5898b0f099e132c03d8d1d002a4b4c296853d24160ed41c987430ede00348ef87970ea61034186906a80f734748c58e2880ef000c8cb4075842a3e42036c439239901ae001848c80cf0f543d14065801a347202ed1831c55016e68e800d17bd0166951920c808f148428e8022808710ac21384b70083178c3e8401f97762efc5de89d51799007660b87a71839001e34d83db0ba9000e020800308de11cc01180470b220d42001c0590082007c00e80030b4a001c10d809f010a0d1407c899106ce1804366400780b2016c02e88a308161ecc00f8897000e01042298043020a0074567806d213a20b406b88910af2334202dc01f00ba225c02c88a300b6000c2d283f5000e011c020859f08ee029404f809d00ea0ea4049861500c9016e02c8003003e16941fa800700ba011c02083d9212211ec052809f013a01d4049821b10e2262444a40598006007c2d283f5000e01740238041031e11d423c822700d6187403d838b04d6019c44a805b10e22624049400780ba01040c780390116016400384790c3a01ec0fe823080b301040458059003e000c2398077010e03e40424077843601040458473141a11c402c803900ba011c00f801d031e01dc1ae81f910e22b3c03692e101ae093203bc01f008211c400e80768117010400f801d031e) (ReplayFast.packedGroup 6 0x18d435783f92702366c0a0801702962fd43a3905e829716d48188ae30b9243c205bc05d003e016c2f180171cc6003c0bc8bea80bb02dc02e8b95003e02c401786af082e052a09cc141005e07c40208162816f016c00f805d016e40bc20b9236816f178c00b81691cc5017602d805d173a40bc2a88065016e003c5d640b780b6005c02e8551173a40bc032820d001e30c420a93e71891017600f805c80cb02c42c9405b86ee016c032902f082e04e405b812903f23abc9df8dc2816f04e402d8065205e105c1bb80b719363abc1069075023a370a05bc139016e06049df8a74830304e48bb417d99363abc7f38dc28273016c032902f082e2e742168377027205f40948017225a4e7a0bed02f082e2e7421693db011a005c89681a68273016c032902f082e2e741bb8139088e04a40fc8f5b277e37ea09cc05b00ca40bc20b93db016e005c2308b8f035e0a340d340b780b60194046c3770239019602d822f0bc6019404680b702f238aa05bc05b06ee07dc046c05b0bc605a411791ad00cb016c2f1806502f20232053c3692869023602d821700cb08bc05b405b845e0ddc046806500b640bc1188415025204e4053800d277e2be403b413997f2083c0be40a7a77e2f4a02dc08d045e016a032c08d045e178c118806517462f7c1068b9d205e10b420a8bf9180a43d46048631027241346014065811a06cc1188065205e1054053808d041a05f487a81e5205e105401a85e31df618c40e0417d8cce3ae2032c08d045e0192053c08d014e05f40c086b282fb029c0468199173a111c5fe80111d7d029e0468231046a2e74817842d08ce10540538ba317fa301486390f10782300a053c231046a40bc20a817d043602341188235205e2e74233820d0d662e6c0534235846202341178c811c5a2f7c16d81e51c6908c6046822a840f128c9be4199845e023497d8e2a811b0ddc0468033033208d45ce902f07f610541188129085a178c00782070c6204e4956823f03c644b47068bd8847f313456c8bda840f44b41038bdc84630664046818102cd0666118801700e202b40078c21277e2f5a046c23f045e003c11a902f032a105412186a70332004c1248a9b15322ec40468bae84931be45e541998bc60ddc0a2819923022ed2121cba70f06406211fc22f032a017411b8195045e0174007902f082a2bc480c8baa847302b40054237a05e2e7424a841508ce154496a80cb208a166c2fe921726ed08d6117805c846308bc00b85d0845f11f40f7422ba11649ba114c3cb06dd07061bb800b038201d4113cc05001a350a111c4cd193508767658011181107be9e381ee842f178c0b441f18b6604fa0f7c01f0bc607c475a81ef03f205e4757420789a6278a0fcc37703ef128c09841f183de007c75a85e302d23abc251806a83df007c38641e583ce40620edc6c1139507369758c00838304cc18341bf80222fe20dacba30367003462c40a7801a0b6c6a081fd1a86029c310861514c9064e2da84e3204a125a0c7c13123ba02ca0b5c02f0bc61fb433c83f4803f178c00f8193036605e40c785e320020ddc00b801302d506ce00f8177032606cc0c7c0170026063a0d9c5e306ee005c0098c5f0d1a05aa0d3ce030df231d20c9c01f0bc62e4c95482a10d7905ae0a28d78803f064c007816b032a00cc0098bc70a961ca40ac801f259505ae009816b001e27ac5e4416b801e06540c9816b0bc60ddc0a2803300262f3c0d3820f014e074a0d3d1cf085a403a0c9c193001e004c5cf41938326003c10692972475065600b921e8327178c1bb8193028a003c5d390011769064e0c98195001e178c1bb8145034e42440218292834f312c3468c24832b178c1bb8193028a05ac007909107ae10540ca81998d1a1be462941959856134c8d44193802e178c1bb800f18421a340a28c368087103c20a854b0326000402141938f324c620bfc43d042a298a0bdc4e901fe20fa0b5c16b02f6005c009817f170e063e4f58d7682ff1cac1e485b10b22178c1bb91ff0a32042424c86b70ed905ee0b5817f101e005c0c7845b02f5063e4078b9b001e005c5d481858dae060e0ca90188303111c3e58495074d05fe0b589eb02fd05f60be91c082ff16c4007923a82f7118494b800f186505ae009800f002e05ac5e185e31ae205e620b87ab0d7905ae00b801302d6059a0bbc067286905ae2f18d7102d3105c9548a2706d20e2a0b3c00f0e3d059620a9090829f4c640a784e126d5058e2a589ad0eda485a020c59b0a9601042708b5482b31ed44014151801e30c20a7c6350a96178c4b787ce8297005c81841258a561cca091c07b234903f603d8027234627ac044402780f6009c0488e3301fa38b47138433160e482a07ece290b6638e47b68e2680f7009c2d7807b011216bc03d80a1841e47040ca81aa80f7389c3838e3880bb004c5dc405989aa4982022c19903a9009e0508059029e03f40488045004e049402e815900f5042e99584a1020f3fd41c7405d9d263a5429e92d31a55009e048802701fa053c318812300ba27ac318812300ba38d48e0928d23f607644c190071901011602c8091004e03f40a7862b024a041c02289eb08fa024471690351fe5011673880451d2901ee716807b1c6d041e091805d13d638b471a80f5841e10cc944405d9c66474474840598296041c0a780fd004e))))) (q (q (q (ReplayFast.packedGroup 6 0x195c31e40b981b202e214ccf5522663d5a05cc3750172002a144c4b70f7d09f61e287ae84eb105440e42738b6618e211ec367047909ae212879c82a702bc0a94043882e010a003c5af000d087e992821e84d318cc69942678a9a2082127c33508510936236925e840f0a4412882611ab907be1308d4c821f150c8cc40c38802463a060c09f0142030475a80c319423f9c6e481cd003e047c84480fc818702840a381cc80e7011c03983a68183028491e80a11da202840609239194103061b9809f014204c40e6409f8142007c04f8edd0182030c771810f20024de2087c28f0142007c12a8d3c8187028400f809f1dba030c76784a301b63b02061c09f003e028476e810f01864f1c9bc40c3803e028414684d5018634f2087c09f0183007c0508eb2813f0304050810f01a607bc04f8d3901b6351c02d940115f1027e060810f01a607bc050824d04ce3b2c1478255040e027c29f8c9b049e10e48638ec684cf02842d98585041e3b1c12ed28923f60f84960424d8182043c0f780a1003e09341478b8500b603f405682552706027c3608c6f1b9a096621c90c684ab135c061424d801a030408781ef0142007c8cf853f01fa02b406d840318120a3485983c3045e3ffc65441ef8182043c06980a11a7e3b0c0068c0101b642dc7768421050a3ba2087c0a1021e07bc12684a3040e070475f424da34243fca1741efa77e0302061c0c30905043e0508d3f002a3b0c87f8ed08183043c05080c1152a4eb4251805b1d5d03060508d370142043c06084a3018a00347578bf92166036c1e18ebb045e476410a8c98821f0284060810f03de070454a41ef8182043c25180a109aa3abc0f791e2821f028475840c181423ad204fc4a30142018404f8dc316762cdc103853f049a3b2c147824f1d8e12141f382511ffa0fa425484a507fa0304171810e849f02840ed8484849b4054976409f80120004050801f01b642cc1e1805b01fa100c5c29383097a04f404f85fc84970dd4094424989de441c57142438542112211fc097150508e60188198846b0434118cd7f01a635d20cbc28d032d08be8128a848447183c1fd81d90c2503962d780e481270f3404942179ed6051c6124209801e308a049c5b1012507e684a91fe83ef0f5c10441ef89aa46420e5cf9901d230ba0d9c391087a086c2288898835718c409741a786e608e20ccc373001503a6016811880bb343c6be8d7313aa02a46c74037806e007c07480af0332069c00b8013035606cc02e8c5e83673f9c91c8d0a83570e446618c5d1a12085494341a7806e03a4057847d002e004c0d581b31fce069a0d9cd0b17364fea0d5cfe1173635820ccc03701d202bc00f801318c6343c7f38d6281d300dc00f8199035606cc0098c65002604cc8f88d6d0b5e03a20e0c433228906ce0c981ab820a005c00981ab031e2c4491c93668357004c6b18013042a43d46c885af0b0a1be46c641998332005c00981a798c22e6c62f4199806e007c0cc80170026069c5cd81ab02fa3f9c9b341ab81da3d7a0d3c01309a2052c0864199802606645cd8d7c833335cc2518fb901a63dda02ed2a3212100de01b805d06f2005c0098c5d18be002c70c8a3118cd054e31a81528327004c631418398ce275462a418189da16cc8f04037a7d600dc00f80170026357c6b1820d232606ac1fd81b72122359a01bc105003e060400980171abe00dc37c8d688303004c007801703024f5c6c041819ae22f0c1068b8327ce360a02ed3c700b9043e580810e82670b9c022405d80ba18a2086cb9b1afd0176099805d003e2a34809820d086a01bc08681d680bb007c0998181002604146bf803700b9060600b920f030606aa099c1330302063e29f901283034fac00f914a82d7004c545414b898e4242099c01f026603b40a54133803e03b4009800f002e35cc0b591d1026500de1b983c300164b9c01b417d879a16c48b5416b97362e0c61d41638d1a3e920a8c5b31fdd052e0a8800f002e27ac0a541518df24f5c7e6414b98823eec50a8fa082673ef45cd8fa2820310f410a83ee80bb47446cb405b898e42da011c9e72781007e02d802300ba2e5400f8141026616dc2a581390c6a064c0b5405b804601745ca854b0bc6289c20b80af003e05f400f805b004601745ca8015269a31647f38d3680bb008c00f805d0202424a02ec023003e0174080c0b70455017602e80230c6a152c00f85e3093e127428a810102b2010c1f8820108d211b43cf806909e21f3a080c2230d1a3ffc10e828d09e22f4c0088dc2816f18d42a585e300021abc1fc8043092e0db482240658746113a02ec01f0e19008e00f805b00ba008c77381ef1c622e749ed842d0aaa3ba2011c05d00ca007c02d80b7004638c205bc37700ba01940b58105031d019602d801f00ba178c0b4923c80bb016c0e6801f80b6017400f8b9d205e15442168065016e105c9ed8023002e3eac2aa8fa880470ddc2a8902f02524f6c0b580330bc6025c1ed802327e605141cf81010396129c1b8859b0d7e095499b8082816f007c2a88b9d205e019402e842d0066016c00b80b702961d7c0078c470aaa31220a5c9eb1f5102de00b801f0aa22e74817806500ba110c019805b0bc60ddc0a8875f21e20f4c0a290450bfa147c253859b26ee0954371835d067a4c5200fc05d0066007c2f180b70a96) (ReplayFast.packedGroup 6 0x2a410a82911aa2462c79b421580fe3c1a0c9c0111889027604e928500b905ee7e9918b1b25027603f842f1e2d01760bd812100fe01740c98c9e80bb05ec090805d02f601fc04e81811dc5027603f805d013a1a34759405d82f60174090c2f907862b8c822405d813a05ec03f818906f60e44009805d1ac5027604e817b02420e2420b87088243027403f8ea0813b05ec04e81210712105c0ca81e985f209ca0cac00f1839048604e817b00fe060479c409d82f6065412783bd07120fec20b8415042a04845cd8651013a08747858c0d1e1a07a4706421d843a379c6d68a911bc504861c483bd05f202bc090859b15c6126a090c0af02420fb408c409d813a12ec91283bf0d45087632883b70532392a10ac0b72631065603f866a830b01ac06f40e981d209620bdc17b22f22e4c0bdc19502f6061410a8c97277e31bc057807104d232048008ca8842b0ac41508215015e0b3a10ac215035e0a3c035826904390a86157837505a602c405780cf1c4e36fc75382df05410b4e15782c5802201ac5fb42af9d3a085415780af05890abe134868d1d9506160ca817b030a02c405782d3055e0b9406782dd277e2794a098c6c85bb0dd46388c8319720bac2f0922905ba32f2172ccaf18ea27b462f42d3830a02bc16942df8bc20b762d9863302110b4e96182cf842a0b1683a82ce830b06540bd8185055e01c403582ab19062e940f0c1e121690abe0098c6a830b005c0ca806b030a0a6a150c2eb24520aba14fc2611aa1065603f819500fe05aa0bdc17b01bd09669988c2f001e3b020bdc07f027205ec0508195a5f23b020bdcea1002e3c5a092ccd3002e327a03fc07f09da16cc9e28b5e80ff01fc14f812500fe06241bd81951a12004c0bd82a0832b01fc092817b04b2004c74d81951931096662e8d6d1dd6352a092c07f053e01fc092818917360f0c0bd92e7054e004c6378dcb1b9a09646df42a79a0a0284683412580fe049414fc189078642cc25b8069207e062413cc0ab06d6091c92c8a02824b01fc092817b831202a41e190b3216e4b9c25b80690926490c0d2412580fe062415183df015204b413c817501fa0494146829115a6004c7554125824a05ec050829e82f7316c0098c96824b055c5158fe7024a004c1328ea8824b34d41318d5880ff01fc31a817b054e005462e8d6d1a960b140928d08858b3bac62e42a782f601fc31a8cc11eca1d9c78191d9054d05ee03f863502f6060c06f82c5002a0044169924f17790b160bd818300fe18d416282d3824a42a2162c17b0552077423081ae855316346a6417b80fe04b40bd82c5002a0aa462d8c692002315a154c0150552356c8448d308553005431a82c70e660aa42958ff11a5a42246ab42c582f604b400a82c518b6500463442c595a60b12168cfe71ab50b169f58fff1a3d05ee03f812d058a05ec1688c7482f704b431a84ef015e1ccc0bd852b04020f1c80a83a685a3381c163c68d259d0b1606282a3043611840ba82c5058d0b3e8c382ce855f0abc00b8702859f4e7c6e142959eca394478182950e590b1e66d8c87200232ba162c1dd056e3ffc71f42b783ba055c50c429b9d3a003c607407f80fe13b42d983df02424e242264113897e3b3203fc07f0226062414d818322ae0adc66d8cc10f0e3ff465742b780fe0a6c0898015056e3174635921518d10a6e03f8189136a044e03f811303124a1414d42c3841a0ba4890429b856e0a6c6a6800d181e455c15fd1611c7d0ade00a820722ae2b6c68f411380fe0f7c0c4811301be047c07e90891b163f8206fc0df25fa43a45e0411383124b0a03fc07f022631cc63f8c7d242a31c2089c2b7022601fc91882bf025a0b0c6668cc1199e321414a85431fe206b43888cc885870afc096828d0586337484b8c868587005462b909718d50afe9278ba7002233020c1c1831752003462f4183802a4f42089c07f07be044c05482bf058604b407e8183193232ac653912718b1060e009818318b90b0e05481b50026060c95a42bf997a325c65683b71975044e03f82df14c201fe03f8113057e4a146ea42bf822601fc15f848b025a1a347128dbb05d6405a15fc07f02260afc85442bd97aa0ace0068d0682270acc15e811305863bac7cb42c3825a3bac72f82c1841a4422089c12d1e26044c71e42bd856601fc15e82bf81520f0c85990b7096e01a423980ab0926070c93d42bda5e24afc61042b380fe493c15942bb89264452159c2b3056f0f0c85990b7096e01a42398ae285670acc15acf23002a3572159d3ff04573c8400a8d5a840f0044894407f80fe1c84103822b1ba648546e8422b8026450c68c42079b7e004c68d80131a32004c1ef8775025a03f417585430d5901fe03f8fe7030a06567758eba80ff01fc74d807f002635bc1ef807f256a04b407e81138a86440203fc07f20fa3ab203fc195002601fc1038da880ff004c00783df02262f3c0548b9b216612845e6807f232a2f220cac19504560ac676680151a9108ae1ef81130455065600b80131af60f7c0ca8113825a03f40ab82eb0a86044a157c50d1d950ab60078c3685570ba47ee42a98c6a13bc057927d107e0ee4360818913fd0a9e6f48125824a4402025c375078642dc387800b08e6012c8d942a5834645740d242a19b820624757429f8d4a329a14ec26323290a6e0c48f0281b3)) (q (ReplayFast.packedGroup 6 0x4b6460a40cf806e010408880d3028e01043c94037819e0e0c067803701da3302067c03700823d7c0208cfa80ff003460f4037a2c200dc1c18041199501b690287631bb900de02080371f3e01b40c04073a83a4bb2036c11102a244046578cdb280a337201bc07f00e601b401b93c50b66033c2798b5e819f14fc0c48d8901da31ba03fc073008201fa039c0a1258501b6020923d002e010491a4037829e05f40a791e723fe010401b8ec3008211340bd8072806f053c01b814f23ce10b48ff8041089a05ec79f80cf00da32d20bdc5b106ea025413e414f829e0e0c0bd4189a20232620c0d101198105ee020807f014203b4657414f8082053c77380c11d45053e00b8111808233ba067d14519dd024e020901e80ff3b0c0768c9a80e732840368ee880830444020807f06ea04a4067809100e60444067809301d645844f48f8081d745847834093808201fc057826900e605ec08880cf028e03ac8a6814f051e024c7fe417b819e0dd4020807f02520602075cf3b1e0e0bac0758252819f01fc2778041088e033c4044111808201fc05781890222051c0bd80170022196c5fc4189808201fc05783750252051c0bd930522c2010403f80af028e4bf40bd418180e61564391417b80fe02bc020818906ea09a40948073030205ec728418186ea010403f80af04d20444094818900e606043c39161030f3ff47354181808201fc0578269022201cc0c4814707be03f43c3815f1ffa0ab2088c07f015e01040a3811104d201cc0088c1f183a043c0958be082f73d9c0878f64822301fc0578041028e0624039812b1e46303c6a687871c7e04ec2a1811082eb005c0088bf680e705d4020807f015e13bc31a849b04920dd400589ff079601ca0bac04100fe02bc2778635093612e4100874b078e0e9a0b9d25b1b45057e8008eca82af4c0c7ae407f808201fc98693c50e95053e6c8800d188904866b180151eb903ce78f918b1a9903ae14f8ea081530a44128917d0cbd024e175817a80ff01fc049804080ff01fc07980a9024202840a78df71be237d46e091c103b2069412b80eb2165053e079807f02420104a008d6d001a30ac1e1822f216504860548f111e163c3c34490b3094218ea03fc041025601fa08dc28d207501fe03f820f1eda4efc01f8dba80ff0104095811b1b5a3794173814f1bc601fc6ed81211bce150c355414f85ce3fec8b08dbe82431b046f091610509046e07980a9023639347aa8a3122c23aaa08dc0a90522484c1288e4b04ca347a079c0f302363754050865b1b81046e08d80f3280246347b2411b844203ce020812b01e6046c6dd93c71bc9046e7b692ce81e70104095811a80ff03cc03f411b823608ac9e3876a82375004909924c81e716640208033088e0fd453c8473040213846d0409d967e2a0a03fc041088e08b4539405f8236017a02ec40121f5010603f809d008213bc05780f3263209a402e8121191e324c64a8c83190a1b4c147820319221c8c295813985d21ab2090c07f013a010405784ef2632048202ec0b900b9010604e81390082320c64293bf18d90106020807f03e20274090c121195a27a46674121a2c20172020c041013a04e46428041013a04e46418305222d010603f8121013a01046668cad2446445a020c09d00820bac0a78c7d1ffa31c20a7c2eb24524efc65e4041813a010454b409d80fe048404e40f780222f8206ec0111819033e11483a6813b010404e80cf01ee16cc31980dd029d03de067809d008201fc02e80f701e6055c9428e3c82af01fc07981570d1a41f474c4157a0fa393a07bc1391b7636f46d792151b5903ce2a680351fc609aa067c09d0082041413d815701ee16cc31980dd019e37544f48df8819f16cc31980dd020a13b40678651043611f41c882e702e608340d78a71143609fc140801502be1a0426f876520fe03cc1cf899e82e71bbc6f340f780824fac0b9820d22124fac02080f702ae01fc057806b002230b20b9c6ef1e2503de020809d01ee37541608df881ef0b9c16380f682af041402084610f0e075a0a7c1391b7a41f46d7409d813a01042d986c4819f4cec0b983410d09027604e80cf231a005416840cf9e423f9c7b2409d818a01fc09c805d013a053c06780150022055c6b483a1177d055e148815707423ffc5de41578d1a355a0a7c04100fe031409c8175013a0a8c035814f00222f847f38be2829f055c008827b1316414451a413980fe01742a68429016200d409c849f0c5e2d9c2eb9329034a0c5c13b413980fe00d405884290a9a0174270874f0cf22d9ca3282a4813b031415181750139010603f854b0272178c0208141029e00041fb8adf27020e8c3fc842a829f152c98c814f0746444204ec21b08c2194414a82b70d1a38fa020c07f0272178c02e8375229e010400083310d8219340d19077034901fe03f809d198a061c67a82e9013a01fc662818119e616cc31980dd18f2444c6594187813a01fc0c08cf3198a061c04893c71965060604e807f198a060463c8cb3042a485467a421589de027403f927d01224004659418180fe0274a008cb2813b01fc04e8189042a37b410a809d031201fc10e81811c25087610a805d013a062403f8ddb051e087488a4215813a060402e807f042a3dfc9278f3884e7056c127cc13001a354210ec1d920310856775807f013a) (q (ReplayFast.packedGroup 6 0x1e2036c04101a63c5a02dc023004e010402d83c3173601b40618edf01d2032c04f93791dc64ffc77240e98786008c04883750292002c5ff8031193e0794770879f0716012c628820081870284036c0271d42016c1e18023004e024406180e9208a02b403640e986ea052400780131789030e0208f3280db032c2508f39252a376a02dc023004e0244020805b1d82034c074405b82d6009e013809d004e01b402080db00b6008c1ba80c302523a346948b85051e3a2c81d8e8f033e1b0474440c38046009c02d80c300da0f0c1c583fb0082036c8228b9b01da086c05681a7009601f42fe931f0f3e11c41d3878b041e19c467e8813051e29b2076c0410ce23232036c027013a009c02080db00b601b488b40c38186027401340c380b6009c061804107860dd401180fd025204740569045009603fc95285fd0f3e1da48e040c3804e016c01180fd00f601045cd803701da0a3406140ed9b92385c9eb8c7a81873ffc81d8cfe80f70dd41e19045216e00c403983fb00820f9421683a70a2a17f49524047808e04f202dc027078601ec02d409d878601ee1c59045094201ea047c3c3097a01a4239827880f70fec8b7405b804e2e6c1e1802300820dd402d838b01b60fec03d80ed1e7e023c0948d5300da010481d918b1e8a1b047a0408f80820fec061407b87860e2c1fd8041208a047c11780c280e71644239813c80b70104722402780b6023c1ba804101a6009c005928500e60524018818280e7016c047802700464c14942804101a6051c00a8c56804f008c02d92fd0082034c1ba8149002e009a02dc08f00b601cc1ba809d01e601ec853810f02520ba498d8ffd250a10b49768cda80f703cc1ba811d00f6043e174853d2226043c2d992c0821f485470340f380823ebc174878100820dd408e91131bfd02761ba80df023a044c17480450236370a03dd24f1c1101ce02d808f00820dd4039807b01723ea404e8fb30b661d347d8820f251241d421692ed1c010276147868d19ae04a470082551aed01ee05083751d8a16c48f3842d00f618c4097820f25123b1a03dd1ff099216c40208cef01420dd476593cf1d8e02542848ec880e7016c047807300f603cc04e85b3041e0972079c375013a16cc3a6820f20ea380c125928519b102761ba9285249e495466d81291c0d01ee02083751eda3eb42d9874d1f564a3466a924f049637fa039c0a100820dd404f814917f601cc2d98631021215942ef8ec680e7028476583750d1a326ca0081291b85016e04780230082398c02d87871cda444c6d88073030d016e03d80fd1cca0dd402d85b30e9a399c8e08565251a47ec0ec8be5200e321a02dc0411cc639ac9e78e671cd60a3c360805a811f023c04e801106ea0104069814922510276011924c80f702e403d408f8046043c6a6808f013a3c6c05c857c811f010439d808f1e4502762db8e3f1a9a4f142d980411e322d2c5a783750c6204e40848caf0bbe092c78e85ff1bae18540098e9d258214b429b8565181e2a1404b809d075e3c7c262945d01e644dc2e092db1ff225f4141828b0d1e0ff416b82330e8902765428097075e44dc0d8809c827318c4084928d0bbe3c72087c0411e323c8408785b11e3604ec0a6873b02723c8a0a6cf21279e1b0478e41258872466c11183e4821f3c840208f19004638fc1ba81251d3a02e478d813b021e1cec9b78dd7023a0aa209dcd4d1e3e517403c41259a9a098409292dd1e45049679080411e320dd40878f1f28ba0a740fc8f1a821f4f3c04a8f1c818312b4995407984ca465202dce692316348a011c02300b603041e18b9b021e3de478390450942083c0a78f7b0f3e17f4011810f0182016c783804101b63dfc1e19045094204140928cc5041e47646f68d6317363de40a78f7b25ce308c09d814d1efa130c34484e9071a4c3c1d3807913b9053e876904c824b043c01181251d664a147834125821e008c8a5410fa78e043a090c66b1d41043e0118133021d030606080230241044669e800d17fd033e1328d508183008c02083750222033c06991610181033e067802322c23b02088c0cf0046043e8b08ea0819f028400b80231e2d030612c82e7202e04c4092405b804601047bb93c71e65008e060805b0045030602080c10046036c7c4810f1f1601041e18f0901b63e24822838b07f62e6c7c183e5280247ec2168def1f0a0e9c27486c1098503068b080c0818719c465a40c180462e6c1e1804101820e2c06d83fb07ca43ec2168eef1faa3d147ec83a7036e0a3c93384c9163503065cd8041006e3a8c02082e70e6e354a01bc0c101423b9a011c023006e033c08880c30946051c0d441118046010408880cf006e04140a7883102a2004461241518002025c0fa935b0eb6015a0a7c0410046033c01b83910022085a088c0cf0046362a067c023019e01047af80b91e0614fc0828fef23820fa41f38fdd0b66076421683fb0f0e43447b281a1033e13240e18f61074e4c9439840cf9fc2008e8b080cf0706033c0be8fef0b66185c29f8041072212141f483e70ac610b422a9043090e13242808571074e0ebc0a7802302223b2c7fe82eb03b63b320a7cb771d8a3ecc00989e70969044628080231d8e2cec765858f226e3ff40dd81b905c60b648a040238a02004c0db8ad90b8a1ba401184b4819f458406740ed9e7a) (ReplayFast.packedGroup 6 0xdc03984a300f501ce01380731d86040476092df1d8603d46e14101803e3a72039c037004e01cc0808d8b016200549ea8d1c820302bc0874073806e01cc251940880f700549a693bf1d4501ce0138ecd1d5e0ba47ee8e9c806f0404039803700f6009c4da91030b4504060398027023e00546c581011a91047e7578ecd20fa326a080c2e9020101ce03d802700e504261aa92b082034ac462c40e586f204a203dc027247a01ec013810f023e040496f810917da083c87a80e51ba1047e087811f1b8213549898482823f4f246e38bed041e007c95b8dd2821f370c75793bf1d39042621992df251e372a080d2df1b8101ee03d8027247901ee01b83df0272009c01b80f508660f7c1c8807b08a2086c961820f1132047497e407b9fbe132403d92c281eb10cc74e820f228a38ac1ef839d099201ec64d81b3023a037a03dd11904fe445a01bc03700f63acc99a80fc80f7009c035807b037e009c03d806b002201dc5ef93eb174500de01b801500e234f201bc02700e23b02013c037004e43fc759404b89e2404201bd0ff004e3a8408f8027006e3a840258c9f025e054c95d8ee48097083c095803f012100de0258ea3006e4efc6e440378096009c76e84331d460dcc01b811d039900de76e8101006e2a9c1f2404b804e0dcc0258433021e4b7c07a8dbf2302374498d8dd32472177c3188c6f028a04246e5809f20de04e2087c027021e04ec91c81b525ce0ebc905413b86e604a409cc1c101f9043e0138373038203f408e8129021e400c113404b804e3a84025811fa77e371a025c0271d42047c056804a825f009c750837307223b8408f811d02522ffc0fe8c9f08a2086c0f3817e823f4f1c048411b8b5e06aa07acdbf01ea3732087cc9701ea3292080d03507d101d683e8ca0804f009c69a80271d3601d40808ead21be172a080c2e92076094c12f825b16662cbc0eb8211041642ac39a800d17ee105ca1a920d075e3a8c8f48a69052d009e03a80270202043c96b820f023643d400681f71a8d046e5ef900103ee3022087d3bf004e01d401a811b021e50d480583cf0bf9046e00681a71a09043e01a93bf034e2f4a080cd37001a043a013c39107be009c00f81011a92047c00f8373222e00341468c0b023a374a089c417248104061c883df0556009a03ac07502023a6c7548d3506e63fe417482e71d5a389c2f18b7d028a3a8c9ce8eaa820301d4089801f02360aac6a493c704ca0944006828d051e302c1f18f01022e16bc0808caa8237351400692d7180d044e08981651d71044e1078667021f4b5c5fc407580ea2dd4384801f04ea46ec10f407582360e441ef802700ea34d47518ea91d4e3a947fc916725a6185416a82e709aa14ac71380cb1b7e44d464b407582360e441ef8027003e04bc0878d491dee3bbc77e93c725a601d49b68ff91c7614ac65591c31ba5043e00f82e9277e044c074810f1ff2428c68e412f841e4adc77f411b87220f7c013811b0bc21054957812f1a6a3aa48118e26825f178420a92af003e0aac08fd3c71c75046e1c883df004e0dcc08d8d351d523fe417482e71d5a2df4713411b803e0aac6a48ef71dfa4f1c0068e3b00ea302c05881311955044e6828ff91b9d04462579418821f3a8c71889e91ddd03cea14943481db16bc1eb909103ee055425340e9806a069a065c43d2729024e000875115c9009e0138eb28097012c11c8c9e80970dcc21e912d1b8e047408840278096009a03ec4a300ed01ee035926e8097012c7589179006a069c8238dc080db0fec2f7404b9d6601b474d8eb51d62012c64c80b100ed012e75b804b087a4a3c757407386f204c406f406d9d66009e0138e9a80973adc03a8eb9006310543cf8ae3071d009e714801f13d23af2011c3df004d002e02080230096016c7bb8f0700164e942518f5d01b650047bf400b8096016c78380730082008c04883750292002c6118031198a083403d83c3208a036c7bf91d903ca37b47bd806d00f901ee025805b004602441ba814902ad01ce020804b00b63ddc0118eb300f601cc9d284a31eba2e6c06d8f79136e3dfa03dc04b00b63c1a039c04b00b63acc1ba802301220524104405b8096008c02d8073013a0f0c1c583fb008219c403d8cc680e7010404e8e5680db1e7c2fe405b80aa196c025805b00da012c039405b8096008c02d80fc80e701040498f5e80ab012c0208055013a3c2202ac04b00aa01cc061c4a31e0501ce025802306ea3c0c71e814901b901b62518fe080b70dd40a4923300220dd40a490ea80ab012c0208f088097008c0208375004e024402d806d078641141c580db0186012c00080ad008e01cc02a82bb219608bc2fe8427254a148450181c503da0d7413b89768097008c013806d01860dd41e190450122116c06d814920de012c29080cb19e631140f28fd10f3e0802065c05b24aa030e03683c3208a008c01384a10082036c7998f3901864a5452b40c3804e01b41e1838b208a008c048845b00823ccc250906f263e42541d3406d80b6008c0138091008201b406180d3015a493c6fe40c3804e008c048806d06ea0524005803101964c0c06140cb8b66032c7b681928197058c66940c38046009c048837500b6002c018806d0722072c66981e51f461a347d2874d05863e9a036c023004e02441ba806d02924c0c78b4079895e)))) (q (q (ReplayFast.packedGroup 6 0x153401a80b111d61d7c0858136816f035462d4065808632fc0328cad0162320c1758c5b002a32bc0fc8ff9001a32ec0898ba480cb48c44758cbb18b6010c65f90611959010e0dc8635016e000462d81fb0bc6152c357938102822b7c0328497008605a20fdc1b903f332cc62d81690372010487f8cb082d3005465740d5801a2e9205bc1b9008232c431a81f901aa178c0b480b683f306e46578041196218d40088ba5172a03520fbc6c128b907d616482cd034507b60bb80b6839f004c75041af8cb64fa20d3c00d1821061631a849d0f3248220bac719020a3c620a6c07f1ab904fe0508026827302840df412d801a353a08acf2f1bb21e24148865f277a4a54128868722fe3cb2076c65b01423afa071c65b01423b4a070c017003d021e15e8d070026122c6df4007800e038202fc02d0b6629cc22384e70752080433c8477210a0fcc043805e800f064400593c502ca001c5c3872b027232bc83e8f2281132cb404440e1839603841b9811d0026355c5968d1e81c306440e580e301c24882071c1f9000e03b410181a681c3072c07080e3025a064409980fc81c700bc20b86af20fa076a070d0d901c20a4c96b84a101c64d1479f90031e65038e91c8dda81c310f4109860f03da18540fa40d5823e32ca015c5a70b3a0d7c19f8347035e4c7434286990cb9001e04b802b06ee01dc003811d03ee020c07180d501c22c84964814d022a16bc2e9813f111219fa0a6c3670482297208ac1cf06ca2a1a003c07703f2025c01580b303fe05d47f68083088604540c2814d24ae001a0bac1ff03fa08641ae835f03f608fc89c8175284a001e003867883ff01dc04b802b0406020c08a818503fe0dac120823e83ff07ec1b281fe840707f410c835f03ff073c11f41fd86d608ec11f41f9812e00ac1bc812b026202bc0fb8a89253507de11e821906ba2a1a0facddf225a3cf20f6cde1225a3cfa0f2cc17251e303a0edc0131ab9075e5d290f9197107360c880130ee1072e0c892c28387005c0dfc65b004d06ee050801e837302840dbc65b003d06d630a85eb27ca17a20d9c2f90bfa42ca0d7c33f148906ae06681eb04e205fa0d4c1eb28da08620d3c2431fd903360e28b3e8053072492883d7019a0b2c16485dd22aa00a2012c3d7039249ac84884930049026e805810b082e2b8c04d882283130de40c44193862e06120c4c0af0261061e0588090830b00ac93641838bbe49da066c0cd02a906060d8882e80b7016c1c54101871a2942055c2f90786040485992a5261e148439280aa80cf0804033841c82ff0d8c0f5946c82fb06340e4926b24a20f5c149831503fe192c1224173839249ac928932302e6439c1648a5e82af095c96e40b7816e0a241984137806a15340ab831528ca1fbc09b417b8a7a4b4a043c4470e7a021c1a2899080e302b4038417988021ac20bac02f082629220b9c1a12646439c010416b894207ca0b3c43507ca0dfc815416580d6002a0b1c1eb0341057e2f18ae082b304740484157834a068c15287e1026d05560e483d716d905461749282819b072406640478202011a0a7c37b02e5053601592c6827b05d414d413b82ce1aca053c179014d01561ef805480f700d403d4139808220c2069c04101a504d65c3800a825f37240208dc4824b10d4861839507d1047e7ef83951fe5044e25d900a821f08c42518d708217105c2a682670fae1cba084c4d72765041e1ef800a820b105481740f58bc6154481780352865029e00092a9082e029c1fb40df85ce1cda04fc00f187d023e21990f880eb004c0078bce806713544ed912c803f009c00f804122e2007c020802700ea32747588d3b0066009c020808f013e3b3a047c0410a962df40ac8e2d20463b5a03ac01f0082009c74f8eb102564f1c716404b815e012a00fc075001600cc00f808f1d363a7406982c4811f00cc03a800b0202011c0058b8705b6007c74d8ea717ee1e3c7134075804e45c401380751d9e00cc0478c9d013f084c013928d024a3b52047c02700ea3b3c7688eb10066023c7698e9f041e027c11c803f1c59023e1b9814b05260f5c7168129045e1aca03ac0270066007c74f405b826a0e3a019c02700660104758805b1c5a0104551405b804e00cc02d80410209016e01980b1004e010411c91708067016c0198ebd1d360d547ee403381be002c07a8033011e01d437b80d3030901d616d8b870212041c03a410998b234d45dd81e51a85041e2a082eb20121bbc5d1408f81ea00cc9f58caa8067037c0058101088e00cc07a808f021e3a74976815e81eb037c02d8e3b1a3a03d40848c8081eb002c08093a681bf016c0138edb1c5a037c3778c9c81bf38b47688d3b01be504475f40df9c5a3b442a080df02163b3a06fce2d0ea2044c57890b4811f034c08c405b804e023c1ef805b1a763b6c768853d2656128425681071d7d023e013808f06ee03d4082804701be01c408e811e820b3ac476d907d193903d61bb8105025201dc07a8101023f043c0698d8a82030f0c85982f904d9023e0058ece808f00d41bb82f9034e0f0c5c390450716011c04780ab254a091c2908a0281eb3ac474f93bf285d01ee058854d0fb101ce2a082eb0d59009e013803700e601ec6c580f5278e4b0a07ac0b1235501ee01b80730162009c7578e2b278e3a72039c027006e01cc3808eae80e7) (q (ReplayFast.packedGroup 6 0xde0dc80370722025a01bc0710e32021403880b100b6196c05080370cb60384076407180e206e403e407180b604e40428b9d085a029478c8071016b44b46eb40a5827202149ed805b173a10b400881e48147030c7844085800a0214051805b012e00549619361145a3552051c05b014a016c04280970d8202d45a181f71e324b0c01c93450915021602d8085014502d62628a2501620612052c54f03ee14ac2428f18810b003404240a380b644a46074097812e081c04b805b0551025e03e93db001502460088f1480fb2cf402dc091020a01f400280970046016c86c4097820a01f402d800b1e090246048801e80fb02440dd405b8d82024403e80270142016c21081cc80fb041404b812b037201f400240978082024400f81b921b1024608285df0cb6025c02080d70c6a2d0c2a7927d03061284002803b014601a46a7826501221afc33987991e5e106c8ca8f288147025c32d8105009a001204bc0a3012e196c08983fb020a477c00240978cb6025a051c10500150276148918a812f353c8ac8d4f02b6069a048c2d5244e1fba042c0111a99020e26c8a4080fb035c03e4081a472001203ed239013901a602090ff1e09018e0098d0c80af0b9c2f9405383723c12028cd4f168a3cac00a8f15234239041b98d4f001a304408e85a11e524a340da80b6809b02c411c9239016d00ee01d8057009a3cb4028800a809b3c3c00d815b00a5006e1b98f4f00363d040148f4922c2411c30a8e4b1bc604a406580b6803701340f690ff003501466ac817700a1013e94680b6809b3d5c03180b700d23d0402b804f000a0104796812b009a392a034c063016e3d5c034800500fa3c7c25181792636306c21981471e5901f6034800501923d5a034c06900c602dc0408de300fa07a48238f2c8103356403180b71eae01f40388f0f1c960ba42a081f3201212848058c1a80d33d5c7aa806900e23c3c0398e4a80fb01f478f40699eaa3d5c6f193ff1e1d018e88293ca80af356400a8f1e80a3003460d404f80a2306c085804f082e014e60d8051801a3562027cd59001a306c0f692411eae3c3c01ed07d016d00ee3228ea88043078c4c74005885e3c5c6a881cf000a3ccc01082731e6900162178f170076001479b403b9aa204447834005849e19ac750803b1e663c1c00580051e4900ee010920d1e6a10841274005800a411c8b081591bb500e6002811c80530634014402b8dde02da010c12100423ce43198f0700363cec2f28d51005600e479b86411ff212841758187100100e62f2801b1e0e35440158f3b11d602c44dc80908057099401540219e0e00e40108ea08073006c79d8f07053e4b72010c01b0bca0084015cf37102a4832010c0411e4a008425080cf0c810086822838f075e0fec2f781d9034a095c1cd80d904a1006e6a880131d42006c05880eb0121006e1278635100212dc03340198262001601c837306f203ec0c8865b000a07140fa9329019a4c9c010804f00a61314a2e82cb10321fc448288651252159c28980b501a9001607d865b06f20dd41bb8019000a13f43c4801b016e11441ba837702f6245a00dc37500320de407d865b000a1e2427e848b012e006c09b88cb00560d1442380c70fea02141bb80f1089100ae0288fec800b006c00c80050382025c015808302de00f2015c1c1012e006c09b801901f6169c2ce83470056021434281c906da4fca00dc0fb0cb60de41b981ab03d605fc0eb819317021314a2e889d11ba0744440401981f6196c1bc8373000a0314034801b0356058c0f5817f03ae064c0e481a505fe2e0418b869f098a517402b889d11ba22044948019064a08940a187f0803701a407d865b06ea0ddc0a080b7003605b41a280810379006e034837900120dd40ae80a300c603ec32d837900d2050405b800906e6169c1ba83770b3a00ec07784f701ce0c240d0801b00a613040b4817b11e224041be891280770ddc05b835d06ea00ec0de40a380c60294034814106ea0ddc225406381f6196c0348141016e00241ba8377014603bc19f845106ea0ddc03140a380d205c407f80a282e30de41ba84f480c705ec44c87c100c621020a0c009012e05c409b80ef0282146c073419381f607ac0bf8193034901a60e0808500a20ddc0e08085012e00241028069035204dc07781df08ce41b489c41a9835203ea0ebc0fb03d64c840bf41c181f6196c05b837506ee114410d81bd82f6084c44c415d8686057407780ff09e905761a4834301cd02061ba800506ee112c23684670cd901a61ba800506ee0d14126808102ba285c225405186ea0ddc2288097000a11242c8846708d249040288068810b001404b8fed010a0d1410c823d227607f20bdc43d08723c920b4c21b06ea0ddc22880b706e63c5c2308439113103ee0dc80fa82830de4004837509ea03ba01ec3790b4e0dd4002859d012e4a6c041813716b600f209bc005067e0d0404140fb86e64b0a06ac2b9213203ec1a981bc816f48c4032c065196a035465f80b7019232ca06ac0b7001603546588373016e32cc0328cb506b24b7c0e081d718e2047464140d58d82027605b80d5026e32c40328cb5013a32ca05bd23102ee02da09bcc5b00ca32d41c88cb30a6a05ec9b68c83197e31c41ac8373023a01941f283fb03ae044e360805a81ab035400f801318cd035632d8cba806b) (ReplayFast.packedGroup 6 0x6c23e8073018a02f433f407d8c920402028c0510009016e05580010036128c78a404980ea055c02c403381560124019803a80b306940d181d90301012600d847d00e6031400080ab09463c54059807505d2032400280931e564a0c83e8c11018602da019c0ab0002006c03a81111a9d000605180008013006c23e93a300e5000600d84a30136002403984d50002121ca11912d0a5614fc791842d15be0012004c01b00b600240028073003613540038075094600045a58b4f1e3635349a2912d006612942548431087617843b9858f090e012478e875525ba40ec0a8840904be096c14586192281002603992df0035001e03e801b00e6411c042807d0526128402c8b9b015601d400d807300123a7c94a8f2f0236001c8de408580fa01cc06285a1031a05ca02cc0ab00b201f400d847d010a001404986c8810b021403e80f90035016602c801f00fa01cc06281c702a9021602c807d0156006c23e8073018a3ab4928815504de00a202cc07d173602ac86c808501560164002808b00ea0ba42f987a4811701f400d80f300e5016600d807300b2021605581da80fb006c25180ab00fa02b478b407d8156006c03e807300ea128c0428f2327fe3c849a280ab003611f4250945d050e022c3664085803601f40398001010902be01b8e3e815b006c03992df00fb02ac00d84a31e2a002c055801b094602b47918075015e3c8417480b11d3a3fec01d808b00f902c6055801b094602e478a40af8156006c25180ad1e4601d40848072815b02ac00d84a31e2a16c403a8073015a07c436781dd007646e405c8e9c815b02ac00d84a300163c52055c0c700e9028e03a8073051a06b40d880730036135403a828d07364b14068407580ea006c23e81b90145026e0399047003501d600d805b037201d47828005003611f403980c5008e02ca03ac1b9020e3c1202dd04700e5006e0dc807500b6006ca05935880cb4e5c94784c9085a10cc05d8004803701d400d805b00ca007a04bc0d7015d019603291610162493405f80d7007602c40f690611c9d01d600d80b11c7a352c00a800d1e063034034800503da026c0158f1280cb010478280b100823a7c8b08e4080b719dc0c8801b0162000402d8d1f01fa09840078be100ca001c20c92dd1a2901960328e4c80b7006c0c892c301ae28c401d401b80ea006c784865b1d69006e02d801b00ea037c06a80d30156036c78c4075a432451c039828d227a01d4549801b046901d603980c5172202ca02dc073012e4814056805b0026354c89e8d9480b702b40398097018a006c059801f0cb63c9c0698f190cb63cf403a8257034a068c0ec81b1105e3cfc02d915b1e8902b604b801b015a035406c80d301bf3b4432d8f2681b302ac7938b9b1e31035603980c50166354c32d933e815b006c0568013021a35d2056c073012e481400d837b01a62a4c08740979e12359432d80ac8037006c8a48097018f4efc0394097803648647514065946601ca00dc65b1aa63c2404b8073018a02cc0638065017e006c13292dd1e8a179c3bd40c782b61dea032c073018a02cc00080bf0ef6057c7a282e901864ac403240c3a016105c415943500021fb42fe90cf024e421205fd0ff000902be7fc803a8157004c0db407580e64814128407381aa02bc0dc807300ea02ac75140ad80263ad2055cf09015a02268b08e4480eb0284039801326c901ce0398089026a01cc005807501aa01cc04480af003e029e0d980aa80eb01d40448073026a073203ac08900e6196c0538b87003e02fc8a180db00e902fe32d8073014e022400f8b872569029e0058072811306e425180891d3a035405780a3015a0afa044c0d5015e028c2518d4d015a037c71f40738946035405680af037202fc0c880731c7e4cbc053809301123922053c0d5015a03f2039c0bf032206e4039800523424b0a039c0bf0372030c0e580a72016178c250807303e63c4a039c0c301aa06e405f81cb014e178c0578093015a001c0448f5300e63d42061c0bf032206e496181b901aa02bc049802101862bec78640c383722cb40738d4a817f036405f80270372128c06a80ad015e031c0758e3f012639240618e4f02ee03b2077c79b016d03b617480d5015a06e49418be08187035405681b901d6128c71f8d1f0002057c06140eba2c2031e0dc80d5015a02bc0518e3d01263c340758f1303e6128480580c7181903ae0dc80d5015e028c6a5800102be039e0068c0c817f06e405f800501aa02b40dc8e3d015e468405140bf81b206e400280d5015a128c05f90ff1c7d02fe0dc84a305ce14fc8d08d4d017e121206cc4a301d6196c2b580eb01ce036402980ed234235f2076c0df036d03ae07384a301b23c948d08f1481cf0364073865b1a9e069c251865b1e2a00040af900b02d63cc2073c0d900a6035405780e7021e34ec0498b2d1b05039e06f801e81b303540568e41279a196c9fc40d58372021a067c013004d033632d80868197005c01340c783ce42d2061c00d17c1025e00a8f18810b178c019407d9e3a067479140719e0a46fc9ad825713e2390403e92dd1e61019e0588633100212dc6a78067034d00de0dc80850bbe025c038803706ee0514360803b0186016c79084d308fa07dc24140c3895600549538d5a814b037478140978372021438c93db281a05d2038c1b9012d))) (q (ReplayFast.packedGroup 6 0x13c00240218082000400e80d700a6008400f802b014200ea015c03d00820de459681e304c6003c8cd80730336039405b402181c63ca200ec001008200747ad804127e9007600e803d0002002402081b91e523cac78a86150312304402481e70bd90076000801d008606e40048041042600fc7958e41251a1c64002401d80020074174907d1fba02da00ec00900823f1c675919b251a079c7df8047187d000600e813900023c0c010813921fe018a010c0010272007405b843d04260024307839923360ebc786900303ce18540028f1b286a305a000c02102720074004803d018a000405b912f2562084c21e907d09920b9c0378589004649f41708e3f1c9200ac7234021827200c400080090272009c022802100263c2c8f58d56808b04e400c8031804e02dc018821300124f9c7864031a0fa0114897802305ce132493e805101f900ae21e879b225e185430583af0ca60e2c2e183fb0362486c706401d8196007432d92e4803b00ac00e8011006206e4606403189f2070c000922e8057032c00c865b076603ba00ec0cb0cb600247a380cb0cb60024786801d00ca008a00ec65b000241f49174009801201040158053003a196c8ad8f30803b00ac00e804101c215aa015c02b0062009c32d8009010d00ae018801d03723a6c781802b00960012015c0090372008c00e8f030056016c05b402b801206e4011802b074a3c4202dc0190256303402e8e3c80970e8406e402b837200240118085000a178403d8059005638f2018c1b9003a05840048023002e07bc96e401d801206e4011801d00620014025819100b648e405b801900fa30340f080fc80b7035c01d8009139e008a025c04101ae00740c88053013200241bc825310220ba402d809e803b0024020801d00a6012c011915b1d3d012e00e805301ae0024020865b1db6026496e401d837e00c405f4009803a007c00480a102a600f433b401d8012196c0f6800500d2054c01e4009801218d432d8037003a0e8400c80050086196c020807f1c824584782401d8012007401b804b0cb6458407b404b8012196c052401d8012196c01b80ab1c7d0026874801f01420384607805f000a010478a8635014e01fc021400181360de400081b9010200246078f1d02a2023c0354009807a012c0dc83790012009c00080570102035c8ad812900d6007404780668103015c02580410b6a002401381b90101026e02b804b008216d400480270372016400291df013602060c18086801306e402b804b0322003c05380d700120072025c1b9007a012c2958ff300c70164002405780ae070c04080b700c6009c882926a8103015c1bc8001040d018e00b805780c6009c02b809d016e02cc0408047039902ce04e806325850276031813e80af018c01380a100c6009c02b909100b20fec8ef866a80af00640318027007a303c02b80e51c7d018e01e83790cb649ac0ec8063000204a40be8afb1c7d018e93581d90cb601368cd80b6807b06e401e80630099025e8b08be080cf4584724406381760f7c0358023016e07b438c806300224fac5f04063a7d638fa01ec04d00be008c00c803c809b025c02680410372018c6a780151e2a035c01d8067013a3cba04bc04d008206e472082e71a9e005404b8f14809b018c026865b032e009a042c63301090136002804d22b6008c31a8084809b0014013813301fa01349614087a2b6008a031c0cd010e018c23e80a1025d018e05c80630cb600cc05980bb80b200f2059c65b0066008c0f692ce80d70014035802280c702ec32d8bed0176196c6eb80632472458405980b68177018c05cc0cf054d02ce03e8dac80c7010423e80870cb6018c09740b18cb6081a056c1b91e0502ae8b08f0280a7010402940a98cb6010409d40a7803204f2051d1a11c81026e00c814e8127006405b408b80323072000c00102610216000811e80ff0004092407d800208e203bc001023101d6000819880e70004081406b8002424a02fc0011729016e000814880b3000403b405180024c62024cc11080e3caa011c049000a008c15a40499aba01fc023c00100d5006600080188067196c0024023804601547984023800248e405b80190299006e02080a68013000408b400782ca000605580070036128c0048f210002008c00281f11e4601d423e8073018a02cc154805f0079008e00080ab00a9001e00080db001202ac00d847d000e3d440498005019246847ac80371c99001e000800b001202ac0118007006601247ac4023801200040558075008e3aac0118005170e0652023c0db00010026055800700ea006c03993bd00760a442518009207601443168f22801302ac0038075003601cc9de803b000206cc00540078156006c003800109463c6c00480db1e95002600480010156001c00d84a31e363d3400580338002006c23e8073018a08dc05940098002002c0558007003601cc26b911b1c8e128c78d800108fa011a000c0090002001c0558f28801302ac000801b00ea11f403980c5001219449de8033007618b408a405180e6006c26b8075090612840544009801200ce000803301563cc2004c009015600048df40098156000402880091e5602ac00080371c81014605580011e5e01d402d805904ae094413f86150bca001c03e80850da2182c21680ab0002006c23e8073018a02cc5ce8050810b) (q (ReplayFast.packedGroup 5 0x1c006865b182a411c00b80e917a9000e00f8003001a001c0058b870035000e003802700064604007865b1e22000c05b9239006645848238e4d01d23792007c0010006196c1c88373001e01f402c8019006605f48d080c90b6a39347238023033e392404a803b00f2347a001c0010cb63c2400180b700fa0222001c0010cb63d0c78480110722018401285b5247200cc001907d00450046000865b06e600ec0148f3d010645846ee8e45025203a405b92390065001e00f8007002202b432d801326b6095c12982e905ce02bc79140138cb60aa2008c007003e0044019865b1e3a3c0c0238c0f02a21e3c0098f228023001c00f865b1e3a0044006801524b6477a00ac65b0126000432d8f19086a063c71f80390169004632d8054800f007c00380330cb6004400a80471779005e32d80971819001e00f865b002e008c0038037005a0044083801d001a45840b3802a803b00dc71e853f201a0082003c01f035e0ffc32d8015003a079c5de8007003200340b380b6802f007c016801f006200cc32d803503e602c401780151a3e023403b80171a0d00d6000801f006200cc32d84a1095a497401a865b281d00d632d83a11aae352c8b092dd2076347c12b808d034a2d340ec942123d63552018c65b005a03048ad8d4a805b000432d927080431b0401d4017a68a0032002c0050395004e0108e3e800b004c6a58017000a07340098133082e2dd468f902f1aae06740ed4017839a19dc00b83df0322004c09980fd005a01d46a6400d80620284006801e806346fc006c00d0062196c60840318cb604b2006c65b001a00140388030801b0f7c0dc80051a9e00340238c10801f003c01a81b900b2001401e8f11007e1ce4056403f80fa468471e403d80b206e40028035003200f403e80a2801f003c00c803503720164002803f00fa05f48d08e46807f06e4110403d81223042007c03503720164002800f1d3e3ca48ed807d0296048a007c0590372001401a803d00fa048c29f90051d56003c045403d8372029a01ac1b900023c22003c011000e2ef2010c03701e900260338f0c800306e4000802100ae0024786803d004e49ac0ec80351e0600446068019009900f6010800100ae06e40048f0d03c6058401ac06d212100ae05b801917c100860dc802b000a0084004804100633cac94680928057008402f81b90046014c01e907d031202da010c02107be010400480a91e5630440f3919b03aa02dc03582e900a50086054800900823cac0028c1103ce101400ed1e503a500060048041000200747e28f2b0cb6083c94b8ed4803b0104000801d06f2014c01e80210cb6458472080350252) (ReplayFast.packedGroup 2 0x6e400280070002000c0064001800e007c00090ff0065000e06d80028003001c00180db000e00340238001003e196c02c818b016d00060058001003e001c02c865b016e0024074800f00223cfa004c01f0cb6016405b80090023079c8cd4009803e196c004400f801a001c00f865b208e0aca005c001003e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39884 : (runProg 6 (evenMask 217) (s39884,get4 s39884 0) p39884).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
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
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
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
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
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
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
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
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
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
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [63] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 10] [63] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 57] [63] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [63] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6253 := (m.poolC false [10, 33] [15] 0 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6295 := (m.poolC false [12, 17] [63] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 51] [63] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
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
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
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
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h50 h51 h55 h57 h67 h68 h74 h83 h85 h89 h110 h111 h114 h119 h126
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u2 (R u1 Z4 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u4 := (R u68 Z141 68)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u55 (R u49 (R u21 Z2694 21) 49) 55)
  have u62 := (R u126 Z3158 126)
  have u128 := (R u126 (R u112 (R u96 Z3306 96) 112) 126)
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
  have u135 := (R Z3384 u196 196)
  have u139 := (R Z3424 u196 196)
  have u141 := (R Z3445 u198 198)
  have u146 := (R Z3488 u194 194)
  have u147 := (R Z3500 u196 196)
  have u149 := (R Z3521 u198 198)
  have u153 := (R Z3559 u200 200)
  have u162 := (R Z3632 u194 194)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u180 := (R Z3793 u194 194)
  have u182 := (R Z3810 u194 194)
  have u183 := (R Z3820 u196 196)
  have good : Claims4 f s39884 := ⟨⟨⟨⟨⟨⟨(R u65 Z28 65),Z4124,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1146 u85 85),Z5184,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z1931,Z6952,Z1931,Z1931⟩,⟨(R Z2783 u114 114),Z7356,(R Z2783 u114 114),(R Z2783 u114 114)⟩⟩,⟨⟨Z346,Z4344,Z346,Z346⟩,⟨Z1362,Z5658,Z1362,Z1362⟩,⟨(R (R (R Z2105 u9 9) u33 33) u169 169),Z7068,(R (R (R Z2105 u9 9) u33 33) u169 169),(R (R (R Z2105 u9 9) u33 33) u169 169)⟩,⟨Z3049,Z7465,Z3049,Z3049⟩⟩,⟨⟨(R u68 Z611 68),Z4592,(R u68 Z611 68),(R u68 Z611 68)⟩,⟨(R u32 Z1520 32),Z6253,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2243 48),Z7161,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3432,Z7566,Z3432,Z3432⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4906,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u2 Z1727 2),Z6562,(R u2 Z1727 2),(R u2 Z1727 2)⟩,⟨(R u48 Z2458 48),(R Z7259 u74 74),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3829,(R Z7711 u89 89),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u68 (R (R Z188 u66 66) u67 67) 68),Z4174,(R u68 (R (R Z188 u66 66) u67 67) 68),(R u68 (R (R Z188 u66 66) u67 67) 68)⟩,⟨(R (R (R Z1200 u83 83) u85 85) u119 119),Z5227,(R (R (R Z1200 u83 83) u85 85) u119 119),(R (R (R Z1200 u83 83) u85 85) u119 119)⟩,⟨Z1969,(R Z6982 u89 89),Z1969,Z1969⟩,⟨(R (R Z2887 u119 119) u128 128),Z7390,(R (R Z2887 u119 119) u128 128),(R (R Z2887 u119 119) u128 128)⟩⟩,⟨⟨Z389,Z4402,Z389,Z389⟩,⟨(R Z1409 u89 89),Z6039,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2136,Z7088,Z2136,Z2136⟩,⟨(R Z3101 u128 128),(R Z7493 u83 83),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z652,Z4650,Z652,Z652⟩,⟨Z1572,Z6318,Z1572,Z1572⟩,⟨(R u112 Z2281 112),(R (R Z7191 u74 74) u89 89),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3465,(R Z7595 u83 83),Z3465,Z3465⟩⟩,⟨⟨(R (R Z932 u66 66) u114 114),Z4971,(R (R Z932 u66 66) u114 114),(R (R Z932 u66 66) u114 114)⟩,⟨Z1797,Z6886,Z1797,Z1797⟩,⟨(R u113 Z2515 113),(R Z7285 u74 74),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3885,Z7742,Z3885,Z3885⟩⟩⟩,⟨⟨⟨Z263,Z4224,Z263,Z263⟩,⟨(R u96 Z1238 96),Z5262,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2004,Z7010,Z2004,Z2004⟩,⟨(R (R (R (R Z2971 u50 50) u57 57) u62 62) u186 186),(R Z7414 u83 83),(R (R (R (R Z2971 u50 50) u57 57) u62 62) u186 186),(R (R (R (R Z2971 u50 50) u57 57) u62 62) u186 186)⟩⟩,⟨⟨Z478,Z4474,Z478,Z478⟩,⟨(R u96 Z1444 96),Z6115,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R (R Z2184 u74 74) u110 110),(R Z7118 u89 89),(R (R Z2184 u74 74) u110 110),(R (R Z2184 u74 74) u110 110)⟩,⟨(R u126 Z3189 126),Z7523,(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩,⟨⟨Z679,Z4733,Z679,Z679⟩,⟨(R u96 Z1604 96),Z6370,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2314,(R Z7209 u74 74),Z2314,Z2314⟩,⟨Z3617,(R Z7615 u83 83),Z3617,Z3617⟩⟩,⟨⟨(R Z1015 u4 4),Z5066,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨Z1847,(R Z6907 u74 74),Z1847,Z1847⟩,⟨(R (R (R Z2649 u50 50) u51 51) u180 180),(R Z7309 u89 89),(R (R (R Z2649 u50 50) u51 51) u180 180),(R (R (R Z2649 u50 50) u51 51) u180 180)⟩,⟨Z4020,Z7777,Z4020,Z4020⟩⟩⟩,⟨⟨⟨Z300,Z4282,Z300,Z300⟩,⟨Z1315,Z5368,Z1315,Z1315⟩,⟨(R u48 Z2047 48),(R Z7044 u74 74),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R (R (R Z3025 u51 51) u57 57) u187 187),Z7445,(R (R (R Z3025 u51 51) u57 57) u187 187),(R (R (R Z3025 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z550,Z4534,Z550,Z550⟩,⟨(R u21 Z1477 21),(R (R Z6182 u74 74) u83 83),(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨Z2217,Z7138,Z2217,Z2217⟩,⟨(R (R (R Z3261 u111 111) u119 119) u128 128),Z7541,(R (R (R Z3261 u111 111) u119 119) u128 128),(R (R (R Z3261 u111 111) u119 119) u128 128)⟩⟩,⟨⟨Z740,Z4778,Z740,Z740⟩,⟨(R u96 Z1645 96),(R Z6498 u89 89),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2352 48),(R (R Z7239 u74 74) u89 89),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3716,(R Z7692 u89 89),Z3716,Z3716⟩⟩,⟨⟨(R u21 Z1101 21),Z5120,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z1873,(R Z6933 u83 83),Z1873,Z1873⟩,⟨(R u113 Z2713 113),(R Z7327 u83 83),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z4070⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4138,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u21 Z1151 21),Z5211,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨Z1946,Z6957,Z1946,Z1946⟩,⟨(R u55 Z2807 55),Z7361,(R u55 Z2807 55),(R u55 Z2807 55)⟩⟩,⟨⟨(R Z351 u67 67),Z4358,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨Z1371,Z5733,Z1371,Z1371⟩,⟨Z2110,Z7073,Z2110,Z2110⟩,⟨Z3054,Z7469,Z3054,Z3054⟩⟩,⟨⟨Z622,Z4602,Z622,Z622⟩,⟨(R u32 Z1531 32),Z6274,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2253 48),(R (R Z7177 u74 74) u89 89),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3437,(R (R Z7581 u83 83) u89 89),Z3437,Z3437⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4912,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R Z1759 u114 114),Z6578,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u48 Z2466 48),(R Z7264 u74 74),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3858,(R Z7716 u89 89),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u68 (R Z193 u66 66) 68),Z4194,(R u68 (R Z193 u66 66) 68),(R u68 (R Z193 u66 66) 68)⟩,⟨(R u32 Z1209 32),Z5234,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R Z1975 u110 110),(R Z6989 u89 89),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R Z2892 u128 128),(R Z7400 u89 89),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R u68 Z398 68),Z4422,(R u68 Z398 68),(R u68 Z398 68)⟩,⟨Z1413,(R Z6050 u83 83),Z1413,Z1413⟩,⟨Z2143,Z7093,Z2143,Z2143⟩,⟨Z3121,(R Z7498 u83 83),Z3121,Z3121⟩⟩,⟨⟨Z658,Z4664,Z658,Z658⟩,⟨(R u32 Z1576 32),Z6338,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2292,(R Z7195 u74 74),Z2292,Z2292⟩,⟨Z3514,(R Z7599 u83 83),Z3514,Z3514⟩⟩,⟨⟨(R (R (R Z958 u17 17) u51 51) u147 147),Z4985,(R (R (R Z958 u17 17) u51 51) u147 147),(R (R (R Z958 u17 17) u51 51) u147 147)⟩,⟨(R Z1814 u67 67),Z6891,(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨(R u113 Z2519 113),(R Z7292 u74 74),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3978,Z7748,Z3978,Z3978⟩⟩⟩,⟨⟨⟨Z276,Z4234,Z276,Z276⟩,⟨(R u96 Z1245 96),Z5267,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R (R Z2024 u111 111) u119 119),Z7017,(R (R Z2024 u111 111) u119 119),(R (R Z2024 u111 111) u119 119)⟩,⟨(R u126 Z2985 126),(R Z7418 u83 83),(R u126 Z2985 126),(R u126 Z2985 126)⟩⟩,⟨⟨Z519,Z4490,Z519,Z519⟩,⟨(R u96 Z1451 96),(R Z6127 u89 89),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2189,(R Z7123 u89 89),Z2189,Z2189⟩,⟨(R (R u126 (R Z3205 u110 110) 126) u128 128),Z7528,(R (R u126 (R Z3205 u110 110) 126) u128 128),(R (R u126 (R Z3205 u110 110) 126) u128 128)⟩⟩,⟨⟨Z697,Z4740,Z697,Z697⟩,⟨(R u96 Z1608 96),(R (R Z6406 u83 83) u89 89),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2319,(R Z7214 u74 74),Z2319,Z2319⟩,⟨Z3654,(R Z7620 u83 83),Z3654,Z3654⟩⟩,⟨⟨(R u68 Z1031 68),Z5070,(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨Z1852,(R Z6911 u74 74),Z1852,Z1852⟩,⟨Z2661,Z7313,Z2661,Z2661⟩,⟨Z4034,Z7794,Z4034,Z4034⟩⟩⟩,⟨⟨⟨Z320,Z4294,Z320,Z320⟩,⟨Z1327,Z5459,Z1327,Z1327⟩,⟨(R u112 Z2061 112),(R Z7051 u74 74),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3031,Z7450,Z3031,Z3031⟩⟩,⟨⟨(R Z560 u67 67),Z4550,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u21 Z1484 21),(R Z6198 u74 74),(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨Z2224,Z7143,Z2224,Z2224⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7547,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z749,Z4800,Z749,Z749⟩,⟨(R u96 Z1650 96),(R Z6514 u89 89),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2402 48),(R (R Z7243 u74 74) u89 89),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3735,(R Z7697 u89 89),Z3735,Z3735⟩⟩,⟨⟨Z1114,Z5138,Z1114,Z1114⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),Z6938,(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R (R (R (R Z2755 u50 50) u53 53) u62 62) u182 182),(R Z7343 u89 89),(R (R (R (R Z2755 u50 50) u53 53) u62 62) u182 182),(R (R (R (R Z2755 u50 50) u53 53) u62 62) u182 182)⟩,Z4082⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z42 1) 2),Z4150,(R u2 (R u1 Z42 1) 2),(R u2 (R u1 Z42 1) 2)⟩,⟨(R u55 (R u21 Z1163 21) 55),Z5216,(R u55 (R u21 Z1163 21) 55),(R u55 (R u21 Z1163 21) 55)⟩,⟨Z1953,(R Z6962 u83 83),Z1953,Z1953⟩,⟨(R (R u55 (R (R Z2813 u51 51) u53 53) 55) u183 183),Z7370,(R (R u55 (R (R Z2813 u51 51) u53 53) 55) u183 183),(R (R u55 (R (R Z2813 u51 51) u53 53) 55) u183 183)⟩⟩,⟨⟨Z377,Z4378,Z377,Z377⟩,⟨Z1376,Z5879,Z1376,Z1376⟩,⟨Z2122,Z7079,Z2122,Z2122⟩,⟨Z3075,Z7474,Z3075,Z3075⟩⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u141 141),Z4622,(R (R (R Z643 u5 5) u9 9) u141 141),(R (R (R Z643 u5 5) u9 9) u141 141)⟩,⟨(R u96 Z1548 96),Z6294,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2260 48),(R Z7181 u74 74),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3454,(R (R Z7586 u83 83) u89 89),Z3454,Z3454⟩⟩,⟨⟨Z883,Z4916,Z883,Z883⟩,⟨Z1765,Z6602,Z1765,Z1765⟩,⟨(R u112 Z2481 112),(R Z7270 u74 74),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3863,(R Z7724 u89 89),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4202,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u32 Z1216 32),Z5241,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u55 Z1983 55),Z6994,(R u55 Z1983 55),(R u55 Z1983 55)⟩,⟨(R u113 Z2930 113),Z7404,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u65 Z450 65),Z4438,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u32 Z1420 32),Z6081,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2156,(R Z7098 u83 83),Z2156,Z2156⟩,⟨(R u126 Z3133 126),(R Z7513 u89 89),(R u126 Z3133 126),(R u126 Z3133 126)⟩⟩,⟨⟨Z666,Z4682,Z666,Z666⟩,⟨(R u32 Z1580 32),(R Z6350 u83 83),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2302,(R Z7200 u74 74),Z2302,Z2302⟩,⟨Z3566,(R Z7604 u83 83),Z3566,Z3566⟩⟩,⟨⟨Z989,Z5058,Z989,Z989⟩,⟨Z1819,Z6896,Z1819,Z1819⟩,⟨(R u113 Z2604 113),Z7297,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3990,Z7754,Z3990,Z3990⟩⟩⟩,⟨⟨⟨Z288,Z4250,Z288,Z288⟩,⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),Z5287,(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R (R Z2029 u111 111) u119 119),Z7028,(R (R Z2029 u111 111) u119 119),(R (R Z2029 u111 111) u119 119)⟩,⟨Z2999,(R Z7434 u89 89),Z2999,Z2999⟩⟩,⟨⟨(R (R (R Z536 u3 3) u9 9) u139 139),Z4502,(R (R (R Z536 u3 3) u9 9) u139 139),(R (R (R Z536 u3 3) u9 9) u139 139)⟩,⟨(R u96 Z1458 96),Z6138,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2201,Z7128,Z2201,Z2201⟩,⟨Z3211,Z7532,Z3211,Z3211⟩⟩,⟨⟨(R Z721 u110 110),Z4757,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R u32 Z1632 32),(R Z6413 u83 83),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z2341,(R (R Z7219 u74 74) u83 83),Z2341,Z2341⟩,⟨Z3671,(R Z7625 u83 83),Z3671,Z3671⟩⟩,⟨⟨(R u21 Z1044 21),Z5088,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u68 Z1857 68),(R Z6916 u74 74),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2673,Z7318,Z2673,Z2673⟩,⟨Z4052,Z7810,Z4052,Z4052⟩⟩⟩,⟨⟨⟨Z328,Z4314,Z328,Z328⟩,⟨Z1351,Z5536,Z1351,Z1351⟩,⟨(R u112 Z2070 112),(R Z7055 u83 83),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3037,Z7455,Z3037,Z3037⟩⟩,⟨⟨Z565,Z4560,Z565,Z565⟩,⟨Z1502,(R Z6210 u74 74),Z1502,Z1502⟩,⟨Z2231,Z7147,Z2231,Z2231⟩,⟨Z3337,Z7552,Z3337,Z3337⟩⟩,⟨⟨Z767,Z4808,Z767,Z767⟩,⟨(R (R u96 Z1658 96) u128 128),Z6541,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R u48 Z2406 48),(R Z7248 u74 74),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3759,(R Z7702 u89 89),Z3759,Z3759⟩⟩,⟨⟨Z1138,Z5143,Z1138,Z1138⟩,⟨Z1918,Z6943,Z1918,Z1918⟩,⟨(R u126 Z2762 126),(R Z7347 u89 89),(R u126 Z2762 126),(R u126 Z2762 126)⟩,Z4096⟩⟩⟩,⟨⟨⟨⟨(R u68 Z184 68),Z4164,(R u68 Z184 68),(R u68 Z184 68)⟩,⟨(R (R (R Z1196 u83 83) u85 85) u119 119),Z5223,(R (R (R Z1196 u83 83) u85 85) u119 119),(R (R (R Z1196 u83 83) u85 85) u119 119)⟩,⟨Z1960,(R Z6966 u83 83),Z1960,Z1960⟩,⟨Z2853,Z7380,Z2853,Z2853⟩⟩,⟨⟨Z382,Z4392,Z382,Z382⟩,⟨Z1396,Z6029,Z1396,Z1396⟩,⟨Z2131,(R Z7084 u89 89),Z2131,Z2131⟩,⟨Z3081,Z7488,Z3081,Z3081⟩⟩,⟨⟨Z647,Z4630,Z647,Z647⟩,⟨(R u126 (R u96 Z1558 96) 126),Z6310,(R u126 (R u96 Z1558 96) 126),(R u126 (R u96 Z1558 96) 126)⟩,⟨(R u112 Z2274 112),(R Z7186 u74 74),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3460,(R Z7590 u83 83),Z3460,Z3460⟩⟩,⟨⟨(R u2 Z900 2),Z4926,(R u2 Z900 2),(R u2 Z900 2)⟩,⟨(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),Z6641,(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u113 Z2511 113),(R Z7275 u74 74),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3881,Z7733,Z3881,Z3881⟩⟩⟩,⟨⟨⟨Z247,Z4214,Z247,Z247⟩,⟨(R u96 Z1229 96),Z5258,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u55 Z1993 55),Z7000,(R u55 Z1993 55),(R u55 Z1993 55)⟩,⟨Z2962,Z7409,Z2962,Z2962⟩⟩,⟨⟨Z472,Z4454,Z472,Z472⟩,⟨(R u32 Z1430 32),Z6106,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2165,(R Z7102 u83 83),Z2165,Z2165⟩,⟨(R u126 Z3141 126),(R Z7517 u89 89),(R u126 Z3141 126),(R u126 Z3141 126)⟩⟩,⟨⟨Z670,Z4706,Z670,Z670⟩,⟨(R u96 Z1600 96),Z6362,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2308,(R Z7205 u74 74),Z2308,Z2308⟩,⟨Z3591,(R Z7610 u83 83),Z3591,Z3591⟩⟩,⟨⟨Z996,Z5062,Z996,Z996⟩,⟨(R Z1843 u4 4),(R Z6902 u74 74),(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨Z2645,Z7301,Z2645,Z2645⟩,⟨Z4006,Z7769,Z4006,Z4006⟩⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4266,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨Z1309,Z5303,Z1309,Z1309⟩,⟨(R u48 Z2038 48),(R Z7039 u74 74),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3018,(R Z7438 u89 89),Z3018,Z3018⟩⟩,⟨⟨Z542,Z4522,Z542,Z542⟩,⟨Z1472,(R Z6174 u74 74),Z1472,Z1472⟩,⟨Z2209,Z7132,Z2209,Z2209⟩,⟨Z3234,Z7537,Z3234,Z3234⟩⟩,⟨⟨Z736,Z4773,Z736,Z736⟩,⟨(R u32 Z1639 32),(R Z6422 u83 83),(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R (R Z2345 u110 110) u111 111),(R (R Z7224 u74 74) u83 83),(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,⟨Z3707,(R Z7632 u83 83),Z3707,Z3707⟩⟩,⟨⟨Z1095,Z5107,Z1095,Z1095⟩,⟨(R u68 Z1863 68),Z6926,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R Z2677 u114 114),(R Z7323 u83 83),(R Z2677 u114 114),(R Z2677 u114 114)⟩,⟨Z4062,Z7832,Z4062,Z4062⟩⟩⟩,⟨⟨⟨Z336,Z4330,Z336,Z336⟩,⟨(R (R Z1357 u74 74) u89 89),Z5592,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨(R u112 Z2076 112),Z7060,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3045,Z7460,Z3045,Z3045⟩⟩,⟨⟨(R Z590 u4 4),Z4574,(R Z590 u4 4),(R Z590 u4 4)⟩,⟨(R Z1515 u89 89),(R Z6230 u74 74),(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R Z2238 u111 111),Z7153,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3394,Z7558,Z3394,Z3394⟩⟩,⟨⟨(R Z774 u111 111),Z4854,(R Z774 u111 111),(R Z774 u111 111)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6550,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2410 48),(R Z7255 u74 74),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3763,(R Z7706 u89 89),Z3763,Z3763⟩⟩,⟨⟨(R Z1142 u85 85),Z5160,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1923,(R Z6948 u89 89),Z1923,Z1923⟩,⟨(R u126 Z2774 126),(R Z7352 u89 89),(R u126 Z2774 126),(R u126 Z2774 126)⟩,Z4106⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),Z4126,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1147,Z5186,Z1147,Z1147⟩,⟨Z1932,Z6953,Z1932,Z1932⟩,⟨(R u55 Z2795 55),Z7357,(R u55 Z2795 55),(R u55 Z2795 55)⟩⟩,⟨⟨(R Z347 u67 67),Z4346,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨Z1363,Z5712,Z1363,Z1363⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R Z7069 u83 83),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z3050,Z7466,Z3050,Z3050⟩⟩,⟨⟨(R Z614 u74 74),Z4594,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u32 Z1521 32),Z6254,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2247 48),(R Z7173 u74 74),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3433,(R (R Z7578 u83 83) u89 89),Z3433,Z3433⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4907,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u2 Z1730 2),Z6569,(R u2 Z1730 2),(R u2 Z1730 2)⟩,⟨(R u48 Z2460 48),(R Z7260 u74 74),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3830,(R Z7712 u89 89),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u68 (R (R Z189 u66 66) u67 67) 68),Z4178,(R u68 (R (R Z189 u66 66) u67 67) 68),(R u68 (R (R Z189 u66 66) u67 67) 68)⟩,⟨Z1201,Z5228,Z1201,Z1201⟩,⟨(R Z1971 u110 110),(R Z6984 u89 89),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R (R Z2888 u119 119) u128 128),Z7395,(R (R Z2888 u119 119) u128 128),(R (R Z2888 u119 119) u128 128)⟩⟩,⟨⟨(R u68 Z391 68),Z4406,(R u68 Z391 68),(R u68 Z391 68)⟩,⟨(R (R Z1410 u83 83) u89 89),Z6042,(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,⟨Z2138,Z7089,Z2138,Z2138⟩,⟨(R Z3103 u128 128),(R Z7494 u83 83),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z654,Z4654,Z654,Z654⟩,⟨(R u32 Z1573 32),Z6322,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2285 112),(R Z7192 u74 74),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3467,(R Z7596 u83 83),Z3467,Z3467⟩⟩,⟨⟨(R (R Z933 u66 66) u114 114),Z4979,(R (R Z933 u66 66) u114 114),(R (R Z933 u66 66) u114 114)⟩,⟨Z1808,Z6887,Z1808,Z1808⟩,⟨(R u113 Z2516 113),(R Z7286 u74 74),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3886,Z7743,Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u2 Z265 2),Z4226,(R u2 Z265 2),(R u2 Z265 2)⟩,⟨(R u96 Z1241 96),Z5263,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2007,Z7011,Z2007,Z2007⟩,⟨(R u126 Z2973 126),(R Z7415 u83 83),(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨(R u2 Z479 2),Z4478,(R u2 Z479 2),(R u2 Z479 2)⟩,⟨(R u96 Z1445 96),(R Z6118 u83 83),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R (R Z2185 u74 74) u110 110),(R Z7119 u89 89),(R (R Z2185 u74 74) u110 110),(R (R Z2185 u74 74) u110 110)⟩,⟨(R u126 Z3191 126),Z7524,(R u126 Z3191 126),(R u126 Z3191 126)⟩⟩,⟨⟨Z680,Z4734,Z680,Z680⟩,⟨(R u96 Z1605 96),Z6377,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2315,(R Z7210 u74 74),Z2315,Z2315⟩,⟨Z3618,(R Z7616 u83 83),Z3618,Z3618⟩⟩,⟨⟨(R u68 Z1027 68),Z5067,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨(R u68 Z1848 68),(R Z6908 u74 74),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R (R (R Z2650 u50 50) u51 51) u180 180),Z7310,(R (R (R Z2650 u50 50) u51 51) u180 180),(R (R (R Z2650 u50 50) u51 51) u180 180)⟩,⟨Z4022,Z7780,Z4022,Z4022⟩⟩⟩,⟨⟨⟨Z308,Z4286,Z308,Z308⟩,⟨Z1316,Z5423,Z1316,Z1316⟩,⟨(R u48 Z2048 48),(R Z7045 u74 74),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3026,Z7446,Z3026,Z3026⟩⟩,⟨⟨Z551,Z4536,Z551,Z551⟩,⟨Z1478,(R (R Z6190 u74 74) u89 89),Z1478,Z1478⟩,⟨Z2218,Z7139,Z2218,Z2218⟩,⟨(R (R (R Z3262 u111 111) u119 119) u128 128),Z7544,(R (R (R Z3262 u111 111) u119 119) u128 128),(R (R (R Z3262 u111 111) u119 119) u128 128)⟩⟩,⟨⟨Z745,Z4779,Z745,Z745⟩,⟨(R u96 Z1646 96),(R Z6502 u89 89),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2359 48),(R (R Z7240 u74 74) u89 89),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3719,(R Z7694 u89 89),Z3719,Z3719⟩⟩,⟨⟨(R u21 Z1102 21),Z5122,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R (R (R Z1892 u33 33) u53 53) u165 165),(R Z6935 u89 89),(R (R (R Z1892 u33 33) u53 53) u165 165),(R (R (R Z1892 u33 33) u53 53) u165 165)⟩,⟨(R u113 Z2724 113),(R Z7329 u83 83),(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z4074⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),Z4142,(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨(R u55 (R u21 Z1152 21) 55),Z5212,(R u55 (R u21 Z1152 21) 55),(R u55 (R u21 Z1152 21) 55)⟩,⟨Z1948,Z6958,Z1948,Z1948⟩,⟨(R (R u55 (R (R Z2808 u51 51) u53 53) 55) u183 183),Z7363,(R (R u55 (R (R Z2808 u51 51) u53 53) 55) u183 183),(R (R u55 (R (R Z2808 u51 51) u53 53) 55) u183 183)⟩⟩,⟨⟨(R Z352 u67 67),Z4366,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨Z1372,Z5743,Z1372,Z1372⟩,⟨Z2113,Z7074,Z2113,Z2113⟩,⟨Z3060,Z7471,Z3060,Z3060⟩⟩,⟨⟨Z628,Z4606,Z628,Z628⟩,⟨(R u32 Z1533 32),Z6285,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2254 48),(R Z7178 u74 74),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3439,(R (R Z7582 u83 83) u89 89),Z3439,Z3439⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4913,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R Z1761 u66 66) u114 114),Z6582,(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,⟨(R u48 Z2467 48),(R Z7265 u74 74),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3860,(R Z7717 u89 89),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4196,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u32 Z1210 32),Z5235,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R Z1976 u110 110),(R Z6990 u89 89),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u113 Z2921 113),Z7401,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z403,Z4426,Z403,Z403⟩,⟨(R u32 Z1414 32),(R Z6058 u89 89),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2144,Z7094,Z2144,Z2144⟩,⟨(R (R (R (R Z3130 u53 53) u57 57) u62 62) u189 189),(R Z7499 u83 83),(R (R (R (R Z3130 u53 53) u57 57) u62 62) u189 189),(R (R (R (R Z3130 u53 53) u57 57) u62 62) u189 189)⟩⟩,⟨⟨Z659,Z4670,Z659,Z659⟩,⟨(R u32 Z1577 32),Z6342,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2295,(R Z7196 u74 74),Z2295,Z2295⟩,⟨Z3515,(R Z7600 u83 83),Z3515,Z3515⟩⟩,⟨⟨(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),Z5005,(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R Z1815 u67 67),Z6892,(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨(R u113 Z2520 113),Z7293,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3982,Z7749,Z3982,Z3982⟩⟩⟩,⟨⟨⟨Z277,Z4236,Z277,Z277⟩,⟨(R u96 Z1247 96),Z5272,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R Z2025 u111 111),Z7020,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨Z2988,(R Z7420 u83 83),Z2988,Z2988⟩⟩,⟨⟨Z522,Z4492,Z522,Z522⟩,⟨(R u96 Z1452 96),Z6130,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2191,(R Z7125 u89 89),Z2191,Z2191⟩,⟨(R (R u126 (R Z3207 u110 110) 126) u128 128),Z7529,(R (R u126 (R Z3207 u110 110) 126) u128 128),(R (R u126 (R Z3207 u110 110) 126) u128 128)⟩⟩,⟨⟨Z705,Z4751,Z705,Z705⟩,⟨Z1624,(R Z6409 u83 83),Z1624,Z1624⟩,⟨Z2338,(R (R (R Z7216 u74 74) u83 83) u89 89),Z2338,Z2338⟩,⟨Z3656,(R Z7621 u83 83),Z3656,Z3656⟩⟩,⟨⟨(R u68 Z1034 68),Z5072,(R u68 Z1034 68),(R u68 Z1034 68)⟩,⟨(R u68 Z1853 68),(R Z6912 u74 74),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2663,Z7314,Z2663,Z2663⟩,⟨Z4038,Z7796,Z4038,Z4038⟩⟩⟩,⟨⟨⟨(R (R (R Z321 u3 3) u5 5) u135 135),Z4298,(R (R (R Z321 u3 3) u5 5) u135 135),(R (R (R Z321 u3 3) u5 5) u135 135)⟩,⟨Z1330,Z5524,Z1330,Z1330⟩,⟨(R u112 Z2064 112),(R Z7052 u74 74),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3032,Z7451,Z3032,Z3032⟩⟩,⟨⟨(R Z562 u67 67),Z4554,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨Z1485,(R Z6202 u74 74),Z1485,Z1485⟩,⟨Z2225,Z7144,Z2225,Z2225⟩,⟨Z3331,Z7549,Z3331,Z3331⟩⟩,⟨⟨Z761,Z4802,Z761,Z761⟩,⟨(R u96 Z1652 96),(R Z6525 u89 89),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2403 48),(R (R Z7245 u74 74) u89 89),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3737,(R Z7698 u89 89),Z3737,Z3737⟩⟩,⟨⟨Z1133,Z5139,Z1133,Z1133⟩,⟨Z1899,Z6939,Z1899,Z1899⟩,⟨(R (R (R (R Z2756 u50 50) u53 53) u62 62) u182 182),(R Z7344 u89 89),(R (R (R (R Z2756 u50 50) u53 53) u62 62) u182 182),(R (R (R (R Z2756 u50 50) u53 53) u62 62) u182 182)⟩,Z4086⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z43 1) 2),Z4154,(R u2 (R u1 Z43 1) 2),(R u2 (R u1 Z43 1) 2)⟩,⟨(R u55 (R u21 Z1164 21) 55),Z5217,(R u55 (R u21 Z1164 21) 55),(R u55 (R u21 Z1164 21) 55)⟩,⟨Z1954,(R Z6963 u83 83),Z1954,Z1954⟩,⟨Z2840,Z7375,Z2840,Z2840⟩⟩,⟨⟨(R Z378 u4 4),Z4382,(R Z378 u4 4),(R Z378 u4 4)⟩,⟨Z1378,(R Z5887 u74 74),Z1378,Z1378⟩,⟨Z2125,Z7080,Z2125,Z2125⟩,⟨Z3077,Z7476,Z3077,Z3077⟩⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u141 141),Z4624,(R (R (R Z644 u5 5) u9 9) u141 141),(R (R (R Z644 u5 5) u9 9) u141 141)⟩,⟨(R u126 (R u96 Z1549 96) 126),Z6295,(R u126 (R u96 Z1549 96) 126),(R u126 (R u96 Z1549 96) 126)⟩,⟨(R u48 Z2261 48),(R Z7182 u74 74),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3455,(R (R Z7587 u83 83) u89 89),Z3455,Z3455⟩⟩,⟨⟨Z894,Z4922,Z894,Z894⟩,⟨Z1770,Z6610,Z1770,Z1770⟩,⟨(R u112 Z2483 112),(R Z7271 u74 74),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3864,(R Z7726 u89 89),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4206,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u32 Z1218 32),Z5242,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u55 Z1989 55),Z6995,(R u55 Z1989 55),(R u55 Z1989 55)⟩,⟨(R u113 Z2933 113),Z7405,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z4442,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R u32 Z1424 32),Z6090,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2159,(R Z7099 u83 83),Z2159,Z2159⟩,⟨(R u126 Z3134 126),(R Z7514 u89 89),(R u126 Z3134 126),(R u126 Z3134 126)⟩⟩,⟨⟨Z667,Z4690,Z667,Z667⟩,⟨(R u32 Z1581 32),(R Z6351 u83 83),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2304,(R Z7201 u74 74),Z2304,Z2304⟩,⟨Z3572,(R Z7605 u83 83),Z3572,Z3572⟩⟩,⟨⟨Z990,Z5059,Z990,Z990⟩,⟨Z1821,Z6898,Z1821,Z1821⟩,⟨(R u113 Z2615 113),Z7298,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3994,Z7757,Z3994,Z3994⟩⟩⟩,⟨⟨⟨Z289,Z4254,Z289,Z289⟩,⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),Z5288,(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2030,Z7029,Z2030,Z2030⟩,⟨Z3005,(R Z7435 u89 89),Z3005,Z3005⟩⟩,⟨⟨(R (R (R Z538 u3 3) u9 9) u139 139),Z4510,(R (R (R Z538 u3 3) u9 9) u139 139),(R (R (R Z538 u3 3) u9 9) u139 139)⟩,⟨Z1463,Z6142,Z1463,Z1463⟩,⟨Z2203,Z7129,Z2203,Z2203⟩,⟨(R u55 Z3222 55),Z7533,(R u55 Z3222 55),(R u55 Z3222 55)⟩⟩,⟨⟨(R (R Z723 u74 74) u110 110),Z4763,(R (R Z723 u74 74) u110 110),(R (R Z723 u74 74) u110 110)⟩,⟨(R u32 Z1633 32),(R Z6414 u83 83),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R (R Z2342 u110 110) u111 111),(R (R Z7220 u74 74) u83 83),(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,⟨Z3672,(R Z7626 u83 83),Z3672,Z3672⟩⟩,⟨⟨(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),Z5091,(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨Z1858,Z6918,Z1858,Z1858⟩,⟨Z2674,Z7319,Z2674,Z2674⟩,⟨Z4054,Z7816,Z4054,Z4054⟩⟩⟩,⟨⟨⟨Z330,Z4318,Z330,Z330⟩,⟨(R (R Z1354 u74 74) u89 89),Z5537,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R u112 Z2071 112),(R Z7057 u89 89),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3042,Z7456,Z3042,Z3042⟩⟩,⟨⟨(R Z586 u4 4),Z4562,(R Z586 u4 4),(R Z586 u4 4)⟩,⟨Z1508,(R Z6214 u74 74),Z1508,Z1508⟩,⟨Z2235,Z7150,Z2235,Z2235⟩,⟨Z3339,Z7554,Z3339,Z3339⟩⟩,⟨⟨Z771,Z4822,Z771,Z771⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6542,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2407 48),(R Z7249 u74 74),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3760,(R Z7703 u89 89),Z3760,Z3760⟩⟩,⟨⟨Z1139,Z5144,Z1139,Z1139⟩,⟨Z1919,Z6944,Z1919,Z1919⟩,⟨Z2764,(R Z7348 u89 89),Z2764,Z2764⟩,Z4098⟩⟩⟩,⟨⟨⟨⟨(R u68 Z185 68),Z4166,(R u68 Z185 68),(R u68 Z185 68)⟩,⟨(R (R (R Z1197 u83 83) u85 85) u119 119),Z5224,(R (R (R Z1197 u83 83) u85 85) u119 119),(R (R (R Z1197 u83 83) u85 85) u119 119)⟩,⟨Z1962,(R Z6968 u83 83),Z1962,Z1962⟩,⟨Z2866,Z7381,Z2866,Z2866⟩⟩,⟨⟨Z383,Z4394,Z383,Z383⟩,⟨Z1405,Z6031,Z1405,Z1405⟩,⟨Z2133,Z7085,Z2133,Z2133⟩,⟨Z3086,(R (R Z7490 u83 83) u89 89),Z3086,Z3086⟩⟩,⟨⟨Z648,Z4634,Z648,Z648⟩,⟨(R u96 Z1559 96),Z6313,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2275 112),(R Z7187 u74 74),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3462,(R Z7591 u83 83),Z3462,Z3462⟩⟩,⟨⟨(R (R (R Z905 u17 17) u50 50) u146 146),Z4930,(R (R (R Z905 u17 17) u50 50) u146 146),(R (R (R Z905 u17 17) u50 50) u146 146)⟩,⟨(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),Z6642,(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u113 Z2512 113),(R Z7280 u74 74),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3882,Z7734,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u2 Z259 2),Z4216,(R u2 Z259 2),(R u2 Z259 2)⟩,⟨(R u96 Z1232 96),Z5259,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u55 Z1994 55),Z7001,(R u55 Z1994 55),(R u55 Z1994 55)⟩,⟨(R (R (R (R Z2967 u50 50) u57 57) u62 62) u186 186),Z7410,(R (R (R (R Z2967 u50 50) u57 57) u62 62) u186 186),(R (R (R (R Z2967 u50 50) u57 57) u62 62) u186 186)⟩⟩,⟨⟨(R u2 Z473 2),Z4458,(R u2 Z473 2),(R u2 Z473 2)⟩,⟨(R u32 Z1431 32),Z6110,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2170,(R Z7104 u83 83),Z2170,Z2170⟩,⟨Z3145,(R Z7520 u89 89),Z3145,Z3145⟩⟩,⟨⟨Z676,Z4710,Z676,Z676⟩,⟨(R u96 Z1601 96),Z6363,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2310,(R Z7206 u74 74),Z2310,Z2310⟩,⟨Z3614,(R Z7611 u83 83),Z3614,Z3614⟩⟩,⟨⟨Z998,Z5063,Z998,Z998⟩,⟨(R Z1844 u4 4),(R Z6903 u74 74),(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨Z2646,Z7305,Z2646,Z2646⟩,⟨Z4010,Z7770,Z4010,Z4010⟩⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4270,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨Z1310,Z5304,Z1310,Z1310⟩,⟨(R u48 Z2039 48),(R (R Z7040 u74 74) u83 83),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R (R (R Z3020 u51 51) u57 57) u187 187),(R Z7439 u89 89),(R (R (R Z3020 u51 51) u57 57) u187 187),(R (R (R Z3020 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z544,Z4526,Z544,Z544⟩,⟨(R u21 Z1474 21),(R Z6177 u74 74),(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨Z2212,Z7135,Z2212,Z2212⟩,⟨Z3250,Z7538,Z3250,Z3250⟩⟩,⟨⟨Z737,Z4774,Z737,Z737⟩,⟨(R u32 Z1642 32),(R Z6438 u83 83),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R Z2346 u110 110),(R (R Z7225 u74 74) u83 83),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3708,(R Z7688 u89 89),Z3708,Z3708⟩⟩,⟨⟨(R u21 Z1096 21),Z5110,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R u68 Z1864 68),Z6927,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R Z2678 u114 114),(R Z7324 u83 83),(R Z2678 u114 114),(R Z2678 u114 114)⟩,⟨Z4064,Z7835,Z4064,Z4064⟩⟩⟩,⟨⟨⟨Z340,Z4334,Z340,Z340⟩,⟨(R (R Z1358 u74 74) u89 89),Z5601,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨Z2079,Z7061,Z2079,Z2079⟩,⟨Z3046,Z7461,Z3046,Z3046⟩⟩,⟨⟨(R Z591 u4 4),Z4578,(R Z591 u4 4),(R Z591 u4 4)⟩,⟨(R (R Z1517 u85 85) u89 89),Z6234,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R Z2240 u111 111),Z7155,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3395,Z7559,Z3395,Z3395⟩⟩,⟨⟨(R Z775 u111 111),Z4878,(R Z775 u111 111),(R Z775 u111 111)⟩,⟨Z1712,Z6557,Z1712,Z1712⟩,⟨(R u48 Z2411 48),(R Z7256 u74 74),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3764,(R Z7707 u89 89),Z3764,Z3764⟩⟩,⟨⟨(R Z1143 u85 85),Z5173,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z1924,Z6949,Z1924,Z1924⟩,⟨(R u126 Z2775 126),Z7353,(R u126 Z2775 126),(R u126 Z2775 126)⟩,Z4110⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z4130,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1148,Z5197,Z1148,Z1148⟩,⟨Z1934,Z6954,Z1934,Z1934⟩,⟨(R u55 Z2796 55),Z7359,(R u55 Z2796 55),(R u55 Z2796 55)⟩⟩,⟨⟨(R Z348 u67 67),Z4350,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨Z1369,Z5720,Z1369,Z1369⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R Z7071 u89 89),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z3051,Z7467,Z3051,Z3051⟩⟩,⟨⟨Z618,Z4596,Z618,Z618⟩,⟨(R u32 Z1522 32),Z6262,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2248 48),(R Z7174 u74 74),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3434,(R (R Z7579 u83 83) u89 89),Z3434,Z3434⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4910,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R (R Z1733 u33 33) u50 50) u162 162),Z6570,(R (R (R Z1733 u33 33) u50 50) u162 162),(R (R (R Z1733 u33 33) u50 50) u162 162)⟩,⟨(R u48 Z2461 48),(R Z7262 u74 74),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3831,(R Z7713 u89 89),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u68 (R (R Z190 u66 66) u67 67) 68),Z4186,(R u68 (R (R Z190 u66 66) u67 67) 68),(R u68 (R (R Z190 u66 66) u67 67) 68)⟩,⟨(R u32 Z1203 32),Z5230,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R Z1972 u110 110),(R Z6985 u89 89),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R (R Z2890 u119 119) u128 128),Z7397,(R (R Z2890 u119 119) u128 128),(R (R Z2890 u119 119) u128 128)⟩⟩,⟨⟨(R u68 Z392 68),Z4410,(R u68 Z392 68),(R u68 Z392 68)⟩,⟨(R Z1411 u83 83),Z6045,(R Z1411 u83 83),(R Z1411 u83 83)⟩,⟨Z2140,Z7090,Z2140,Z2140⟩,⟨(R Z3104 u128 128),(R Z7495 u83 83),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z656,Z4658,Z656,Z656⟩,⟨(R u32 Z1574 32),Z6326,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2286 112),(R Z7193 u74 74),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3510,(R Z7597 u83 83),Z3510,Z3510⟩⟩,⟨⟨(R (R Z934 u66 66) u114 114),Z4980,(R (R Z934 u66 66) u114 114),(R (R Z934 u66 66) u114 114)⟩,⟨Z1812,(R Z6888 u83 83),Z1812,Z1812⟩,⟨(R u113 Z2517 113),(R Z7290 u74 74),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3974,Z7746,Z3974,Z3974⟩⟩⟩,⟨⟨⟨Z267,Z4230,Z267,Z267⟩,⟨(R u96 Z1242 96),Z5264,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2010,Z7014,Z2010,Z2010⟩,⟨(R u126 Z2978 126),(R Z7416 u83 83),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨Z512,Z4482,Z512,Z512⟩,⟨(R u96 Z1446 96),(R Z6119 u83 83),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R (R Z2187 u74 74) u110 110),(R Z7120 u89 89),(R (R Z2187 u74 74) u110 110),(R (R Z2187 u74 74) u110 110)⟩,⟨(R u126 Z3193 126),Z7525,(R u126 Z3193 126),(R u126 Z3193 126)⟩⟩,⟨⟨Z694,Z4736,Z694,Z694⟩,⟨(R u96 Z1606 96),Z6381,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2316,(R Z7212 u74 74),Z2316,Z2316⟩,⟨Z3619,(R Z7617 u83 83),Z3619,Z3619⟩⟩,⟨⟨(R u68 Z1029 68),Z5068,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨Z1850,(R Z6909 u74 74),Z1850,Z1850⟩,⟨(R (R (R Z2651 u50 50) u51 51) u180 180),Z7311,(R (R (R Z2651 u50 50) u51 51) u180 180),(R (R (R Z2651 u50 50) u51 51) u180 180)⟩,⟨Z4026,Z7782,Z4026,Z4026⟩⟩⟩,⟨⟨⟨Z309,Z4288,Z309,Z309⟩,⟨Z1317,Z5427,Z1317,Z1317⟩,⟨(R u48 Z2050 48),(R Z7046 u74 74),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3029,Z7447,Z3029,Z3029⟩⟩,⟨⟨Z557,Z4538,Z557,Z557⟩,⟨(R u21 Z1480 21),(R Z6193 u74 74),(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨Z2219,Z7140,Z2219,Z2219⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7545,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z747,Z4780,Z747,Z747⟩,⟨(R u96 Z1648 96),(R Z6506 u89 89),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2361 48),(R (R Z7241 u74 74) u89 89),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3724,(R Z7695 u89 89),Z3724,Z3724⟩⟩,⟨⟨(R u21 Z1104 21),Z5127,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),Z6936,(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,⟨Z2734,(R Z7330 u83 83),Z2734,Z2734⟩,Z4078⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z40 1) 2),Z4146,(R u2 (R u1 Z40 1) 2),(R u2 (R u1 Z40 1) 2)⟩,⟨(R u21 Z1160 21),Z5213,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z1950,(R (R Z6960 u83 83) u89 89),Z1950,Z1950⟩,⟨(R (R u55 (R (R Z2809 u51 51) u53 53) 55) u183 183),Z7364,(R (R u55 (R (R Z2809 u51 51) u53 53) 55) u183 183),(R (R u55 (R (R Z2809 u51 51) u53 53) 55) u183 183)⟩⟩,⟨⟨Z353,Z4370,Z353,Z353⟩,⟨Z1374,Z5744,Z1374,Z1374⟩,⟨Z2116,Z7075,Z2116,Z2116⟩,⟨Z3061,Z7472,Z3061,Z3061⟩⟩,⟨⟨Z634,Z4610,Z634,Z634⟩,⟨(R u96 Z1546 96),Z6286,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2255 48),(R Z7179 u74 74),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3451,(R (R Z7583 u83 83) u89 89),Z3451,Z3451⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4914,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R Z1762 u66 66) u114 114),Z6590,(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,⟨(R u48 Z2469 48),(R Z7267 u74 74),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3861,(R Z7720 u89 89),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4198,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u32 Z1212 32),Z5236,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1977,(R Z6991 u89 89),Z1977,Z1977⟩,⟨(R u113 Z2924 113),Z7402,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u65 Z443 65),Z4430,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u32 Z1418 32),Z6062,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2145,(R (R Z7096 u83 83) u89 89),Z2145,Z2145⟩,⟨(R (R (R Z3131 u53 53) u57 57) u189 189),(R Z7500 u83 83),(R (R (R Z3131 u53 53) u57 57) u189 189),(R (R (R Z3131 u53 53) u57 57) u189 189)⟩⟩,⟨⟨Z660,Z4674,Z660,Z660⟩,⟨(R u32 Z1578 32),Z6346,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2300,(R Z7197 u74 74),Z2300,Z2300⟩,⟨Z3563,(R Z7602 u83 83),Z3563,Z3563⟩⟩,⟨⟨(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),Z5007,(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R Z1817 u67 67),Z6894,(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨(R (R u113 Z2521 113) u114 114),(R Z7294 u83 83),(R (R u113 Z2521 113) u114 114),(R (R u113 Z2521 113) u114 114)⟩,⟨Z3984,Z7752,Z3984,Z3984⟩⟩⟩,⟨⟨⟨Z283,Z4238,Z283,Z283⟩,⟨Z1250,Z5280,Z1250,Z1250⟩,⟨(R (R Z2027 u111 111) u119 119),Z7022,(R (R Z2027 u111 111) u119 119),(R (R Z2027 u111 111) u119 119)⟩,⟨(R u126 Z2991 126),(R Z7421 u83 83),(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩,⟨⟨Z531,Z4494,Z531,Z531⟩,⟨(R u96 Z1456 96),Z6133,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2192,(R Z7126 u89 89),Z2192,Z2192⟩,⟨(R (R u126 (R Z3208 u110 110) 126) u128 128),Z7530,(R (R u126 (R Z3208 u110 110) 126) u128 128),(R (R u126 (R Z3208 u110 110) 126) u128 128)⟩⟩,⟨⟨(R (R Z719 u74 74) u110 110),Z4753,(R (R Z719 u74 74) u110 110),(R (R Z719 u74 74) u110 110)⟩,⟨(R u32 Z1627 32),(R Z6410 u83 83),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2339,(R (R Z7217 u74 74) u83 83),Z2339,Z2339⟩,⟨Z3658,(R Z7622 u83 83),Z3658,Z3658⟩⟩,⟨⟨(R u68 Z1035 68),Z5077,(R u68 Z1035 68),(R u68 Z1035 68)⟩,⟨(R u68 Z1854 68),(R Z6914 u74 74),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2671,Z7315,Z2671,Z2671⟩,⟨Z4046,Z7803,Z4046,Z4046⟩⟩⟩,⟨⟨⟨(R (R (R Z323 u3 3) u5 5) u135 135),Z4302,(R (R (R Z323 u3 3) u5 5) u135 135),(R (R (R Z323 u3 3) u5 5) u135 135)⟩,⟨Z1333,Z5528,Z1333,Z1333⟩,⟨(R u112 Z2065 112),Z7053,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3034,Z7452,Z3034,Z3034⟩⟩,⟨⟨(R Z563 u67 67),Z4556,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u21 Z1486 21),(R Z6205 u74 74),(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨Z2229,Z7145,Z2229,Z2229⟩,⟨Z3333,Z7550,Z3333,Z3333⟩⟩,⟨⟨Z762,Z4804,Z762,Z762⟩,⟨(R u96 Z1653 96),Z6533,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2404 48),(R (R Z7246 u74 74) u89 89),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3741,(R Z7699 u89 89),Z3741,Z3741⟩⟩,⟨⟨Z1134,Z5141,Z1134,Z1134⟩,⟨Z1901,Z6940,Z1901,Z1901⟩,⟨(R (R (R Z2757 u50 50) u53 53) u182 182),(R Z7345 u89 89),(R (R (R Z2757 u50 50) u53 53) u182 182),(R (R (R Z2757 u50 50) u53 53) u182 182)⟩,Z4090⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z44 1) 2),Z4158,(R u2 (R u1 Z44 1) 2),(R u2 (R u1 Z44 1) 2)⟩,⟨(R u55 Z1167 55),Z5218,(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨Z1956,(R Z6964 u83 83),Z1956,Z1956⟩,⟨(R u55 Z2841 55),Z7376,(R u55 Z2841 55),(R u55 Z2841 55)⟩⟩,⟨⟨(R Z379 u4 4),Z4386,(R Z379 u4 4),(R Z379 u4 4)⟩,⟨Z1380,Z5943,Z1380,Z1380⟩,⟨Z2128,Z7081,Z2128,Z2128⟩,⟨Z3078,Z7478,Z3078,Z3078⟩⟩,⟨⟨Z645,Z4626,Z645,Z645⟩,⟨(R u96 Z1556 96),(R Z6298 u83 83),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2269 112),(R Z7183 u74 74),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3456,(R Z7588 u83 83),Z3456,Z3456⟩⟩,⟨⟨(R u2 Z895 2),Z4923,(R u2 Z895 2),(R u2 Z895 2)⟩,⟨(R (R (R Z1786 u33 33) u51 51) u163 163),Z6618,(R (R (R Z1786 u33 33) u51 51) u163 163),(R (R (R Z1786 u33 33) u51 51) u163 163)⟩,⟨(R u112 Z2485 112),(R Z7272 u74 74),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3875,(R Z7730 u89 89),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4210,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u32 Z1219 32),Z5247,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1990,Z6996,Z1990,Z1990⟩,⟨(R u113 Z2936 113),Z7406,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R u2 Z470 2),Z4446,(R u2 Z470 2),(R u2 Z470 2)⟩,⟨(R u32 Z1425 32),Z6098,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2162,(R Z7100 u83 83),Z2162,Z2162⟩,⟨(R u126 Z3135 126),(R Z7515 u89 89),(R u126 Z3135 126),(R u126 Z3135 126)⟩⟩,⟨⟨Z668,Z4694,Z668,Z668⟩,⟨(R u32 Z1582 32),(R Z6358 u89 89),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2305,(R (R Z7202 u74 74) u83 83),Z2305,Z2305⟩,⟨Z3575,(R Z7607 u83 83),Z3575,Z3575⟩⟩,⟨⟨Z991,Z5060,Z991,Z991⟩,⟨Z1824,Z6899,Z1824,Z1824⟩,⟨(R (R Z2626 u83 83) u119 119),Z7299,(R (R Z2626 u83 83) u119 119),(R (R Z2626 u83 83) u119 119)⟩,⟨Z3998,Z7761,Z3998,Z3998⟩⟩⟩,⟨⟨⟨Z293,Z4258,Z293,Z293⟩,⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),Z5293,(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R u48 Z2032 48),(R Z7037 u74 74),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3006,(R Z7436 u89 89),Z3006,Z3006⟩⟩,⟨⟨Z539,Z4514,Z539,Z539⟩,⟨Z1466,Z6159,Z1466,Z1466⟩,⟨Z2204,Z7130,Z2204,Z2204⟩,⟨Z3223,Z7534,Z3223,Z3223⟩⟩,⟨⟨Z724,Z4769,Z724,Z724⟩,⟨(R u32 Z1637 32),(R Z6415 u83 83),(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R (R Z2343 u110 110) u111 111),(R (R Z7221 u74 74) u83 83),(R (R Z2343 u110 110) u111 111),(R (R Z2343 u110 110) u111 111)⟩,⟨Z3675,(R Z7630 u83 83),Z3675,Z3675⟩⟩,⟨⟨(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149),Z5097,(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨(R u68 Z1859 68),(R Z6919 u83 83),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R Z2675 u114 114),(R (R Z7321 u83 83) u89 89),(R Z2675 u114 114),(R Z2675 u114 114)⟩,⟨Z4056,Z7822,Z4056,Z4056⟩⟩⟩,⟨⟨⟨Z334,Z4322,Z334,Z334⟩,⟨(R Z1355 u89 89),Z5561,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u112 Z2073 112),Z7058,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3043,Z7458,Z3043,Z3043⟩⟩,⟨⟨(R Z587 u4 4),Z4566,(R Z587 u4 4),(R Z587 u4 4)⟩,⟨(R (R Z1513 u85 85) u89 89),(R Z6221 u74 74),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R Z2236 u111 111),Z7151,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3392,Z7555,Z3392,Z3392⟩⟩,⟨⟨(R Z772 u111 111),Z4827,(R Z772 u111 111),(R Z772 u111 111)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6546,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2408 48),(R Z7250 u74 74),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3761,(R Z7704 u89 89),Z3761,Z3761⟩⟩,⟨⟨Z1140,Z5145,Z1140,Z1140⟩,⟨Z1920,Z6945,Z1920,Z1920⟩,⟨(R u126 Z2768 126),(R Z7350 u89 89),(R u126 Z2768 126),(R u126 Z2768 126)⟩,Z4100⟩⟩⟩,⟨⟨⟨⟨(R u68 Z186 68),Z4170,(R u68 Z186 68),(R u68 Z186 68)⟩,⟨(R (R Z1198 u85 85) u119 119),Z5225,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨Z1963,(R Z6969 u83 83),Z1963,Z1963⟩,⟨Z2878,Z7382,Z2878,Z2878⟩⟩,⟨⟨(R u68 Z385 68),Z4396,(R u68 Z385 68),(R u68 Z385 68)⟩,⟨(R (R Z1407 u83 83) u89 89),(R Z6034 u74 74),(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨Z2134,Z7086,Z2134,Z2134⟩,⟨Z3092,(R Z7491 u83 83),Z3092,Z3092⟩⟩,⟨⟨Z650,Z4638,Z650,Z650⟩,⟨(R u126 (R u96 Z1560 96) 126),Z6314,(R u126 (R u96 Z1560 96) 126),(R u126 (R u96 Z1560 96) 126)⟩,⟨(R u112 Z2279 112),(R Z7188 u74 74),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3463,(R Z7592 u83 83),Z3463,Z3463⟩⟩,⟨⟨Z920,Z4932,Z920,Z920⟩,⟨(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),Z6650,(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u113 Z2513 113),(R Z7281 u74 74),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3883,Z7739,Z3883,Z3883⟩⟩⟩,⟨⟨⟨Z261,Z4218,Z261,Z261⟩,⟨(R u96 Z1235 96),Z5260,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u55 Z1996 55),Z7004,(R u55 Z1996 55),(R u55 Z1996 55)⟩,⟨(R (R (R (R Z2968 u50 50) u57 57) u62 62) u186 186),(R (R Z7412 u83 83) u89 89),(R (R (R (R Z2968 u50 50) u57 57) u62 62) u186 186),(R (R (R (R Z2968 u50 50) u57 57) u62 62) u186 186)⟩⟩,⟨⟨Z475,Z4466,Z475,Z475⟩,⟨(R u32 Z1432 32),Z6111,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2176,(R Z7105 u83 83),Z2176,Z2176⟩,⟨Z3147,(R Z7521 u89 89),Z3147,Z3147⟩⟩,⟨⟨Z677,Z4718,Z677,Z677⟩,⟨(R u96 Z1602 96),Z6365,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2312,(R Z7207 u74 74),Z2312,Z2312⟩,⟨Z3615,(R Z7612 u83 83),Z3615,Z3615⟩⟩,⟨⟨(R Z1010 u4 4),Z5064,(R Z1010 u4 4),(R Z1010 u4 4)⟩,⟨Z1845,(R (R Z6904 u74 74) u83 83),Z1845,Z1845⟩,⟨Z2647,Z7306,Z2647,Z2647⟩,⟨Z4014,Z7771,Z4014,Z4014⟩⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4274,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨Z1312,Z5306,Z1312,Z1312⟩,⟨(R u48 Z2041 48),(R (R Z7042 u74 74) u89 89),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R (R (R Z3021 u51 51) u57 57) u187 187),(R Z7441 u89 89),(R (R (R Z3021 u51 51) u57 57) u187 187),(R (R (R Z3021 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z545,Z4528,Z545,Z545⟩,⟨(R u21 Z1475 21),(R Z6178 u74 74),(R u21 Z1475 21),(R u21 Z1475 21)⟩,⟨Z2214,Z7136,Z2214,Z2214⟩,⟨(R (R (R Z3258 u111 111) u119 119) u128 128),Z7539,(R (R (R Z3258 u111 111) u119 119) u128 128),(R (R (R Z3258 u111 111) u119 119) u128 128)⟩⟩,⟨⟨Z738,Z4775,Z738,Z738⟩,⟨(R u96 Z1643 96),(R Z6493 u89 89),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2349 48),(R (R Z7226 u74 74) u83 83),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3710,(R Z7689 u89 89),Z3710,Z3710⟩⟩,⟨⟨(R u21 Z1099 21),Z5112,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨Z1865,Z6930,Z1865,Z1865⟩,⟨(R Z2680 u114 114),(R Z7325 u83 83),(R Z2680 u114 114),(R Z2680 u114 114)⟩,Z4066⟩⟩,⟨⟨⟨Z341,Z4338,Z341,Z341⟩,⟨(R Z1359 u74 74),Z5603,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2083,Z7066,Z2083,Z2083⟩,⟨Z3047,Z7462,Z3047,Z3047⟩⟩,⟨⟨(R u68 Z599 68),Z4586,(R u68 Z599 68),(R u68 Z599 68)⟩,⟨(R (R Z1518 u85 85) u89 89),(R Z6242 u83 83),(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R Z2241 u111 111),Z7156,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3397,Z7560,Z3397,Z3397⟩⟩,⟨⟨Z777,Z4885,Z777,Z777⟩,⟨Z1723,Z6558,Z1723,Z1723⟩,⟨(R u48 Z2456 48),(R Z7257 u74 74),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3826,(R Z7709 u89 89),Z3826,Z3826⟩⟩,⟨⟨(R Z1144 u85 85),Z5178,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z1927,Z6950,Z1927,Z1927⟩,⟨Z2776,Z7354,Z2776,Z2776⟩,Z4118⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4134,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u21 Z1149 21),Z5203,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨Z1943,Z6956,Z1943,Z1943⟩,⟨(R u55 Z2797 55),Z7360,(R u55 Z2797 55),(R u55 Z2797 55)⟩⟩,⟨⟨(R Z349 u67 67),Z4354,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨Z1370,Z5727,Z1370,Z1370⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),Z7072,(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z3052,Z7468,Z3052,Z3052⟩⟩,⟨⟨Z621,Z4598,Z621,Z621⟩,⟨(R u32 Z1530 32),Z6270,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2249 48),(R (R Z7175 u74 74) u83 83),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3436,(R (R Z7580 u83 83) u89 89),Z3436,Z3436⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4911,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1749,Z6574,Z1749,Z1749⟩,⟨(R u48 Z2462 48),(R Z7263 u74 74),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3832,(R Z7715 u89 89),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u68 (R (R Z191 u66 66) u67 67) 68),Z4190,(R u68 (R (R Z191 u66 66) u67 67) 68),(R u68 (R (R Z191 u66 66) u67 67) 68)⟩,⟨(R u32 Z1206 32),Z5231,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R Z1974 u110 110),(R Z6987 u89 89),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R (R Z2891 u119 119) u128 128),(R Z7398 u83 83),(R (R Z2891 u119 119) u128 128),(R (R Z2891 u119 119) u128 128)⟩⟩,⟨⟨Z395,Z4418,Z395,Z395⟩,⟨(R (R Z1412 u83 83) u89 89),Z6046,(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,⟨Z2141,Z7092,Z2141,Z2141⟩,⟨Z3105,(R Z7496 u83 83),Z3105,Z3105⟩⟩,⟨⟨Z657,Z4662,Z657,Z657⟩,⟨(R u32 Z1575 32),Z6330,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2287 112),(R Z7194 u74 74),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3512,(R Z7598 u83 83),Z3512,Z3512⟩⟩,⟨⟨Z941,Z4984,Z941,Z941⟩,⟨(R Z1813 u67 67),(R Z6890 u89 89),(R Z1813 u67 67),(R Z1813 u67 67)⟩,⟨(R u113 Z2518 113),(R Z7291 u74 74),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3976,Z7747,Z3976,Z3976⟩⟩⟩,⟨⟨⟨Z275,Z4232,Z275,Z275⟩,⟨(R u96 Z1244 96),Z5265,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2016,Z7016,Z2016,Z2016⟩,⟨(R u126 Z2984 126),(R Z7417 u83 83),(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨Z518,Z4486,Z518,Z518⟩,⟨(R u96 Z1450 96),(R Z6126 u89 89),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R (R Z2188 u74 74) u110 110),(R Z7121 u89 89),(R (R Z2188 u74 74) u110 110),(R (R Z2188 u74 74) u110 110)⟩,⟨(R u126 Z3202 126),Z7526,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z695,Z4737,Z695,Z695⟩,⟨(R u96 Z1607 96),Z6390,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2318,(R Z7213 u74 74),Z2318,Z2318⟩,⟨Z3620,(R Z7618 u83 83),Z3620,Z3620⟩⟩,⟨⟨Z1030,Z5069,Z1030,Z1030⟩,⟨(R u68 Z1851 68),(R Z6910 u74 74),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R (R (R Z2652 u50 50) u51 51) u180 180),Z7312,(R (R (R Z2652 u50 50) u51 51) u180 180),(R (R (R Z2652 u50 50) u51 51) u180 180)⟩,⟨Z4030,Z7790,Z4030,Z4030⟩⟩⟩,⟨⟨⟨Z310,Z4290,Z310,Z310⟩,⟨Z1324,Z5432,Z1324,Z1324⟩,⟨(R u112 Z2058 112),(R Z7050 u74 74),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3030,Z7448,Z3030,Z3030⟩⟩,⟨⟨(R Z559 u67 67),Z4542,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u21 Z1483 21),(R Z6194 u74 74),(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨Z2223,Z7142,Z2223,Z2223⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7546,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z748,Z4783,Z748,Z748⟩,⟨(R u96 Z1649 96),(R Z6510 u89 89),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2363 48),(R (R Z7242 u74 74) u89 89),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3733,(R Z7696 u89 89),Z3733,Z3733⟩⟩,⟨⟨(R u21 Z1105 21),Z5133,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),Z6937,(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,⟨Z2750,(R Z7331 u83 83),Z2750,Z2750⟩,Z4080⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z41 1) 2),Z4148,(R u2 (R u1 Z41 1) 2),(R u2 (R u1 Z41 1) 2)⟩,⟨(R u55 (R u21 Z1161 21) 55),Z5215,(R u55 (R u21 Z1161 21) 55),(R u55 (R u21 Z1161 21) 55)⟩,⟨Z1951,(R Z6961 u83 83),Z1951,Z1951⟩,⟨(R (R u55 (R (R Z2810 u51 51) u53 53) 55) u183 183),Z7368,(R (R u55 (R (R Z2810 u51 51) u53 53) 55) u183 183),(R (R u55 (R (R Z2810 u51 51) u53 53) 55) u183 183)⟩⟩,⟨⟨(R Z375 u4 4),Z4374,(R Z375 u4 4),(R Z375 u4 4)⟩,⟨Z1375,Z5746,Z1375,Z1375⟩,⟨Z2121,Z7076,Z2121,Z2121⟩,⟨Z3066,Z7473,Z3066,Z3066⟩⟩,⟨⟨(R (R (R Z640 u5 5) u9 9) u141 141),Z4618,(R (R (R Z640 u5 5) u9 9) u141 141),(R (R (R Z640 u5 5) u9 9) u141 141)⟩,⟨(R u96 Z1547 96),Z6293,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2259 48),(R Z7180 u74 74),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3452,(R (R Z7585 u83 83) u89 89),Z3452,Z3452⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4915,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1763 u66 66) u114 114),Z6598,(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,⟨(R u48 Z2471 48),(R Z7269 u74 74),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3862,(R Z7721 u89 89),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4200,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u32 Z1215 32),Z5240,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u55 Z1980 55),Z6993,(R u55 Z1980 55),(R u55 Z1980 55)⟩,⟨(R u113 Z2927 113),Z7403,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4434,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u32 Z1419 32),Z6066,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2146,(R Z7097 u83 83),Z2146,Z2146⟩,⟨(R u126 Z3132 126),(R Z7512 u89 89),(R u126 Z3132 126),(R u126 Z3132 126)⟩⟩,⟨⟨Z665,Z4678,Z665,Z665⟩,⟨(R u32 Z1579 32),(R Z6349 u83 83),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2301,(R Z7199 u74 74),Z2301,Z2301⟩,⟨Z3564,(R Z7603 u83 83),Z3564,Z3564⟩⟩,⟨⟨(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),Z5057,(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147)⟩,⟨Z1818,Z6895,Z1818,Z1818⟩,⟨(R u113 Z2603 113),(R Z7296 u89 89),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3986,Z7753,Z3986,Z3986⟩⟩⟩,⟨⟨⟨Z287,Z4242,Z287,Z287⟩,⟨Z1255,Z5281,Z1255,Z1255⟩,⟨(R (R Z2028 u111 111) u119 119),Z7025,(R (R Z2028 u111 111) u119 119),(R (R Z2028 u111 111) u119 119)⟩,⟨(R Z2996 u114 114),(R Z7422 u83 83),(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨(R (R (R Z534 u3 3) u9 9) u139 139),Z4498,(R (R (R Z534 u3 3) u9 9) u139 139),(R (R (R Z534 u3 3) u9 9) u139 139)⟩,⟨(R u96 Z1457 96),Z6134,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2200,(R Z7127 u89 89),Z2200,Z2200⟩,⟨(R (R u126 (R Z3210 u110 110) 126) u128 128),Z7531,(R (R u126 (R Z3210 u110 110) 126) u128 128),(R (R u126 (R Z3210 u110 110) 126) u128 128)⟩⟩,⟨⟨(R (R Z720 u74 74) u110 110),Z4754,(R (R Z720 u74 74) u110 110),(R (R Z720 u74 74) u110 110)⟩,⟨(R u32 Z1629 32),(R Z6411 u83 83),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2340,(R (R Z7218 u74 74) u83 83),Z2340,Z2340⟩,⟨Z3660,(R Z7624 u83 83),Z3660,Z3660⟩⟩,⟨⟨(R Z1037 u83 83),Z5083,(R Z1037 u83 83),(R Z1037 u83 83)⟩,⟨Z1856,(R Z6915 u74 74),Z1856,Z1856⟩,⟨Z2672,Z7317,Z2672,Z2672⟩,⟨Z4050,Z7806,Z4050,Z4050⟩⟩⟩,⟨⟨⟨(R (R (R Z326 u3 3) u5 5) u135 135),Z4310,(R (R (R Z326 u3 3) u5 5) u135 135),(R (R (R Z326 u3 3) u5 5) u135 135)⟩,⟨Z1348,Z5531,Z1348,Z1348⟩,⟨(R u112 Z2067 112),Z7054,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3035,Z7453,Z3035,Z3035⟩⟩,⟨⟨(R Z564 u67 67),Z4558,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨Z1489,(R Z6206 u74 74),Z1489,Z1489⟩,⟨Z2230,Z7146,Z2230,Z2230⟩,⟨Z3335,Z7551,Z3335,Z3335⟩⟩,⟨⟨Z764,Z4806,Z764,Z764⟩,⟨(R u96 Z1655 96),Z6534,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2405 48),(R (R Z7247 u74 74) u89 89),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3758,(R Z7700 u89 89),Z3758,Z3758⟩⟩,⟨⟨Z1137,Z5142,Z1137,Z1137⟩,⟨Z1911,Z6941,Z1911,Z1911⟩,⟨(R (R (R (R Z2759 u50 50) u53 53) u62 62) u182 182),(R Z7346 u89 89),(R (R (R (R Z2759 u50 50) u53 53) u62 62) u182 182),(R (R (R (R Z2759 u50 50) u53 53) u62 62) u182 182)⟩,Z4094⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z45 1) 2),Z4162,(R u2 (R u1 Z45 1) 2),(R u2 (R u1 Z45 1) 2)⟩,⟨(R (R Z1195 u83 83) u85 85),Z5221,(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨Z1957,(R Z6965 u83 83),Z1957,Z1957⟩,⟨(R u55 Z2843 55),Z7377,(R u55 Z2843 55),(R u55 Z2843 55)⟩⟩,⟨⟨(R u68 Z380 68),Z4390,(R u68 Z380 68),(R u68 Z380 68)⟩,⟨Z1385,Z5951,Z1385,Z1385⟩,⟨Z2130,(R Z7082 u83 83),Z2130,Z2130⟩,⟨Z3080,Z7482,Z3080,Z3080⟩⟩,⟨⟨Z646,Z4628,Z646,Z646⟩,⟨(R u96 Z1557 96),(R Z6306 u89 89),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2273 112),(R Z7185 u74 74),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3458,(R Z7589 u83 83),Z3458,Z3458⟩⟩,⟨⟨(R u2 Z897 2),Z4924,(R u2 Z897 2),(R u2 Z897 2)⟩,⟨(R (R (R Z1787 u3 3) u33 33) u163 163),Z6622,(R (R (R Z1787 u3 3) u33 33) u163 163),(R (R (R Z1787 u3 3) u33 33) u163 163)⟩,⟨(R (R u112 (R (R Z2487 u110 110) u111 111) 112) u128 128),(R Z7273 u74 74),(R (R u112 (R (R Z2487 u110 110) u111 111) 112) u128 128),(R (R u112 (R (R Z2487 u110 110) u111 111) 112) u128 128)⟩,⟨Z3880,(R Z7732 u89 89),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R Z244 u85 85),Z4212,(R Z244 u85 85),(R Z244 u85 85)⟩,⟨(R u32 Z1221 32),Z5253,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u55 Z1991 55),Z6999,(R u55 Z1991 55),(R u55 Z1991 55)⟩,⟨Z2946,Z7408,Z2946,Z2946⟩⟩,⟨⟨Z471,Z4450,Z471,Z471⟩,⟨(R u32 Z1426 32),(R Z6102 u74 74),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2164,(R Z7101 u83 83),Z2164,Z2164⟩,⟨(R u126 Z3137 126),(R Z7516 u89 89),(R u126 Z3137 126),(R u126 Z3137 126)⟩⟩,⟨⟨Z669,Z4698,Z669,Z669⟩,⟨(R u96 Z1599 96),Z6361,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2306,(R (R Z7204 u74 74) u89 89),Z2306,Z2306⟩,⟨Z3589,(R Z7609 u83 83),Z3589,Z3589⟩⟩,⟨⟨Z993,Z5061,Z993,Z993⟩,⟨(R Z1840 u4 4),(R Z6901 u74 74),(R Z1840 u4 4),(R Z1840 u4 4)⟩,⟨Z2628,Z7300,Z2628,Z2628⟩,⟨Z4002,Z7768,Z4002,Z4002⟩⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4262,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨Z1307,Z5298,Z1307,Z1307⟩,⟨(R u48 Z2035 48),(R Z7038 u74 74),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3009,(R Z7437 u89 89),Z3009,Z3009⟩⟩,⟨⟨Z541,Z4518,Z541,Z541⟩,⟨(R u21 Z1471 21),(R Z6170 u74 74),(R u21 Z1471 21),(R u21 Z1471 21)⟩,⟨Z2205,Z7131,Z2205,Z2205⟩,⟨(R u55 Z3229 55),Z7536,(R u55 Z3229 55),(R u55 Z3229 55)⟩⟩,⟨⟨Z735,Z4770,Z735,Z735⟩,⟨(R u32 Z1638 32),(R Z6418 u83 83),(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R (R Z2344 u110 110) u111 111),(R (R Z7222 u74 74) u83 83),(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,⟨Z3677,(R Z7631 u83 83),Z3677,Z3677⟩⟩,⟨⟨(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),Z5104,(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨(R u68 Z1860 68),Z6922,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R Z2676 u114 114),(R Z7322 u83 83),(R Z2676 u114 114),(R Z2676 u114 114)⟩,⟨Z4058,Z7830,Z4058,Z4058⟩⟩⟩,⟨⟨⟨Z335,Z4326,Z335,Z335⟩,⟨(R (R Z1356 u74 74) u89 89),Z5583,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R u112 Z2074 112),Z7059,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3044,Z7459,Z3044,Z3044⟩⟩,⟨⟨Z588,Z4570,Z588,Z588⟩,⟨(R (R Z1514 u85 85) u89 89),(R Z6222 u74 74),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R Z2237 u111 111),Z7152,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3393,Z7556,Z3393,Z3393⟩⟩,⟨⟨(R Z773 u111 111),Z4852,(R Z773 u111 111),(R Z773 u111 111)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6547,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2409 48),(R Z7251 u74 74),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3762,(R Z7705 u89 89),Z3762,Z3762⟩⟩,⟨⟨Z1141,Z5147,Z1141,Z1141⟩,⟨Z1922,(R Z6946 u83 83),Z1922,Z1922⟩,⟨(R u126 Z2769 126),(R Z7351 u89 89),(R u126 Z2769 126),(R u126 Z2769 126)⟩,Z4102⟩⟩⟩,⟨⟨⟨⟨(R u68 Z187 68),Z4172,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨(R (R Z1199 u83 83) u119 119),Z5226,(R (R Z1199 u83 83) u119 119),(R (R Z1199 u83 83) u119 119)⟩,⟨Z1966,(R Z6970 u83 83),Z1966,Z1966⟩,⟨Z2879,Z7386,Z2879,Z2879⟩⟩,⟨⟨(R u68 Z386 68),Z4398,(R u68 Z386 68),(R u68 Z386 68)⟩,⟨(R (R Z1408 u83 83) u89 89),Z6038,(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨Z2135,Z7087,Z2135,Z2135⟩,⟨(R Z3100 u128 128),(R Z7492 u83 83),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z651,Z4646,Z651,Z651⟩,⟨(R u126 (R u96 Z1561 96) 126),Z6315,(R u126 (R u96 Z1561 96) 126),(R u126 (R u96 Z1561 96) 126)⟩,⟨(R u112 Z2280 112),(R (R Z7189 u74 74) u83 83),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3464,(R Z7594 u83 83),Z3464,Z3464⟩⟩,⟨⟨(R Z931 u114 114),Z4968,(R Z931 u114 114),(R Z931 u114 114)⟩,⟨Z1796,(R Z6884 u74 74),Z1796,Z1796⟩,⟨(R u113 Z2514 113),(R Z7284 u74 74),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3884,Z7741,Z3884,Z3884⟩⟩⟩,⟨⟨⟨Z262,Z4222,Z262,Z262⟩,⟨(R u96 Z1236 96),Z5261,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u55 Z1997 55),Z7008,(R u55 Z1997 55),(R u55 Z1997 55)⟩,⟨(R (R (R Z2970 u50 50) u57 57) u186 186),(R Z7413 u83 83),(R (R (R Z2970 u50 50) u57 57) u186 186),(R (R (R Z2970 u50 50) u57 57) u186 186)⟩⟩,⟨⟨(R u2 Z477 2),Z4470,(R u2 Z477 2),(R u2 Z477 2)⟩,⟨(R u96 Z1440 96),Z6114,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R Z2183 u110 110),(R Z7106 u83 83),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3157,Z7522,Z3157,Z3157⟩⟩,⟨⟨Z678,Z4726,Z678,Z678⟩,⟨(R u96 Z1603 96),Z6367,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2313,(R Z7208 u74 74),Z2313,Z2313⟩,⟨Z3616,(R Z7613 u83 83),Z3616,Z3616⟩⟩,⟨⟨(R Z1014 u4 4),Z5065,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨Z1846,(R (R Z6906 u74 74) u89 89),Z1846,Z1846⟩,⟨Z2648,(R Z7307 u83 83),Z2648,Z2648⟩,⟨Z4018,Z7775,Z4018,Z4018⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4278,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z1313,Z5309,Z1313,Z1313⟩,⟨(R u48 Z2045 48),(R Z7043 u74 74),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R (R (R Z3023 u51 51) u57 57) u187 187),(R Z7442 u89 89),(R (R (R Z3023 u51 51) u57 57) u187 187),(R (R (R Z3023 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z548,Z4530,Z548,Z548⟩,⟨Z1476,(R Z6179 u74 74),Z1476,Z1476⟩,⟨Z2215,Z7137,Z2215,Z2215⟩,⟨(R (R Z3259 u119 119) u128 128),Z7540,(R (R Z3259 u119 119) u128 128),(R (R Z3259 u119 119) u128 128)⟩⟩,⟨⟨Z739,Z4777,Z739,Z739⟩,⟨(R u96 Z1644 96),(R Z6494 u89 89),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2350 48),(R (R Z7238 u74 74) u89 89),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3715,(R Z7690 u89 89),Z3715,Z3715⟩⟩,⟨⟨(R u21 Z1100 21),Z5116,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨Z1871,Z6932,Z1871,Z1871⟩,⟨(R u113 Z2712 113),(R Z7326 u83 83),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z4068⟩⟩,⟨⟨⟨Z342,Z4342,Z342,Z342⟩,⟨Z1360,Z5634,Z1360,Z1360⟩,⟨Z2084,Z7067,Z2084,Z2084⟩,⟨Z3048,Z7463,Z3048,Z3048⟩⟩,⟨⟨(R u68 Z600 68),Z4590,(R u68 Z600 68),(R u68 Z600 68)⟩,⟨Z1519,(R Z6250 u89 89),Z1519,Z1519⟩,⟨Z2242,Z7157,Z2242,Z2242⟩,⟨Z3399,Z7565,Z3399,Z3399⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4904,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u2 Z1725 2),Z6561,(R u2 Z1725 2),(R u2 Z1725 2)⟩,⟨(R u48 Z2457 48),(R Z7258 u74 74),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3828,(R Z7710 u89 89),Z3828,Z3828⟩⟩,⟨⟨(R Z1145 u85 85),Z5183,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z1930,Z6951,Z1930,Z1930⟩,⟨(R u126 Z2780 126),Z7355,(R u126 Z2780 126),(R u126 Z2780 126)⟩,Z4122⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39884 ok39884)
