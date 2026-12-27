import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s23684 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 981884785264377910) (lf 90117) (lf 90117)) (node (lf 4094074925) (lf 8560181040999756775438) (lf 4094074925) (lf 4094074925)) (lf 62129453998121) (lf 3211591)) (node (node (lf 10035389090457605750796) (lf 1080981569252753494) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 1468220762757849154) (lf 134153707094086) (lf 1468220762757849154) (lf 1468220762757849154)) (lf 132507192107185) (lf 3187075)) (node (node (lf 10551960982613777399822) (lf 7822203205952626606120) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 1522266157846519874) (lf 69827243499579) (lf 774708756574732316)) (node (node (lf 3959873589) (lf 115457848393736) (lf 3959873589) (lf 3959873589)) (lf 51133398278171) (lf 3375377) (lf 1080956280485314600))) (node (node (node (lf 9740205152083657170948) (lf 1116994973108994106) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 1564735) (lf 1228822) (lf 1564735) (lf 1564735)) (lf 16846266603) (lf 3342675)) (node (node (lf 1252030385236410391) (lf 1144050655733727352) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 59929625468997) (lf 130857453863016) (lf 59929625468997) (lf 59929625468997)) (lf 68727329169461) (lf 3506559)) (node (node (lf 860201) (lf 8043618180232095678508) (lf 860201) (lf 860201)) (lf 14564368581) (lf 14020088513050675347548) (lf 981874339434151964)) (node (node (lf 4228309015) (lf 78074720927756) (lf 4228309015) (lf 4228309015)) (lf 6241869909) (lf 3391773) (lf 981879287706239020))) (node (node (node (lf 42332338626571) (lf 138549404860488) (lf 42332338626571) (lf 42332338626571)) (node (lf 17114325167) (lf 9224263832052555104278) (lf 17114325167) (lf 17114325167)) (lf 139104127393965) (lf 3162467)) (node (node (lf 972878684850667656) (lf 1144000075715035164) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1695823) (lf 8707908145663846449220) (lf 1695823) (lf 1695823)) (lf 69826975031351) (lf 102265520603152)) (node (node (lf 129754989985965) (lf 9298113876334496874550) (lf 129754989985965) (lf 129754989985965)) (lf 119311441748119) (lf 14093884496544902529086) (lf 13086818334)) (node (node (lf 3825639465) (lf 134149814779916) (lf 3825639465) (lf 3825639465)) (lf 14832803997) (lf 3326245) (lf 963865988708352046))) (node (node (node (lf 112161730035853) (lf 981897979403911246) (lf 112161730035853) (lf 112161730035853)) (node (lf 680003) (lf 9076680874462378754074) (lf 680003) (lf 680003)) (lf 140203907735727) (lf 3506545)) (node (node (lf 1286173) (lf 8043735265026314502172) (lf 1286173) (lf 1286173)) (node (lf 7583965263) (lf 134156257230956) (lf 7583965263) (lf 7583965263)) (lf 136905775554793) (lf 810737553325326360)) (node (node (lf 3288719401) (lf 8781289765007005958152) (lf 3288719401) (lf 3288719401)) (lf 8120901719) (lf 3293443) (lf 878297596123529256)) (node (node (lf 9150418326558640242840) (lf 9076473702282449567758) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 778329) (lf 3359035) (lf 963869287243235380)))) (node (node (node (node (lf 13020446858) (lf 1135007172595253302) (lf 13020446858) (lf 13020446858)) (node (lf 8389107757) (lf 127552879132686) (lf 8389107757) (lf 8389107757)) (lf 1621361843598065704) (lf 3424585)) (node (node (lf 14295474329) (lf 1144031964036055126) (lf 14295474329) (lf 14295474329)) (node (lf 48933166964805) (lf 1900648) (lf 48933166964805) (lf 48933166964805)) (lf 132507057856721) (lf 3375485)) (node (node (lf 3557105669) (lf 7600977385056530694184) (lf 3557105669) (lf 3557105669)) (lf 119861130453186) (lf 140204713140443) (lf 819744752848519196)) (node (node (lf 1482805) (lf 137448081276936) (lf 1482805) (lf 1482805)) (lf 104576584825608357357961242) (lf 3490065) (lf 1135014319756378152))) (node (node (node (lf 11275534473) (lf 112161125400648) (lf 11275534473) (lf 11275534473)) (node (lf 8523341883) (lf 130851950936086) (lf 8523341883) (lf 8523341883)) (lf 68726792478765) (lf 3424599)) (node (node (lf 12215058583) (lf 810733698323546128) (lf 12215058583) (lf 12215058583)) (node (lf 100344827939109294114897932) (lf 135255768875116) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 139104933028053) (lf 102265520676922)) (node (node (lf 101166882300040) (lf 8043708252224643252268) (lf 101166882300040) (lf 101166882300040)) (lf 16443416773) (lf 139105067245805) (lf 1135014318951071772)) (node (node (lf 7986470967) (lf 9076437672385918910476) (lf 7986470967) (lf 7986470967)) (lf 6241820749) (lf 3522845) (lf 1144008874291871788))) (node (node (node (lf 42333143965709) (lf 954875282128011340) (lf 42333143965709) (lf 42333143965709)) (node (lf 516145) (lf 9003083047152732979222) (lf 516145) (lf 516145)) (lf 1135037413930401964) (lf 3309923)) (node (node (lf 50029725442059) (lf 6862963500321660567580) (lf 50029725442059) (lf 50029725442059)) (node (lf 131405666967751) (lf 127556637229126) (lf 131405666967751) (lf 131405666967751)) (lf 140204444672183) (lf 113260637044752)) (node (node (lf 3288719375) (lf 1080976068271767624) (lf 3288719375) (lf 3288719375)) (lf 135804116164807) (lf 140204578889967) (lf 116559171977246)) (node (node (lf 8120639529) (lf 9002893890470824935436) (lf 8120639529) (lf 8120639529)) (lf 9298154428528259072156) (lf 3260711) (lf 1080959579020197934))) (node (node (node (lf 43433863553039) (lf 1135020368882270286) (lf 43433863553039) (lf 43433863553039)) (node (lf 1613893) (lf 8707809043382299934746) (lf 1613893) (lf 1613893)) (lf 1144046262788374734) (lf 3342709)) (node (node (lf 1279072875734867980) (lf 1135002771930857502) (lf 1279072875734867980) (lf 1279072875734867980)) (lf 5436448785) (lf 136905775456441) (lf 89620398800920)) (node (node (lf 3288702993) (lf 7231799291609604079624) (lf 3288702993) (lf 3288702993)) (lf 5973385241) (lf 3449251) (lf 92369916067880)) (node (node (lf 11585104751533025091610) (lf 8559982882616152113166) (lf 11585104751533025091610) (lf 11585104751533025091610)) (lf 1810649) (lf 3375425) (lf 1135006073083625524)))) (node (node (node (node (lf 106501) (lf 918836589504331834) (lf 106501) (lf 106501)) (node (lf 12685107357) (lf 137448483930126) (lf 12685107357) (lf 12685107357)) (lf 16108036264) (lf 3457357)) (node (node (lf 14228357272) (lf 1117012565295038554) (lf 14228357272) (lf 14228357272)) (node (lf 57729259986953) (lf 2015350) (lf 57729259986953) (lf 57729259986953)) (lf 1085498367919587536) (lf 3473789)) (node (node (lf 160532187676676) (lf 6862972516317008347180) (lf 160532187676676) (lf 160532187676676)) (lf 12544308438262711230546) (lf 140204578660539) (lf 918823944650850332)) (node (node (lf 958517) (lf 129751499767816) (lf 958517) (lf 958517)) (lf 138003542139035) (lf 3293463) (lf 819749701120606252))) (node (node (node (lf 1812045835) (lf 116559171977288) (lf 1812045835) (lf 1812045835)) (node (lf 4228243487) (lf 7305793441184017317910) (lf 4228243487) (lf 4228243487)) (lf 62129722466349) (lf 3318163)) (node (node (lf 1253401) (lf 1144008871808172048) (lf 1253401) (lf 1253401)) (node (lf 130306960629957) (lf 135256305746036) (lf 130306960629957) (lf 130306960629957)) (lf 138555110105300) (lf 10938990608)) (node (node (lf 1417261) (lf 9371900848231422787630) (lf 1417261) (lf 1417261)) (lf 47834326425623) (lf 1139548161054703836) (lf 94568939094046)) (node (node (lf 135252682408119) (lf 7748326142271943819276) (lf 135252682408119) (lf 135252682408119)) (lf 6241755165) (lf 3473695) (lf 95668450951214))) (node (node (node (lf 42334217805837) (lf 1080976071694614604) (lf 42334217805837) (lf 42334217805837)) (node (lf 1564857) (lf 1261594) (lf 1564857) (lf 1564857)) (lf 69826572574767) (lf 3457387)) (node (node (lf 50031738740763) (lf 7527082315773431414812) (lf 50031738740763) (lf 50031738740763)) (node (lf 130855844044998) (lf 9076743949046417866822) (lf 130855844044998) (lf 130855844044998)) (lf 139654621749430) (lf 131952334995472)) (node (node (lf 131403519221903) (lf 8559919828922833928200) (lf 131403519221903) (lf 131403519221903)) (lf 1108004270019068102) (lf 140204511772910) (lf 119857706909726)) (node (node (lf 12416639129) (lf 115458116829196) (lf 12416639129) (lf 12416639129)) (lf 6376087583) (lf 3457325) (lf 1135014320159031342))) (node (node (node (lf 43433863667727) (lf 981901277938794580) (lf 43433863667727) (lf 43433863667727)) (node (lf 11953868503918561476612) (lf 115461874925636) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 1974385) (lf 3309943)) (node (node (lf 103914386186381) (lf 117653516124190) (lf 103914386186381) (lf 103914386186381)) (lf 14027448525) (lf 1121531563521933528) (lf 963859940656201752)) (node (node (lf 7583703057) (lf 8707538817509052563464) (lf 7583703057) (lf 7583703057)) (lf 14564384981) (lf 3178761) (lf 927833893154439208)) (node (node (lf 137451705696443) (lf 127552879132686) (lf 137451705696443) (lf 137451705696443)) (lf 23757406274) (lf 3506497) (lf 107214598111286)))) (node (node (node (node (lf 40133852274697) (lf 981886984287633466) (lf 40133852274697) (lf 40133852274697)) (node (lf 16980091061) (lf 8781713106670514438158) (lf 16980091061) (lf 16980091061)) (lf 8255283307) (lf 3162451)) (node (node (lf 30238650343447) (lf 1135039058432458864) (lf 30238650343447) (lf 30238650343447)) (node (lf 99135754527527676485861384) (lf 134154512400466) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 2007157) (lf 3383707)) (node (node (lf 19730448430) (lf 8043591158634331406380) (lf 19730448430) (lf 19730448430)) (lf 14832804051) (lf 1135045110511911098) (lf 954852741669879836)) (node (node (lf 1499191) (lf 9003056017858387312648) (lf 1499191) (lf 1499191)) (lf 1126020867820241050) (lf 3473689) (lf 918841537910636588))) (node (node (node (lf 10403029131) (lf 119857706909768) (lf 10403029131) (lf 10403029131)) (node (lf 12819325103) (lf 108861718052886) (lf 12819325103) (lf 12819325103)) (lf 139104127639757) (lf 3473761)) (node (node (lf 10268893321) (lf 7896026202248525037592) (lf 10268893321) (lf 10268893321)) (node (lf 1062963875027648652) (lf 115461874925636) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 2023543) (lf 95668450738192)) (node (node (lf 11068532865974057410572) (lf 9371864822732938641460) (lf 11068532865974057410572) (lf 11068532865974057410572)) (lf 103367511432038939215151126) (lf 1139544861982818492) (lf 100066497314846)) (node (node (lf 3825655861) (lf 115458116829196) (lf 3825655861) (lf 3825655861)) (lf 16980353243) (lf 3195173) (lf 927837191689322542))) (node (node (node (lf 94568470126730) (lf 1144026466477916236) (lf 94568470126730) (lf 94568470126730)) (node (lf 1515697) (lf 134150754304026) (lf 1515697) (lf 1515697)) (lf 13503521126143666798638) (lf 3375473)) (node (node (lf 102265051635850) (lf 7822338307344378200092) (lf 102265051635850) (lf 102265051635850)) (node (lf 130855776862350) (lf 9224480031222948347974) (lf 130855776862350) (lf 130855776862350)) (lf 66528440393833) (lf 89620398456856)) (node (node (lf 130853696299150) (lf 78074452492296) (lf 130853696299150) (lf 130853696299150)) (lf 1108003719927611542) (lf 3162371) (lf 138551552344094)) (node (node (lf 16711622837) (lf 8781713105571002810380) (lf 16711622837) (lf 16711622837)) (lf 8523604047) (lf 3195187) (lf 98966985834548))) (node (node (node (lf 113261375774858) (lf 1135023665269669972) (lf 113261375774858) (lf 113261375774858)) (node (lf 1630279) (lf 137452107808836) (lf 1630279) (lf 1630279)) (lf 13577312605488242360368) (lf 3449251)) (node (node (lf 990895282651873420) (lf 1144052852273938462) (lf 990895282651873420) (lf 990895282651873420)) (lf 1728595) (lf 2056315) (lf 1144003925751349272)) (node (node (lf 11879686313) (lf 8559982879317617229832) (lf 11879686313) (lf 11879686313)) (lf 14564368537) (lf 3358987) (lf 963862690173468712)) (node (node (lf 4094124085) (lf 137448483930126) (lf 4094124085) (lf 4094124085)) (lf 15705063586) (lf 3260741) (lf 927848737836482614))))) (node (node (node (node (node (lf 141841429250052) (lf 1080963977066709046) (lf 141841429250052) (lf 141841429250052)) (node (lf 4094074909) (lf 8781541969884674048014) (lf 4094074909) (lf 4094074909)) (lf 66527500509225) (lf 3260743)) (node (node (lf 10035389090457605750792) (lf 1080981571400237142) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 117661570228418) (lf 135253218738246) (lf 117661570228418) (lf 117661570228418)) (lf 132507192074449) (lf 3219847)) (node (node (lf 10551960982613777367054) (lf 9297978760649094119464) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 120410953392339) (lf 67627146502203) (lf 783715955829489692)) (node (node (lf 20535754804) (lf 127552476479496) (lf 20535754804) (lf 20535754804)) (lf 67626341195859) (lf 3408145) (lf 1080971124227833896))) (node (node (node (lf 11275534473) (lf 1135009371618508858) (lf 11275534473) (lf 11275534473)) (node (lf 4228341815) (lf 115458787917846) (lf 4228341815) (lf 4228341815)) (lf 16846282987) (lf 3391829)) (node (node (lf 1252047979033067543) (lf 1144052854756982908) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 51132458639373) (lf 135255500439656) (lf 51132458639373) (lf 51132458639373)) (lf 1675407239156768820) (lf 3539327)) (node (node (lf 7046766601) (lf 918828887084433452) (lf 7046766601) (lf 7046766601)) (lf 16443449557) (lf 14020088513050675216444) (lf 1080953531236483100)) (node (node (lf 450583) (lf 7305550241306580729868) (lf 450583) (lf 450583)) (lf 6241869901) (lf 3440925) (lf 1080958479508570156))) (node (node (node (lf 42334217674763) (lf 138551552344136) (lf 42334217674763) (lf 42334217674763)) (node (lf 1144019321196298414) (lf 135249997512726) (lf 1144019321196298414) (lf 1144019321196298414)) (lf 1135039063399416012) (lf 3195235)) (node (node (lf 1269787) (lf 6346436651858344083484) (lf 1269787) (lf 1269787)) (node (lf 61028197523471) (lf 9003083072441500418116) (lf 61028197523471) (lf 61028197523471)) (lf 1684412239320891446) (lf 10939334672)) (node (node (lf 129754184654988) (lf 9298239977124063477814) (lf 129754184654988) (lf 129754184654988)) (lf 135804250415303) (lf 14093884496544902398014) (lf 112161125400606)) (node (node (lf 3825639449) (lf 137448349712396) (lf 3825639449) (lf 3825639449)) (lf 16980353229) (lf 3162407) (lf 963877534318641198))) (node (node (node (lf 1171471) (lf 1080977171206242382) (lf 1171471) (lf 1171471)) (node (lf 1614019) (lf 108861986488346) (lf 1614019) (lf 1614019)) (lf 132507191861423) (lf 3178869)) (node (node (lf 1279072873654468620) (lf 9298113862040845713436) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 5436465169) (lf 137454926381166) (lf 5436465169) (lf 5436465169)) (lf 136905775554777) (lf 819744752580083736)) (node (node (lf 3288719377) (lf 9002650693891923230728) (lf 3288719377) (lf 3288719377)) (lf 5973401625) (lf 3318163) (lf 810740302842593320)) (node (node (lf 1531963) (lf 84671925010446) (lf 1531963) (lf 1531963)) (lf 778321) (lf 3391803) (lf 981883685752750132)))) (node (node (node (node (lf 872488965) (lf 1135014320695902262) (lf 872488965) (lf 872488965)) (node (lf 8389107741) (lf 129751902421006) (lf 8389107741) (lf 8389107741)) (lf 136905372803241) (lf 3457353)) (node (node (lf 14295670937) (lf 1144031966183538774) (lf 14295670937) (lf 14295670937)) (node (lf 57729259987013) (lf 1933420) (lf 57729259987013) (lf 57729259987013)) (lf 132507057856689) (lf 3391869)) (node (node (lf 160532187676712) (lf 8043699242826365239336) (lf 160532187676712) (lf 160532187676712)) (lf 1744981) (lf 140204713140411) (lf 837759151358033948)) (node (node (lf 466997) (lf 107761266884616) (lf 466997) (lf 466997)) (lf 12765696389844770185242) (lf 3522833) (lf 1144006675268616232))) (node (node (node (lf 11275534473) (lf 112163272884296) (lf 11275534473) (lf 11275534473)) (node (lf 4228309039) (lf 134150485868566) (lf 4228309039) (lf 4228309039)) (lf 59930564993069) (lf 3473751)) (node (node (lf 14362542231) (lf 1144000075715018768) (lf 14362542231) (lf 14362542231)) (node (lf 130306155323589) (lf 137454792163436) (lf 130306155323589) (lf 130306155323589)) (lf 139104933028021) (lf 117658683621443)) (node (node (lf 127555698294953) (lf 7822239238048180518958) (lf 127555698294953) (lf 127555698294953)) (lf 9003002018649834406084) (lf 139105067245789) (lf 1144003926019784732)) (node (node (lf 7986405399) (lf 9076473701182937939980) (lf 7986405399) (lf 7986405399)) (lf 8389369941) (lf 3359007) (lf 810743601377476654))) (node (node (node (lf 42334217707533) (lf 963882481382768716) (lf 42334217707533) (lf 42334217707533)) (node (lf 466993) (lf 9076897045045469675542) (lf 466993) (lf 466993)) (lf 1135039063399170220) (lf 3342691)) (node (node (lf 50031738724379) (lf 7527046286976412385308) (lf 50031738724379) (lf 50031738724379)) (node (lf 114912858267791) (lf 134153707094086) (lf 114912858267791) (lf 114912858267791)) (lf 136905775308983) (lf 116559171977232)) (node (node (lf 4228243471) (lf 1135019264605519944) (lf 4228243471) (lf 4228243471)) (lf 118211661586583) (lf 140204578889919) (lf 116561319460894)) (node (node (lf 8120639513) (lf 9076680866765797359628) (lf 8120639513) (lf 8120639513)) (lf 6376087639) (lf 3309863) (lf 1080971124630487086))) (node (node (node (lf 25840603750411) (lf 1144027565989544014) (lf 25840603750411) (lf 25840603750411)) (node (lf 46734412161093) (lf 9003074042152501477402) (lf 46734412161093) (lf 46734412161093)) (lf 1144046262788374702) (lf 3211639)) (node (node (lf 10537361549) (lf 100060390408222) (lf 10537361549) (lf 10537361549)) (lf 7583965257) (lf 136905641238745) (lf 918823944382414872)) (node (node (lf 7583703085) (lf 7305586267904576503816) (lf 7583703085) (lf 7583703085)) (lf 8120901705) (lf 3482023) (lf 107213658587176)) (node (node (lf 138001394393243) (lf 107761669537806) (lf 138001394393243) (lf 138001394393243)) (lf 1810641) (lf 3408193) (lf 1144013272338382900)))) (node (node (node (node (lf 565253) (lf 927843788759089210) (lf 565253) (lf 565253)) (node (lf 16980091067) (lf 8707908115977032499214) (lf 16980091067) (lf 16980091067)) (lf 16644907176) (lf 3539277)) (node (node (lf 14228553880) (lf 1135026963804553306) (lf 14228553880) (lf 14228553880)) (node (lf 57729259970569) (lf 2048122) (lf 57729259970569) (lf 57729259970569)) (lf 1085498367919390896) (lf 3506557)) (node (node (lf 3691372585) (lf 7527055302971760164908) (lf 3691372585) (lf 3691372585)) (lf 12544308438262711230532) (lf 138004481663163) (lf 918841536836894748)) (node (node (lf 16443187381) (lf 134149546344456) (lf 16443187381) (lf 16443187381)) (lf 138003407855771) (lf 3326231) (lf 837764099630121004))) (node (node (node (lf 1812062219) (lf 116561319460936) (lf 1812062219) (lf 1812062219)) (node (lf 8523341871) (lf 107762206408726) (lf 8523341871) (lf 8523341871)) (lf 68726792233005) (lf 3375457)) (node (node (lf 1261056277933662230) (lf 954858784151683088) (lf 1261056277933662230) (lf 1261056277933662230)) (node (lf 121509793800333) (lf 137455329034356) (lf 121509793800333) (lf 121509793800333)) (lf 138555110105268) (lf 92369915805712)) (node (node (lf 3288702989) (lf 7527109350565335220276) (lf 3288702989) (lf 3288702989)) (lf 65426781003799) (lf 1139548161054703804) (lf 107213926793246)) (node (node (lf 135252279746710) (lf 107761535320076) (lf 135252279746710) (lf 135252279746710)) (lf 8389369885) (lf 3490079) (lf 107214061240366))) (node (node (node (lf 81000834017446539126980612) (lf 1117004868713644108) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1564849) (lf 115459056353306) (lf 1564849) (lf 1564849)) (lf 62129856700463) (lf 3244397)) (node (node (lf 50031738707979) (lf 7822239228152575868956) (lf 50031738707979) (lf 50031738707979)) (node (lf 114363102445710) (lf 8707908146763358076998) (lf 114363102445710) (lf 114363102445710)) (lf 136356019486902) (lf 136350381572112)) (node (node (lf 131404458745999) (lf 8707493781512778776584) (lf 131404458745999) (lf 131404458745999)) (lf 972895731106496662) (lf 140204511772862) (lf 131952334995486)) (node (node (lf 16711622839) (lf 134149814779916) (lf 16711622839) (lf 16711622839)) (lf 6376054863) (lf 3522861) (lf 1144009973803499566))) (node (node (node (lf 9961593105864873598986) (lf 1080980469741125716) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 13691822274) (lf 129755526299716) (lf 13691822274) (lf 13691822274)) (lf 62129856946281) (lf 3375481)) (node (node (lf 121506572230797) (lf 138546787188766) (lf 121506572230797) (lf 121506572230797)) (lf 16174948559) (lf 1121531563521802424) (lf 981874339165716504)) (node (node (lf 11879702701) (lf 9002686722688942260232) (lf 11879702701) (lf 11879702701)) (lf 16711885015) (lf 3211529) (lf 927848736896958504)) (node (node (lf 137451571470490) (lf 129751902421006) (lf 137451571470490) (lf 137451571470490)) (lf 1925315) (lf 3522881) (lf 918834390481076278)))) (node (node (node (node (lf 40134926016521) (lf 981891933633462330) (lf 40134926016521) (lf 40134926016521)) (node (lf 12684992669) (lf 9076870019049658892302) (lf 12684992669) (lf 12684992669)) (lf 8255299691) (lf 3195219)) (node (node (lf 47830836387863) (lf 1135039060579942512) (lf 47830836387863) (lf 47830836387863)) (node (lf 1679437) (lf 135254024044626) (lf 1679437) (lf 1679437)) (lf 68727597867093) (lf 3408255)) (node (node (lf 1384489) (lf 6863008545114027376684) (lf 1384489) (lf 1384489)) (lf 134704470319301) (lf 1144052309766652090) (lf 954870333855924252)) (node (node (lf 466999) (lf 9076842994153359736840) (lf 466999) (lf 466999)) (lf 137453719216282) (lf 3490073) (lf 927836092177694764))) (node (node (node (lf 10403045515) (lf 131952334995528) (lf 10403045515) (lf 10403045515)) (node (lf 17114325179) (lf 7748524306153106620438) (lf 17114325179) (lf 17114325179)) (lf 139104396091597) (lf 3490145)) (node (node (lf 12416393367) (lf 819740897712521244) (lf 12416393367) (lf 12416393367)) (node (lf 1062970472298815628) (lf 129755526299716) (lf 1062970472298815628) (lf 1062970472298815628)) (lf 69827109511255) (lf 107214061027344)) (node (node (lf 130304007577741) (lf 963870381587365942) (lf 130304007577741) (lf 130304007577741)) (lf 103367511432038939215052822) (lf 2089087) (lf 102265520603166)) (node (node (lf 3825655849) (lf 127552744914956) (lf 3825655849) (lf 3825655849)) (lf 14832853149) (lf 3227941) (lf 927848737299611694))) (node (node (node (lf 112160656171146) (lf 954876381639639118) (lf 112160656171146) (lf 112160656171146)) (node (lf 104466222612656) (lf 135250265948186) (lf 104466222612656) (lf 104466222612656)) (lf 140203907735787) (lf 3408241)) (node (node (lf 119857237680266) (lf 8043699236229295472668) (lf 119857237680266) (lf 119857237680266)) (node (lf 1712209) (lf 129756465823826) (lf 1712209) (lf 1712209)) (lf 13872496543863466033208) (lf 756694357796782104)) (node (node (lf 130854635823246) (lf 7305550239107557474312) (lf 130854635823246) (lf 130854635823246)) (lf 1777753) (lf 3187075) (lf 139648916504606)) (node (node (lf 12416524441) (lf 9003074034455920082956) (lf 12416524441) (lf 12416524441)) (lf 6375989279) (lf 3277107) (lf 918833290969448500))) (node (node (node (lf 113261375774858) (lf 1135023667417153620) (lf 113261375774858) (lf 113261375774858)) (node (lf 47834058006599) (lf 1622086) (lf 47834058006599) (lf 47834058006599)) (lf 13577312604388730732592) (lf 3473785)) (node (node (lf 17044242358287) (lf 6862963506918730334248) (lf 17044242358287) (lf 17044242358287)) (lf 50033618231379) (lf 69827377979483) (lf 89620666892316)) (node (node (lf 16174686381) (lf 107761266884616) (lf 16174686381) (lf 16174686381)) (lf 16711884953) (lf 3178765) (lf 963877533915988008)) (node (node (lf 4094124077) (lf 107761669537806) (lf 4094124077) (lf 4094124077)) (lf 1908841) (lf 3293509) (lf 954863187500105782))))) (node (node (node (node (node (lf 1335435) (lf 1080971125167358006) (lf 1335435) (lf 1335435)) (node (lf 8389107765) (lf 9076689875064563744782) (lf 8389107765) (lf 8389107765)) (lf 1621361844068098088) (lf 3293511)) (node (node (lf 10035389090457605734408) (lf 1117010366271782998) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 13826056386) (lf 137452242026566) (lf 13826056386) (lf 13826056386)) (lf 132507192074417) (lf 3244411)) (node (node (lf 3557138473) (lf 7527109343968265453608) (lf 3557138473) (lf 3557138473)) (lf 117661972979906) (lf 13946297033705294348346) (lf 878297595318222876)) (node (node (lf 20535787572) (lf 129751499767816) (lf 20535787572) (lf 20535787572)) (lf 52232909905947) (lf 3440913) (lf 1116985077504344104))) (node (node (node (lf 1245321) (lf 1135014320964337722) (lf 1245321) (lf 1245321)) (node (lf 4228341807) (lf 127553416003606) (lf 4228341807) (lf 4228341807)) (lf 1941613) (lf 3424597)) (node (node (lf 1252047979033116695) (lf 1144052856904466556) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 59928551661581) (lf 130857722298476) (lf 59928551661581) (lf 59928551661581)) (lf 1675405039931916340) (lf 94568939282476)) (node (node (lf 57727649128457) (lf 7600977387255553949740) (lf 57727649128457) (lf 57727649128457)) (lf 14832804037) (lf 14020088513050138345532) (lf 1116982328255512604)) (node (node (lf 974903) (lf 8707502790911056789516) (lf 974903) (lf 974903)) (lf 8389369947) (lf 3473693) (lf 1116987276527599660))) (node (node (node (lf 15944059559941) (lf 139648916504648) (lf 15944059559941) (lf 15944059559941)) (node (lf 516157) (lf 9076743922658138800150) (lf 516157) (lf 516157)) (lf 1135039063399415980) (lf 3228003)) (node (node (lf 32437673631771) (lf 7527028272577902870556) (lf 32437673631771) (lf 32437673631771)) (node (lf 12322920488879407095822) (lf 9224480030123436720196) (lf 12322920488879407095822) (lf 12322920488879407095822)) (lf 1684415537855774774) (lf 13086818320)) (node (node (lf 129754989961356) (lf 9372080996614564446262) (lf 129754989961356) (lf 129754989961356)) (lf 119311441649815) (lf 14093884496544365527102) (lf 112163272884254)) (node (node (lf 8120639541) (lf 107761535320076) (lf 8120639541) (lf 8120639541)) (lf 14832738461) (lf 3211559) (lf 981880387217866798))) (node (node (node (lf 25840603766799) (lf 1117005968225271886) (lf 25840603766799) (lf 25840603766799)) (node (lf 1630403) (lf 9076689881661633511450) (lf 1630403) (lf 1630403)) (lf 140203773485263) (lf 3277173)) (node (node (lf 1279072875734867994) (lf 9372080982320913285148) (lf 1279072875734867994) (lf 1279072875734867994)) (node (lf 5436448841) (lf 137455463252086) (lf 5436448841) (lf 5436448841)) (lf 136905775554745) (lf 837759151089598488)) (node (node (lf 7583703087) (lf 9076437670186895654920) (lf 7583703087) (lf 7583703087)) (lf 5973385289) (lf 3326211) (lf 819747502097350696)) (node (node (lf 8254906427) (lf 84671925010446) (lf 8254906427) (lf 8254906427)) (lf 761945) (lf 3506491) (lf 1080962877555081268)))) (node (node (node (node (lf 73733) (lf 1144014371850010678) (lf 73733) (lf 73733)) (node (lf 12685107381) (lf 130851414065166) (lf 12685107381) (lf 12685107381)) (lf 16644964585) (lf 3539273)) (node (node (lf 14295670941) (lf 1080983768276009050) (lf 14295670941) (lf 14295670941)) (node (lf 40136939708425) (lf 1949806) (lf 40136939708425) (lf 40136939708425)) (lf 132507057660081) (lf 3416479)) (node (node (lf 160531650772996) (lf 9371864816135868874792) (lf 160531650772996) (lf 160531650772996)) (lf 48933972369477) (lf 139105067163867) (lf 89620667236380)) (node (node (lf 499765) (lf 8560172030501967134728) (lf 499765) (lf 499765)) (lf 138003542139091) (lf 3211543) (lf 783720904101576748))) (node (node (node (lf 1138699) (lf 113260637044808) (lf 1138699) (lf 1138699)) (node (lf 4228309023) (lf 135249997512726) (lf 4228309023) (lf 4228309023)) (lf 68727060930637) (lf 3391835)) (node (node (lf 117659959230615) (lf 138546786844688) (lf 117659959230615) (lf 117659959230615)) (node (lf 114912724033677) (lf 134156391448686) (lf 114912724033677) (lf 114912724033677)) (lf 136905641074869) (lf 89620398407696)) (node (node (lf 127555161366664) (lf 9297978763947629002798) (lf 127555161366664) (lf 127555161366664)) (lf 1761367) (lf 139105067245757) (lf 1144021518205829148)) (node (node (lf 135802505322647) (lf 84671790792716) (lf 135802505322647) (lf 135802505322647)) (lf 6241820701) (lf 3408159) (lf 819750800632234030))) (node (node (node (lf 42333143932933) (lf 963882483530252364) (lf 42333143932933) (lf 42333143932933)) (node (lf 1441185969646010416) (lf 107762474844186) (lf 1441185969646010416) (lf 1441185969646010416)) (lf 1957999) (lf 3178857)) (node (node (lf 32437673615371) (lf 9371720694350722990108) (lf 32437673615371) (lf 32437673615371)) (node (lf 131405666967695) (lf 135253218738246) (lf 131405666967695) (lf 131405666967695)) (lf 140204310192311) (lf 117658683621392)) (node (node (lf 7449468943) (lf 8043735291414593568844) (lf 7449468943) (lf 7449468943)) (lf 135804116164759) (lf 140204578824383) (lf 117658683621406)) (node (node (lf 12416639157) (lf 9224254819355742208012) (lf 12416639157) (lf 12416639157)) (lf 6376087631) (lf 3326247) (lf 1116988376039227438))) (node (node (node (lf 43432789794827) (lf 963886879429279828) (lf 43432789794827) (lf 43432789794827)) (node (lf 11953832472922519257092) (lf 9003083049351756234778) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 1080995317913600174) (lf 3252619)) (node (node (lf 12684861595) (lf 927841584031383582) (lf 12684861595) (lf 12684861595)) (lf 5436416017) (lf 136905641238713) (lf 927831143637172248)) (node (node (lf 3288670225) (lf 7748308125674411048968) (lf 3288670225) (lf 3288670225)) (lf 5973286937) (lf 3514795) (lf 918826693899681832)) (node (node (lf 138001528610971) (lf 1163278) (lf 138001528610971) (lf 138001528610971)) (lf 1777873) (lf 3440961) (lf 837769597188259894)))) (node (node (node (node (lf 1122313) (lf 954865386523361338) (lf 1122313) (lf 1122313)) (node (lf 12685058221) (lf 8781695092272004923406) (lf 12685058221) (lf 12685058221)) (lf 1925227) (lf 3359055)) (node (node (lf 14228553884) (lf 1144034163059310682) (lf 14228553884) (lf 14228553884)) (node (lf 99135164195684672269221896) (lf 127557442535506) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 1085498367650955440) (lf 3539325)) (node (node (lf 19730382888) (lf 6862999537914772619308) (lf 19730382888) (lf 19730382888)) (lf 119311307530437) (lf 1144052860663447770) (lf 927831143905607708)) (node (node (lf 16443220149) (lf 8707908112678497615880) (lf 16443220149) (lf 16443220149)) (lf 137453719216338) (lf 3375385) (lf 94568939323436))) (node (node (node (lf 1197971795471335435) (lf 117658683621448) (lf 1197971795471335435) (lf 1197971795471335435)) (node (lf 8523341855) (lf 7748515298953851863062) (lf 8523341855) (lf 8523341855)) (lf 13429788191944845393964) (lf 3408225)) (node (node (lf 10330573028832560988168) (lf 1135007169977434128) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 130306960629901) (lf 137455463252086) (lf 130306960629901) (lf 130306960629901)) (lf 136355885252788) (lf 107213658325008)) (node (node (lf 4094009357) (lf 7600977391653600460852) (lf 4094009357) (lf 4094009357)) (lf 65426780905495) (lf 1139548161054572732) (lf 95668450738206)) (node (node (lf 135252682399894) (lf 108861046964236) (lf 135252682399894) (lf 135252682399894)) (lf 14832853205) (lf 3522847) (lf 918829992434565166))) (node (node (node (lf 81000834017453136196747268) (lf 1135019267223158860) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1548473) (lf 129752707727386) (lf 1548473) (lf 1548473)) (lf 69826438324271) (lf 3211631)) (node (node (lf 120407060603019) (lf 9297978754052024352796) (lf 120407060603019) (lf 120407060603019)) (node (lf 130855844044942) (lf 8781695123058330501190) (lf 130855844044942) (lf 130855844044942)) (lf 139654554370230) (lf 138549404860432)) (node (node (lf 104465417232526) (lf 5534662808028219293704) (lf 104465417232526) (lf 104465417232526)) (lf 1108004270019068054) (lf 140204511707326) (lf 136350381572126)) (node (node (lf 12416622761) (lf 137448349712396) (lf 12416622761) (lf 12416622761)) (lf 8523604055) (lf 3457327) (lf 819754099167117364))) (node (node (node (lf 11678113930) (lf 1080980471888609364) (lf 11678113930) (lf 11678113930)) (node (lf 14228693186) (lf 130855037943876) (lf 14228693186) (lf 14228693186)) (lf 13577312605488510992432) (lf 3408249)) (node (node (lf 14832345229) (lf 1135020364117164062) (lf 14832345229) (lf 14832345229)) (lf 16174948557) (lf 1121531562716496056) (lf 1116982327987077144)) (node (node (lf 11879702697) (lf 9076473698983914684424) (lf 11879702697) (lf 11879702697)) (lf 14564384921) (lf 3293449) (lf 954855490918711336)) (node (node (lf 137451705688218) (lf 130851414065166) (lf 137451705688218) (lf 137451705688218)) (lf 1925283) (lf 3547567) (lf 918841538581725238)))) (node (node (node (node (lf 40134926082057) (lf 1080966176089964602) (lf 40134926082057) (lf 40134926082057)) (node (lf 16980091053) (lf 84672461881366) (lf 16980091053) (lf 16980091053)) (lf 1630370142700273771) (lf 3277139)) (node (node (lf 47832447000599) (lf 1144046257687216240) (lf 47832447000599) (lf 47832447000599)) (node (lf 59928820162629) (lf 137453047332946) (lf 59928820162629) (lf 59928820162629)) (lf 68727597867061) (lf 3441023)) (node (node (lf 401449) (lf 7822257251347178405932) (lf 401449) (lf 401449)) (lf 14295916741) (lf 2072701) (lf 963859940924637212)) (node (node (lf 7986421815) (lf 9076861008551869251592) (lf 7986421815) (lf 7986421815)) (lf 137453652033690) (lf 3522841) (lf 954857689941966892))) (node (node (node (lf 1155085) (lf 131954482479176) (lf 1155085) (lf 1155085)) (node (lf 12819292335) (lf 8560181045397803286550) (lf 12819292335) (lf 12819292335)) (lf 139104396091565) (lf 3514795)) (node (node (lf 14563877015) (lf 954848888546902044) (lf 14563877015) (lf 14563877015)) (node (lf 1062970472097415308) (lf 137452107808836) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 69827109511223) (lf 98966985670672)) (node (node (lf 130304812884109) (lf 1135007169977581622) (lf 130304812884109) (lf 130304812884109)) (lf 119311441748167) (lf 69827243729007) (lf 107214866432030)) (node (node (lf 3825655833) (lf 129751768203276) (lf 3825655833) (lf 3825655833)) (lf 14832804045) (lf 3260709) (lf 954858789453594670))) (node (node (node (lf 112161729912970) (lf 963883580894396494) (lf 112161729912970) (lf 112161729912970)) (node (lf 565315) (lf 137449289236506) (lf 565315) (lf 565315)) (lf 132507192090831) (lf 3457393)) (node (node (lf 981886983818403978) (lf 9298077833243826683932) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 5436465229) (lf 135254024044626) (lf 5436465229) (lf 5436465229)) (lf 13872496543862660726840) (lf 774708756306296856)) (node (node (lf 1450033) (lf 7748272096877392019464) (lf 1450033) (lf 1450033)) (lf 5973401685) (lf 3195139) (lf 774711505823563816)) (node (node (lf 16711622825) (lf 82472901722126) (lf 16711622825) (lf 16711622825)) (lf 8523603999) (lf 3309875) (lf 927840490224205876))) (node (node (node (lf 9346855575561) (lf 1144030864524427348) (lf 9346855575561) (lf 9346855575561)) (node (lf 1468216364308684866) (lf 115462009143366) (lf 1468216364308684866) (lf 1468216364308684866)) (lf 132507192107241) (lf 3506553)) (node (node (lf 10551816850382935736334) (lf 7527046293573482151976) (lf 10551816850382935736334) (lf 10551816850382935736334)) (lf 1522263958689046594) (lf 69827377979451) (lf 107212852936732)) (node (node (lf 16174686377) (lf 108860778528776) (lf 16174686377) (lf 16174686377)) (lf 1117012018962530456) (lf 3293453) (lf 981877088682983464)) (node (node (lf 4094124061) (lf 8781532962685419290638) (lf 4094124061) (lf 4094124061)) (lf 66528037642313) (lf 3342661) (lf 963870386754863158))))) (node (node (node (node (node (lf 1597579) (lf 1116992774085738550) (lf 1597579) (lf 1597579)) (node (lf 4094009373) (lf 115458251046926) (lf 4094009373) (lf 4094009373)) (lf 1621357445551554600) (lf 3342663)) (node (node (lf 12147990681) (lf 1135024764781297750) (lf 12147990681) (lf 12147990681)) (node (lf 14362927298) (lf 1720402) (lf 14362927298) (lf 14362927298)) (lf 132507191877809) (lf 3342715)) (node (node (lf 3020234757) (lf 1116985074618269736) (lf 3020234757) (lf 3020234757)) (lf 119860996235458) (lf 13946306040904549089338) (lf 810737553593761820)) (node (node (lf 20535787574) (lf 135249057988616) (lf 20535787574) (lf 20535787574)) (lf 67626072694811) (lf 3457297) (lf 1134999476013858856))) (node (node (node (lf 1376393) (lf 1144016570873266234) (lf 1376393) (lf 1376393)) (node (lf 4228341791) (lf 129752439291926) (lf 4228341791) (lf 4228341791)) (lf 68726792478797) (lf 3359063)) (node (node (lf 118209782161559) (lf 756690501989793808) (lf 118209782161559) (lf 118209782161559)) (node (lf 12249124504285802504204) (lf 134156257230956) (lf 12249124504285802504204) (lf 12249124504285802504204)) (lf 1675407238955171892) (lf 98966985793588)) (node (node (lf 128104984289417) (lf 9371864818334892130348) (lf 128104984289417) (lf 128104984289417)) (lf 16443482325) (lf 14020088509751603462204) (lf 1134996726765027356)) (node (node (lf 7986405399) (lf 8781289767206029213708) (lf 7986405399) (lf 7986405399)) (lf 6241869853) (lf 3490077) (lf 1135001675037114412))) (node (node (node (lf 24740957921293) (lf 927853684363739212) (lf 24740957921293) (lf 24740957921293)) (node (lf 516153) (lf 9076843001849941131286) (lf 516153) (lf 516153)) (lf 1080994218401956012) (lf 3260771)) (node (node (lf 50029859676187) (lf 6641602571436743295004) (lf 50029859676187) (lf 50029859676187)) (node (lf 100949364644900102929432590) (lf 115462009143366) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 140204444672215) (lf 112161125400592)) (node (node (lf 1433647) (lf 7600977394952135344186) (lf 1433647) (lf 1433647)) (lf 135804250415255) (lf 14093884494345342271550) (lf 113260637044766)) (node (node (lf 3825541145) (lf 8707745985290935238668) (lf 3825541145) (lf 3825541145)) (lf 16980353181) (lf 3227943) (lf 981891932828155950))) (node (node (node (lf 43432789811215) (lf 1135020366734786638) (lf 43432789811215) (lf 43432789811215)) (node (lf 1728707) (lf 134150754304026) (lf 1728707) (lf 1728707)) (lf 140203773255855) (lf 3309941)) (node (node (lf 10478164998020038606860) (lf 954858784151683102) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 7583965261) (lf 9003083080138081812562) (lf 7583965261) (lf 7583965261)) (lf 136905775456473) (lf 878304192119652376)) (node (node (lf 3288703017) (lf 82472499068936) (lf 3288703017) (lf 3288703017)) (lf 8120901717) (lf 3350935) (lf 837761900606865448)) (node (node (lf 8254873627) (lf 7748326143371455447054) (lf 8254873627) (lf 8254873627)) (lf 1585318752055656528) (lf 3350935) (lf 1116991674574110772)))) (node (node (node (node (lf 4630585349) (lf 102265520717882) (lf 4630585349) (lf 4630585349)) (node (lf 12685107373) (lf 135249460641806) (lf 12685107373) (lf 12685107373)) (lf 136355549880488) (lf 3391821)) (node (node (lf 12080873624) (lf 1080983770423492698) (lf 12080873624) (lf 12080873624)) (node (lf 57730333745223) (lf 1998964) (lf 57730333745223) (lf 57730333745223)) (lf 132506789224625) (lf 3441021)) (node (node (lf 160532187643908) (lf 9371900844932887904296) (lf 160532187643908) (lf 160532187643908)) (lf 64327135158341) (lf 139105067032763) (lf 107212853280796)) (node (node (lf 7852236853) (lf 8707754990291166740488) (lf 7852236853) (lf 7852236853)) (lf 121510733439131) (lf 3277079) (lf 810742501865848876))) (node (node (node (lf 1006739467) (lf 113262784528456) (lf 1006739467) (lf 1006739467)) (node (lf 8523341879) (lf 137449020801046) (lf 8523341879) (lf 8523341879)) (lf 68727060930605) (lf 3440987)) (node (node (lf 14362787991) (lf 837764092583575568) (lf 14362787991) (lf 14362787991)) (node (lf 130306155323533) (lf 137454926381166) (lf 130306155323533) (lf 130306155323533)) (lf 139104664330421) (lf 89620666875920)) (node (node (lf 127555698237576) (lf 954858784151896110) (lf 127555698237576) (lf 127555698237576)) (lf 65426781003847) (lf 139104664527069) (lf 92369915805726)) (node (node (lf 104465954168982) (lf 7231817308207136849932) (lf 104465954168982) (lf 104465954168982)) (lf 8389369933) (lf 3440927) (lf 837765199141748782))) (node (node (node (lf 42334217674757) (lf 981896879892283468) (lf 42334217674757) (lf 42334217674757)) (node (lf 1564861) (lf 108861986488346) (lf 1564861) (lf 1564861)) (lf 69826572574799) (lf 3309929)) (node (node (lf 50029859659787) (lf 9297942725255005323292) (lf 50029859659787) (lf 50029859659787)) (node (lf 131405532684431) (lf 137452242026566) (lf 131405532684431) (lf 131405532684431)) (lf 139654621749462) (lf 119857706909712)) (node (node (lf 11142328850567662002190) (lf 9298113888429124780108) (lf 11142328850567662002190) (lf 11142328850567662002190)) (lf 135804116066455) (lf 140204310388927) (lf 117660831105054)) (node (node (lf 12416639145) (lf 8707754992490189996044) (lf 12416639145) (lf 12416639145)) (lf 8523604059) (lf 3375405) (lf 1135002774548742190))) (node (node (node (lf 43433863536651) (lf 963886881576763476) (lf 43433863536651) (lf 43433863536651)) (node (lf 11953868501719538221060) (lf 1605700) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 1144045712696787118) (lf 3277175)) (node (node (lf 14832345243) (lf 1135007169977434142) (lf 14832345243) (lf 14832345243)) (lf 7583965201) (lf 136905641107641) (lf 954852741401444376)) (node (node (lf 7583703081) (lf 8559964864919107715080) (lf 7583703081) (lf 7583703081)) (lf 8120901657) (lf 3547567) (lf 918841537642201128)) (node (node (lf 104466222637210) (lf 115458251046926) (lf 104466222637210) (lf 104466222637210)) (lf 14765719760) (lf 3473729) (lf 100066497462326)))) (node (node (node (node (lf 22541666230281) (lf 963872585778118714) (lf 22541666230281) (lf 22541666230281)) (node (lf 12685058205) (lf 9003056021156922195982) (lf 12685058205) (lf 12685058205)) (lf 7449976939) (lf 3457359)) (node (node (lf 1237015) (lf 1117024659922944112) (lf 1237015) (lf 1237015)) (node (lf 99135754527527676485877768) (lf 129756465823826) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 1085497268139327664) (lf 3359103)) (node (node (lf 19730448424) (lf 7527082324569524437036) (lf 19730448424) (lf 19730448424)) (lf 14564368595) (lf 1144052860663447738) (lf 927848736091652124)) (node (node (lf 134153036562613) (lf 8781695088973470040072) (lf 134153036562613) (lf 134153036562613)) (lf 120960977617050) (lf 3424537) (lf 918828892922937388))) (node (node (node (lf 9597722763) (lf 117660831105096) (lf 9597722763) (lf 9597722763)) (node (lf 12819325111) (lf 9076680872263355498518) (lf 12819325111) (lf 12819325111)) (lf 139104396091627) (lf 3440993)) (node (node (lf 1261056277933662216) (lf 7822203197156533583896) (lf 1261056277933662216) (lf 1261056277933662216)) (node (lf 990906280989720716) (lf 8707755023276515573828) (lf 990906280989720716) (lf 990906280989720716)) (lf 138554908508340) (lf 94568939094032)) (node (node (lf 7315234829) (lf 8043699249423435006004) (lf 7315234829) (lf 7315234829)) (lf 103366625961301253300994070) (lf 1139548160517701820) (lf 98966985670686)) (node (node (lf 1515577) (lf 1146892) (lf 1515577) (lf 1515577)) (lf 14832853197) (lf 3178789) (lf 918841538044854318))) (node (node (node (lf 112711552966797) (lf 1135019269370642508) (lf 112711552966797) (lf 112711552966797)) (node (lf 1548465) (lf 130852219371546) (lf 1548465) (lf 1548465)) (lf 69826438094895) (lf 3285391)) (node (node (lf 120409073885339) (lf 7600977378459460927516) (lf 120409073885339) (lf 120409073885339)) (node (lf 1071971074416623758) (lf 8781713137456840015942) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 2039929) (lf 139648916504592)) (node (node (lf 130854635831471) (lf 5682236760618164142088) (lf 130854635831471) (lf 130854635831471)) (lf 1108004270018969750) (lf 140204243271870) (lf 138549404860446)) (node (node (lf 12416622745) (lf 8707908114877520871436) (lf 12416622745) (lf 12416622745)) (lf 6376054815) (lf 3162419) (lf 837768497676632116))) (node (node (node (lf 13825597578) (lf 1117009266760155220) (lf 13825597578) (lf 13825597578)) (node (lf 116561924366530) (lf 135253084520516) (lf 116561924366530) (lf 116561924366530)) (lf 13577312605488510795824) (lf 3424633)) (node (node (lf 14832607389) (lf 1135023662652096542) (lf 14832607389) (lf 14832607389)) (lf 131955422773452) (lf 1121530463204868280) (lf 1134996726496591896)) (node (node (lf 16174686383) (lf 84671522357256) (lf 16174686383) (lf 16174686383)) (lf 16711885013) (lf 3326217) (lf 954870334661230632)) (node (node (lf 1548349) (lf 134149948997646) (lf 1548349) (lf 1548349)) (lf 1597603) (lf 3178821) (lf 927841589735833654)))) (node (node (node (node (lf 9740205152083120300036) (lf 1080971125435793466) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 16980091037) (lf 108861718052886) (lf 16980091037) (lf 16980091037)) (lf 16040960235) (lf 3293523)) (node (node (lf 47832447049751) (lf 1135043456478969976) (lf 47832447049751) (lf 47832447049751)) (node (lf 44535388872717) (lf 129757942218856) (lf 44535388872717) (lf 44535388872717)) (lf 66528305913909) (lf 3473791)) (node (node (lf 335881) (lf 7896044227642150830124) (lf 335881) (lf 335881)) (lf 16443416787) (lf 68727732084845) (lf 963877533110681628)) (node (node (lf 516151) (lf 9003083039456151584776) (lf 516151) (lf 516151)) (lf 1810525) (lf 3375389) (lf 963864889196724268))) (node (node (node (lf 24740152582155) (lf 136350381572168) (lf 24740152582155) (lf 24740152582155)) (node (lf 17114325175) (lf 9002902903167637831702) (lf 17114325175) (lf 17114325175)) (lf 132507057627309) (lf 3539297)) (node (node (lf 14563877001) (lf 1134992876326076444) (lf 14563877001) (lf 14563877001)) (node (lf 8707854109071898083468) (lf 9076743947946906239044) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 66528440148023) (lf 100066497314832)) (node (node (lf 103365905588364) (lf 9298086854736732602422) (lf 103365905588364) (lf 103365905588364)) (lf 135804250415315) (lf 69827243728991) (lf 10939334686)) (node (node (lf 8120639543) (lf 130851279847436) (lf 8120639543) (lf 8120639543)) (lf 16980353237) (lf 3309861) (lf 954870335063883822))) (node (node (node (lf 918828892453707914) (lf 963883583041880142) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 581699) (lf 107762474844186) (lf 581699) (lf 581699)) (lf 140203907735759) (lf 3482023)) (node (node (lf 119859250946186) (lf 9298086840443081441308) (lf 119859250946186) (lf 119859250946186)) (node (lf 5436465225) (lf 130857453863016) (lf 5436465225) (lf 5436465225)) (lf 13872496542763149099064) (lf 783715955561054232)) (node (node (lf 3288719405) (lf 8559928836122088685576) (lf 3288719405) (lf 3288719405)) (lf 5973401673) (lf 3260675) (lf 783718705078321192)) (node (node (lf 16711622809) (lf 82472901722126) (lf 16711622809) (lf 16711622809)) (lf 778333) (lf 3326259) (lf 954862087988478004))) (node (node (node (lf 10035244958226898321416) (lf 981902377450422358) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 1468220762355195970) (lf 129755660517446) (lf 1468220762355195970) (lf 1468220762355195970)) (lf 132507192107217) (lf 3539321)) (node (node (lf 10551960982613777399830) (lf 8043555127638289121320) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 1522266157712302146) (lf 68727731871803) (lf 756694358065217564)) (node (node (lf 1080961229026328744) (lf 1114120) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 1794139) (lf 3244303) (lf 981891932425502760)) (node (node (lf 8389107771) (lf 9076680867865308987406) (lf 8389107771) (lf 8389107771)) (lf 66528037642281) (lf 3162439) (lf 963877534855512118))))))
set_option maxRecDepth 524288 in
private def p23684 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2f7e0d580a48cdb069426245f3823e19b22f2c58d014906a62d985e4833b06a40ce85f297bb09d41398371077a0fba5edc37309e52f660d88bd783a202aa5e9c28b04fd2dae05c80288ca7194c1f84b358bba060a34cc65d08f11a360f581ed04b519d61bd8092856719d4345852280fb0acc5a6405380fa014a341c18903091a06146827e8cf3048c336c00d0219199629585188baf060c2eb81108cc70044086465f80722cb232bc66b098517562ea85648ca72c2c17e465180722f4a326c26516a9192623b863d8cba18ca2cec36d0b3918c61148b6a852b0b9414a42a987520aa22fac1d51669179e0e781ae84e30974138426f84ba09ba136c25d04d909fe12f827e8ba717d42e945a98bea16a22d9c63d0b65000e2f380028bbf179c2ef45938bce164a2bbc5e70aed164631885908afb18c42be45758c6215d220ec65f0839185e32f86168c23197c30845d58cbe17522e8c65f0ba118a633c86288c4b19e431246098cf21822316c68d0c59183e346860e8bc71a342f140358d3200d231fc6570cc918e633686528ae71a0c2b946378d02198a31ac6810c991076328841c87e319241f843e78c7e0f9a319c63907cd17c631b83e68bdf18d41f345798c660f9a126c5f1049915962f7824c806b15e401a40038aca000a2aec55d00050bf613082fc860309841804bd584c62bb2140c25f05012f3e1758bce97830e9c5e0427784c609da5a4c1d516ed0c161338304850f0994143428584ca0a12183c267060d0c26133830884e7098c1394b4784362d1a2f9c24d07ce2d242f94bd381d603722f4c5e904992f4612685f50be52e0e167828282b71064545415982b2094c0ad45cd84be1732085c19102152c560098b148c57185c32f862a8cdf195c337427d84be09f258ac1110b6f0fc45c185b69297097c58a81188ac3000c2b085ca92930fc400185610c91248e2e281168cab1a0c32a464b8c960fc2306c94b124610bc4a4459d816e0a5c306859c979f05bc200847a979b087c29b4bcb895e2f261df8534978f082c29245958b5616525e2c41f08dd2f0e2058026855309ac17282a8973f0f9c5cf8102852b0d941358294978307f406580e4977f0d8c04d80b2977b01241d880e89777081c02380e89773099c18f83068b0f072c1b783e70b0e02ca2e6c5cd022d162e2c5860d8bea18325dbc6610b1318f42c44bb582e20bbc0404ba387662e8c2da85269767072c1b780b3174e137a5d8c3b30416149c466c0e50b6b1a4c2d3c63d0b4d15be2b785b491632c7c23d48ab919a22ac02888b0919b012402588cc975f1a3c2b4c5690c4a0c425d6c20b0766148c5c484da9757082c1d980e88bdb093405a85ed0b2f19e42cb4ba98bda09325b8cb71049916862d080e6974f19f42cdc63d0b352e9605380c09747082c0744b8b893a2e2a2b6c56d0b3602da5d0c3e7010215ac31c4b9f8b5618ca2c3c5970cf218da2b5c56b0b0d2e7618582748cb319642d5c6990b552e165c286248cd71a0c3354b9b83ce2bd22afc55f00052e6605c80ac972f12cc5cac08d09612e4e2b7858a8c8319041f8465d8ad61972305c67b0cbe182a5c8c0850b0a15a42cb80b6971f2bc42ff4b8d82e20bbc23d4b8b840a149a5c4c6750d171a343454b878b7e17ee31885fa970b19e434745f787e217dc5c1c6810c812e0601d80de96270c0430ec0030c3a195c2af45718d0215c22e6c5cd162609fa5bfc34b05052df601d800896f7102c27b4b79874e0f2c5b74b7782f204a25bac361037e08ac25f8b73849a13745b8c6770bd92dbe2d080e896db00e402e40d581aa00225a2c3e7168a0c4a5b5c3a10a022d9e1f38b670a852da61f3854716cf2cfc3194b6587760fba5b1c23d16a12d865a08b248d2f1a5c34c868896bf08445aec23704b52d6e182839696b309645abc25102a92d5601c800896a705d40944277876a0edc13b45eb8bd609325a8c17502a92d3e10681f084eb098c13a4b41968209325a6c26304ed2d2e01c8058969315bc31f46778ad219da2d0c3e70b421a3431a4b47878a015c07c4b458c6a188e34686228c7715b431d83e6968709342a38b418bd22cfe34c86968b1b1a0c2c64b3d8842112259dc179042a04fa59cc215032d2cde0ea808e966b08540bc825a966710841fc4b31846e07ba597c26500112cb613180088b8f098c1fc457f8b8e19b42bf4b2b84ca0d2418445e18d321782594c42307f12c9e2a484d4850709941414b2587b2151a591c68d0b412c8623c8b1f849a197432f85ee8d0b19b434246278d32189a30fc6590c2b1a6430a45638c3e129c2b186668c87190c1f84b1d8b92163e32b858e8c0b18c43024b1b95f2170a58cc0b906ad2c5e00185618ac615822b3c5670b992c562e682811627159c3034b118c0a18c42e5455b8bee156c2acc55900052c3e00981108b83159c2e042ff84c20bfa586caf10c312bbe0018aef02212c2e318861e8c8f0fc417f86471613195c30e45c587e217143418642960f09841808187160b187c31885dc9607053408c4b01834a2bd61f88af5030d2bfe57585d895fb06940c34afb8c8e0fc22ebc5d715f31a042db4af7832206122bdc6810af52bd632385db8cae176a579c03700f12bc634085f695df16dc340855895db00dc00446018d061802322c64507e12bae34185c495d30bac0b7840108f1) (q (ReplayFast.packedGroup 6 0x1a1e30d8b070b1a033405246798bbe1a1a203c679080e317269fc28d04f934f61f582d0985b0a2c6168d069a770a342fe4647870e106c32344078862101a15ac2b507dd34e60bd805c9a6f08540a04d35832e34ce10b80909a63075c1ba80c0981f15d42df4639841a065a2ddc1d7012110d607a80908853044421a86390b75109e0098c0f084e10a2582cb0505f934be1468b869a5b0abc02e4d2b84821342694c5490a29349e24084689a4b016c10d805c9a4703d404a4d2185e20a1268fc20f00c131660878c590b79347612085548cff15bc33f413d827a04ec12d4c6786e2319a68dc54909a118660c8801305fa158c30c8af915e204442198c4c9a3306446064d17862e0c1267fc0b10125319e1ba80928bfb30b4137427f84de2e3c13f45f98322319a214c2710bfa17e42e0863f08520442607c01304ba2bec3258cff0c7e17042538433022110ae029864a884f004c21584270222303c68ac63f0b79344e196819909ae134a688c19113ed343e14d8c4c9a1b0a3408f8b869a17079c1c38b069a0705dc0aa465384c2194a2adc25d0ab516861d885a08c630f3c3184cf9844633e266bc2df19ad33fe00985f69747082c5d14cf782e2340a67ac16519ed014e12f80028017002c02940e38762038a642c209190933ae2558cfe998b0dbc67a4cbb85de33aa097c3b3197504b60978259025932be2118cc498f30dbc657441f883e31e25e3c3b3178d2dee0ee8b7a8bcf08f42f34c7d83be31f25f8c37317e12f361e38bcc9a1311f42074d0785163172682c25304b206ba681c2ef01022edc6754d0186d60ff426e4cff8432076429a83e909ed33f60b9815499f7059423c4cf983f206e42b24cf788a611e267ac1cb09b933ce2cb80b499e30d3c14345ed86de072c2f64cef88be1552458c17105de22c25c6c3a50a4118f6177863d1719158e0c8856305f933b620f847d08d533ae0b884768c9305c417786488a7b14f42624c6998d20212674c4e108192dce0e5836f16e5339e2d38bc098db31b41264ce58bde2c8c0724c7587ba31d2671c2b309bd15b62cd80b2838f071c00b816d0ad933862f88cdf8c520ce266ec56b0ac9336e001860704f919961db866499b30eec07c4cd786be0f4c1f34cd58066000a214c429094d334e10e8173027d334621085290a31333e1798494999b0c2c04a4ccb82861e5a664c4170c8117de12e85f68c8f09843234663826e198a663c15700e933162a484689987046c2094b1b96360432660c4e1096532fe07280ff0b56167a5d4c0b30b2e2ea265ec3dd046a040265dc20b0a4532e6270841297ef2fdc0c34c6f876a31ba0a2c3870601050e0a18257028932de0b882ef08f132d6132845f05e60b42659c0650462040a658c2e9075217c2657c1cb09b532b61c382fe995708fc2668556979708645e54c05980a1252654c33105f9329e07580d8994b0c2c0494ca3877214da615c2411855328611f8552993f05dc24b4c9d83a206ba136c29304d915de2bb801e857b0bc416a42b9857a0fac15c4c9b89a213541b984f68aef15dc2fe4c9986e2024a64bc179041e096a64ac03d027d324e0f880d88c9f0bcc231817709291816145840704fa18143274c91814a0a042c98606991f0dc41f74c8d8a92133a617c1a3185d2fc62658bf099170dcc27a4c8986e20c0c1aa4c87869a0c12642c3b300a210cc07385b50a49320e0e2849d09b5038e02480e2990308fc266855298ff0d3c1414c7d86f613da63cc47d18f231ee120846898f311f423641f5876e0ef418341f383e6093c0fa4c77805e2c5a5c3c01304de2e1c0874b6787ba08d45b34c75846a15122fbc5f704e131ce59f854498e30e4c06d4c6f86060e5a636c5a701c931ae0738bb518d315ac2d2467b83960dbc26e84790cba19ea633c1a30305319601d807680e700cc0394c6386960c222c5c58b052d318657c810e98bf004c2db810e98bb004c1364c5b95f631662ed818298af062462ac0eb012917162e28b0298a70c7c1824329865209d22d0c20700a21682628c0ff0ade0f9a627c26507f1313600982708b6315ac2d84c4b824204520dac01303692c3658682fc98930c0c1ca4c47883e0fe261fc013187d01ce07d8072988b17740c34c43829a0452620c033162d30fe2fb826e987b1e043c584510ebd30ee3e9844f0f9130e634585ee986f2e345db8bb480a700bc0294c3580260432619cb3f0a8d30c62dc8aeb022d30be2b081168adb15b41264c2d971e09f2615c4670aad30a60e984f4984f03e410b8092984b0ed41cd4c2387260c1a610c23d183f07440d84c1d89ae130a2f5c1ff0a461a2c2f54c1b834a045a60cc3930611305e0d3818696ab099c5aa4c1584ce2df2609c21502e6096a5f9c51b0a2e0ee45f94c11858e187c23c4c0f861e129a606c1a50305302e0bd84929813046c0cc8116980f02e40124bdf86662f7a602c2f305092d065a0854498070c2c1bf82fe98030cb417e4bff85fa2ff6196828697f70cb41404bf986960a1a5fbc5db0abd2fd628b823f0aad2fce10c853897e3074c2794bef97de016a0dac26d170e04320d9c1b504a206ca5f7c21b02810c6e18d827497db0c64183431d863a09d25f5c411081a07742794be9871a0fba0c9c19309692f9e01c80eb01b5156e2ad826c97cb0bd42494be385e6124a5f0c4230b8d) (ReplayFast.packedGroup 6 0x16a088c3eb064101361fa83bf077a112414e8ddb0f2e0f04380804d076a1e841858189073e2aec14f81110b7e16f458585db0c7e0c9c5708319011617e456d86dd094a161c1e582fc853b0f046ed8701077e1e9c10583b50f420ef43cb800500be0fac19383210632022c36e8ddd13a627144e88619053a0d8c5bc4ddd854a29ba6edc00507820ef402f83bf1bae376609b89b69baf0fd46eac4491515374e02889bc9ba31c9c2198710933706944cd4dcf82e2020a6e6c0db042207c258ec119163a02922e2c41b0b8926660c889989a9f108c6a74dcb84e60bc45ee4c25860a30941844dc984ce2cca156c273055a2f72588c15b152520ae08a8b11050115f6414882b07f1002e2be800a9b8f35445454417882e0fc26e2c131167916561988b1281fb165407e4d4b962e352a2b0c25f0ac20452589c2611625370e009810e966b2c5c59a4dc1801a047c6dfcdb9021d34be1878d2e8adb15b433e4dbd823e045249dc46302ad144e28983f891e323c449d809b11d523c604e809911e136ee09484109b732c5c2df432581b607ba190c321064a0fba33ac3770ce909fe145827e9b6f13d46458db586ee0c126d9c37506f20c126d6c495188e125a654c371077e0fba5a1c3d902e2113c5a14acf89a6154a34bc3d509fa150c34b85228b170dac00d84030b16020a563c2f1056e0ae41e1844494c7298c5678ac6985b0e8c316c5ef071718b41c5429784f60a5a5efc27b058d2e961f98263088a11241e282f5056d1b9e37286e700112e7610d813e971305e409f47338e621ccc004473d8e761cf400446139712137a302c1cf005117f65ce8ca88ba707446d642a783a22e9213ec12100260a2c61686051b6609f42fe85ff07522be4087820117be010c173816b054e184c2e981389b6730b421886049b6308c40804b5d839a2d726d7c261162d179666883b5072d00862ba85fb004217941374d41865e35026d6c3751749297e52f8ab995720e1c55e4c0b887e302a6d5c28506b1368e0fc8da29b530f1c07c4da3838217a26c8c0b90155356611e817704b52f262238443043a2f22694c4231a51323e1da8c8e9aab2cec2084d2190aa332c21788509a2b03d41e44d138826343e206817d0251342e05e80aa99ff0dec0554cf581b607ca66dc373098e0fbc6908350994b07540ec8412894734542514c31829a29d260bc7c90f1a10bc3e74b03805e2c0a5fbc28d023e17325efc25f19b52bfe1708cf48a7b075c0cb40a3814614f40c1468781d6023a2f2c0b11949141628280a08b87099457640a18026028453d40d3841e07ba050c0d31512179412e8d430242172c2e18567185e164457c8d5f019a043c18580a08bcb068c0698a8915fe061a2c9c5290a2902860c481810142024a2c6c1211861141612e8013019d034e009850504ba033e19881a30b1a1a1c06980cf0bc916360d183310abe2c4c6d18bf68a7b062467f45058026141412e8a910666356429e85dd182e164c069858d0c360c0207dc0fb0e71164e5ef80cd0a7914162828a7b002609746aa85931abe0c2c1878a8f1af2365c0c4852b0346060c2ee8b17006627b46b582848b27004c2ef8593159717e4547459384ba33542ef85931aaa27b40d18003030e060c0668189014a35e419683271ad60a0a33cc30f0322129417e8d130305191e00981830bae177409885fb1a1e1122282ca930a0a191c27081e7012e068c6858187065a177426984cf1616153c65681af061607346bc46478c8e068c5fe8d0a8c8f079c565830f195a18842ef81a3030d14165468a930c8e0c3c185838703ce106c5478d791b2e062428e81850cf21412323c6471525116622c8d90967b14a459e4da788fa10326c8caeb1b2204526d2c25303dd368e2c780d101491a1e1988687060136862f081e89b3f0a2c09085cc960b0cbc5828afc9b3b0dc42694d9b865e0bf26ccc5ab0205365e27084b0959f0e1c5674d958a52110a6accd59162d364e12985569b23046c2084d59866635626c7c1cf036135662c88b0b1ab114f619981a70abe2c4c2c785db014a034460b4471883614f222cc47108b12c0e2b08b029ae714a46b98cd09b1b14a425b4d8b834a2c0a6c4c033140d361e0f38a9c9b0b2a4c20d8a8c97ff0c3c5ff4d838c4e0cea618cc3102192dc65b884da9ab335645ef4d7f806603ec6bf855e9b031384674841302fa2f8a6bfc58f014914f657d866f0a7935f62a381031af715bc3514d7989c212d26bbc327096d35d627084ce9aaf134c6ab84ce9ae7145411d85569ae3108c5464d6d824235b26b7c24108ce15525fbc1a317ed182e26e860b052d35960098d64856b0abc15a4d6d8ac2310a6b5c2cb07dd35a612981409acf16d45e34d6584ba25226b1c5230b6a2eaa6b0c23d02a9357e3108bfe9abb068c5814d5b802609745cd4a8583ce2a126acc0cf0601355e11f85549aab0d0c1434d53945e28a45938a2c8bcb17940c34d51882e2a325d3ccc5174e02d22bec57d0b7d2fee1608bfa9a9f152428d4b1b82422c6c6254d4d8bf22bfe57f8d42814302c40504d4b8b9604626a4c4171291351e08f8c58973700cc4a4441988322e6a620c25f1881350e0908d428bcb17942ec4d4584be33526a1c1a3022d2c365868c4c9a8306942e64427861e06442134b0782f2050230cc30f0c3106d614981230369))) (q (ReplayFast.packedGroup 6 0x13e403e83f5008a1124002805f09320fac1cf89bd1ba2081c074859f0b4e2cfc34985a5025e21522d2c43108662264451875709260f74226854486d30ee4026804503120fd410b83c5077603bc07a836903de07cc11d851486d30fd428c83f508922c4426e8307169a1a943d08b1514bd01f61dc8045009a0e7c1fa807d042e0f141dd80ef01ea021c0cb844904a206dc0ec81d503de13743d387a10dba1e743c987a50eba13fc1b481ff093613ee0908ce289bb26dc13bc137151501f61dc8045009a0fac1cf83f50122075c0cb824f04ae07dc10684dd00fa146428b83b7089209dc3d388551046014454580e90862169c44c849308c215243e781b102be0894404819b049909de02283f5009a02440eb8197041a0ee403e8519076e137413b86930b4e2eac064842989f61ada13bc3f5008a0ee4026809103ae065c106807d0a320edc224851709f2137412b83eb07d22f1c09784290f2e1e74216849b0f461e9413b849288530fac1f48433085e2124428849b0926214c13bc54909e501f626e8429009a0ee402285a504ee01f45a682b111261e843678047137a18fc4e145a589ba10a4026809103ae065c1068045000a16940fa83b701ba1e84438881900b21b3c02389c10d5226b606287508d5326bc18789b08bf3031463645a5808a001402f85a51bb217e231fc51f138117e62d280450772001402f804d0f2e1e9c3ce85bb0bf209ac3ca45f99392147c4e645bb9bba1e5a2d2c3f5008a0ee4224804d0b4a1e5c3ce879504d629ca2d2c3f5008a0ee4224800500be13744de804709f7014436344dd88520ee402283f50e021c841db8449086b37445454429809a02440eb8197041a0ee400283f506fe0c1c1e4851901ba10d41588a5f08521c6438585f909f510a6026837f060e075c0cb820d0772109426e842909f7299c1878a5289bb21e440a8bc109fe359a21ac005009a02440eb8197041a0dfc06e83f50772146421a84dd09f621e4297881489f70fa40eb84f307ea065c10683b906fe1464026830709f6208c0658a5314ba0bec2808887098e228a27dc3e903ae13cc1fa8197041a0ee41bf8519009a0c1c002852f09f6168e063873c89f7297427d882714b2131c28f881705f629a2297c0cb0a5d1376002837f01ba0fd428c87270e1613fc2fc8a5c886b0014026809103ae065c106837f01ba0ee421a84dd0e4a1c9c24d871889bb01341dc820d0a560fd41bf8519060e07dc12b824f008a0fac0658bc10b46169c33b852f0f4e227c43c836714ba140445185530972294c17d8887190220240df8223049a13740b583fb092e2262297c4ff14b914ae41188210936205221ac04d0122075c0cb820d077200141bf80dd07ea146453384290e4e1c2c27f8ab28853001406380cb0e790ee60268219078e0ee42dd819687730ee400283c3009a0c1c1e3804503120e7c24c84ab0a5e14ac21480db1622001402f8b4d03e6297c2d28587086a18fc3864435840e032c4088821102a01441b3843501d116962d287008c7f1c6413587108bf3034437d45a58f3a1e943c98367178210d621a85a28b0f26b409b8a54886b19dc12e8c5f0392048426f44298f422244438884f0e42081c1b3805101d2168c312831304d620e2064c04700921e5a022c0c9008a0f0c1e3852f0949032610a804d167209640eb8435027d011610a804d01920dfc0228d150ad1011610a83e9008a34dc088c2b5027d01160888587009a085425881d9078a024414d80c909320114098818907d60fa41cf83f504a605740b981790bf20ad403e863f0d52009c20880c109ea33c42d28879113210a417782d1053a11ac26388868b4b2eac2d285a70ad61a4c09784f909fe07c43b3881d101e0bbc00d80848d531b545d585a70d2604bc27c84ff03e21b02214c7cf11320fd4236886715e63544034845313fa004c214463f89322e8c30cc7870daa226442080270822006c20089948bf305e424c8143084a2e8c44c86d50f0e21040138411003610044a841118b0e0f14064837f093208541f485f9084a0ad459d813f04a604422fcc3c50b0e1c8c02687190122032424c83e9073e34dc0b981790d5e1c0c177829d0e3a1bfc01382a702261c222c3c17b087e34da064c0c90b0e0f141db87208b0f08542b480f50631032610a849901c2032444983b7063215a61fa85f902850326070804517462eac21285a5028634dc2b5831902e605ec1db86cf0f8a22345da80650ea1011610a839f07ea00f459d8143027e1094129815d04b205cc0bd8197093214bc22183c5076e0444022888d11261b3c3e2820b17620bbc29380c30d2207bc32e866508ee113422885551129011610a803d1676050c212813f04a605cc0bd8259032e126429783f508860f141db8111009a02440fa8131031201145d8878710f21f3c064811310110a761e582fb06ba15a42f840c98f9e1b540028d05014e221c03a80db0eae0bec03289e6808b030c06581ef0d82011406441118e421c9c37f87230b0e2e34348865d179e1c32026c3f5077a0efc088829d007a01340a182150bf3110c1e6c17b027d0a7614e83cc8193032c06486a915dd0a761e083bd084a0a74252c31902850f361e083bf077a0fd400284a50892110c10a817b00b604fa16ec3cd05ba30b22c3c4f909fe07c438544a587820ef44de8319800a) (q (ReplayFast.packedGroup 6 0x6444c94c958d66008c3b886db0eca0014054872f00ee0264033895492e706444b942dd83de07c428880c309f20b743be4b9183ba077c5c5c6950db51bde5d5852783b219d2272c1dd03be139436d85270d2b1acc00c87688a4f07740ef84e50db613bc02283ef05b6149c1b687688a4f13940ee86b303be1b6c34a8a69036e095412c82f305e21e040b88b9109db1db43c086b3000a0fd402e875d088e012c218895289cb1a5453484e509da13bc0e981df036e2eac16d82f30a4e2c5437b8b8b18bf02a43764c21962a1afc3f7816d06da04143c88b91992a2e425c5c09703460d5c3f7880304f210042ce46f7962a02b455d86ed824225ba375c11f1781149e34a82f105b6077c29386ea8d2b07640ef825504b22e2c35686ed05c6149c37586950dba04fc02b808e8d2b077c5c581dd0db6076408286e08a4f077c0ee86db03b21b840e986e30932149c25480928a4f1ab40b681b704aa096437b8205075e041436e8141027e109401e85270d221a542b58bd1010208ac0318b590dbd307e3fb87dd0302204a1c7c797071e21525c5c32917152f06090899a971729a427284ed09de07740ec81d303be2e2a5d5c04507dd26260f389889717024c18f828506a202b455d88f112ce2c545bcc7710ed209ec3bc4b15802e00743614af38ebe2b86082878c95b71d9400e87ee91e30d6455d8a3d11e12aee55d87fd01321d32377c0a9050a09cc37186e90dd61bbc37886ed0db209ac13d809f14612aee04d809d0e7128f65188a3d052625aa478c35911e21da408f896a95571c3438e827b0e292a9e0fe80c5197d29a60ee81df0051245636d81130dbd081e0fe820704062452344c1cf0d11299e0be804506ea076c1f784830255295607f8d7b0a85279e0b785e893a70f5c1ee8888893f127c0e284da93a308dc60f49c9800a07cc11c8dcc938b340c23449c3800a01d24e0c0bd07dd26c60228287068a35aa4d7c48317d51aa60e88689847e06c231fc00500f1184e3fe827b0fdd16ee0d885a7839a024a2d1c045050a167e16483ee8b0709cc155832104e914be0558c21015d13f617483af0102149434585828783227c43c849f0fd10ef600285a310310ed617a840c864f04b40ed8d0e83eb1e043c283fd0ed107ae00d86ac81ef084c0f840f5904e115c3d7404583d607d407a8425008a0f0c07b81431bb21e3a0f5c1f5008a0c9c0f587da864f01140fa87e901ea109421684330fca1e3c0bd81430282086c10784fd076a0c9a0fac04503ea06440228d77151d0c9e0228d2283eb0efc1e3809483d70f140fa40f7800a0f1c02d40f583d603d41938191151d03d60f5804507ea025407a80f7078a0f1c2b484b70892064455341eb808a0fd40f5809501ea03dc1e283c70ad237520f5c045000a0fd41de83bf07820ed43ed870709fa07ac3c7844900be374a27ec7e30e0e1fa400283f50fae146406e852e83d70fd410785bb0a2a08ec0f5447b82f210f6107813e886b0dac217c1c51716127430943b9843a10f41c1c17b02810da6173847a83d707bc06181ea86ab05cc0ab4277841e03720f5c0450fb61fa4105839f09f207ac6428bc70f1e1a4c2b485a7007a039a0fac3bd012901f63c38bb10dfd01363c3842f0f0101161b483b900fa09dc1fa80450cca08341db8515047607bc00280da808b10d413b83b706d201140268a9306aa13fc0fa435586d209dc1db84350b76011438580470d8107d639080470d9d01361dc83690e4e10d402280470da90116002836904ee0edc2dd80dd086a07d41dc804d00fa12c41f4839f008a1c9c43c88231126081c06580e714a613f42cf838305f614042d588871146131c1aa8553012e088407f8756808b01141b48277076e16ec385872109fe2a4a27ec00506d209dc1db85bb01ba2972022c4fd000a0da413b83b70b76037421a807d093201145d184250c7e206439d80c714a118fe00284ff0ea2031402c858689fb10d4104807d09320e7c6b1443584ee0edc1b4807d09320ee402287a709fa10d22dac5b5025d16ee0028cf489fb0ee41b48277076e01f400283f50cca1454106823b064910d6002843519ea1e4a21ac7a10e0213fc0978ce70d2509de1dc8045009a0fd45a6844904ee10d42dd8a8a886b01141b4800500be26da13bc045077200141b4805f04ee1c9c42a8051136d09de27e8277086a0da438883b9000a011402f83f5089218fc40889c3000a079c06c858689fb10d41b48711073e0ee403e8499000a011402f83f50892082427c812f0d26169c27e813701d113f631f89bc886b10cc1dc80451bad0e3e408885909fa2aac09b89c284ef0fd402283b908920da41c78435071e083413b81f1047208ec1dc81f3018601f424c839f040e03942cf85ab0792169445187570f9e32f403286d48b4b10cc5d843c990b21d0c3da8cbd00ca1b1a1c7c20d04ee07c411b823b04a608841dc804d06d20f240f9838f018601f425883f5008a112424c83eb07d20e7c3cb87a70e021e443d4873104162ec41ee842d197e1e8c04b809f092e1e7c270835484ef08341fa8045077211240268369079201f424c83eb09f214441c881ef04a608e413b87a70e021ea4398878d025e1a2459f8c75089a114424987a284ef0ee41fa8045089209dc2d2463f81921b1a2d2c20d077201341b483c9072207bc12982210a22) (ReplayFast.packedGroup 6 0x15ee0758b4a84e3355427a40558af62bc402a827101c23332463c69d0c520cea462c3e90729230e17685ee916f09ec0338a04916709ec51e48af89422ec2421c3d516d10f1e1e3884307560eb446e4843878e23641d9894e878f0ea41d783b111c50efe3878ba310850186255867500c2098c1f783c704ce0efc2558094877f12a41df832a80c30184255c2190955018603088ab808a19d41f748a98fd61f7439b86330f55229e57981050e621ea43cd8633846235da058c0b10d2a3252308c17d0255124616f83d90921178e090895083bf0dec0ef84f48a670b941d48b4489230ea41b286330c220aa2015c02b125e240445b892b11ce22cc00d809912d625bc22dc28b12d110e608f83c38242260a1c5c14d13b9081e08f8121132d0186103825704b2018427b83e91c1e14e2030c0610a522ca4248420780c22ca424a406180c2383c24b82570a6501866758439097212a46d68dd307f2094c0ae825702f605dc21b83c309222f34651844d08b611744558061040e244c48b88cb11fa2494119820303822d82103c4b9071607c410385e2871724dc082890a840f0e2c10345e392660414482438b84521404592869b0bc6229c462810511a1081e48488d7126a251c0e0822918d1018603088db03e20e2c10348a783f6032c0f4438b936e014402588a9020a229a103c4b9040e248448c88ff125208a41ec8c331b45081e25c8207099622bc461838a915f246c47d811312210e2e1e782290a020e2a103c3cf040e08a428088c30717151c1c5869a840f247c45788c9123a0d74174820716dd230e1e785010196231c63988c291570184455890d1272041449348ab915626da21cce1109ea0fa41fc8437092e124412b84230871384612c84971c1f10dc1fc4c73845231cc6d14e0d803a02da21ccc470a6d0f0e1e184390a6d382e2878ca28957076425581968b6b08d42a140e78b6a039a6d3c3731b4d241e1f6835289e30bd41f742b185620aac1f744d987f6136409084f1025a241a4bec97d130604b40908e0985161da2703c267188d164e21085929c0b08ec2aa4bbb82d22eea701c11b004d380605c80a89bff0de41f74dfd884632bc23781771ac137ee19e83ee92bb13841954957846e03624aac95d12aa14144ab4df9806e01626fbc267165137d61c38a869be70fb41694df1865a02ba2d8c0810b6233d204ec1bd013a02ca072c0c701c937be0b483b3177537b611c8c9696bb08345ae4deb85e20fba1a4c349050d028e2c785db014536761bb8d9c8c3b187417e44ef849e095c0aa419389de0c8c0c94de9850e372c1424b5782ea2d5c0944de7839a06c46f2c24f032d375e6eb8114981f303c00f432184e609d417883209bc706945fb4d359a6a024a6f0c25704b2065a6efc1211b85376e18f8c229bb30dd40484dd780d2007a6eac2d307d60e5262fc3d518bd2c561ea8b149af705f40e7825a98d30f3c0fe8d7a97772eec0238c689ba705f42058dac9b9f1524211846a8bd7089c2f548e185da23826bec2df15d135ee2808b409aef0f7403884571af930460ed812883432bfc03882310341187e1708c10858f0b842298aff0c3e0b1a073c3b30416039a669c2410aa532de2218cd3088d196665e8659196d359e11b8c969ac732dc5db89929aa3001c03b4bc7876630e45e34b4586ca09ac5a24d37895213da68fc17107fa2c825b7c04916dd139e27383ee9a2b13ac1f74cf5844e040262fc4bb0a85253625484f283bb09540ee48e180ca058c04148db929a238446c83a111b523861d183a911c125361d683b1074e25325efc099037a02d224fc367093d0b8e171806717bd308617d83cb19c12f7e1ed8b9e8b4303141eb85a0975f077c1bd80c0852b32c430482949723084468f4b6586f6077c2794b158982150a173c2e708ed2ba61e98bde94ff131c5ed49af87ae027c65f499385de373a18aca7f026e26d215dc2f107de0aec15b8315088a10841ca497386ea0fba15dc2f10575112e14d843304d6112c5a689c68a4f2ebc29144e585e22d920eec2570251074e4ba86e30faa2aec4b9416d83b2074c0b687d503be1b8c4c98045036e095412c867507de0b6c610416d82da264c272804503ba07640e981df0a4e0fbc17982f1172200a4208827303d601140d180930dda0cac1a680ac92eb068c0d28974922b05bc0b387a28def1ee4431845110d51ba60c080f48cc32454371416d82da1bda2c2c1f9040a208a0e3c46102ad068632c810282db1ba40ef81d903ba00a40e386e10fb20db43ee81d30faa0fb416d899309ca06dc12c82510d7a26bc0b68b5902ae018c22684e9010613c42c085850b1212e459f85970cc202d457481a10fca2c9423087ea935f044c3d546e983be07ac4c944e9890610420f5cb1503d61ba20e3c99309ca09444d78cf509d2155c68a8113038d26be272899319ea0fb427284e9135d071e4c981d303be096412881c718be1f4c67381569a47200c61b86be9a2b074c0e3880c9a1f0fd4241846c98bf20340d18c5e838f13944c981c719eb04844cc41c789ca264c0e9825904a2339c0ab899f038e1ee408987f6838f264c272804503a6077c12a8457089e1b7c3d687c9045e122435c87b10a720db43e78205038d339e1fa848308d12e461f682f3082213c24cfc191133d264e0ee8b9103b21d8c27281df0046)))) (q (q (ReplayFast.packedGroup 6 0x10841fc81ef055e131c3a642af818614a421284990b26035c2f7429d8a4e05e40b985290962138c210844304e23634212849909f20cb415783910a2213241fc8045050e0fbc16d82f1004e0a74188887910ce1f3c36a889311320d741e983a10c910c463a4835d0756196c34786910c4a197418882fb111a20e45e7877c853b0014061832d07ae036c057808707d61ad414e822d01fe16b43458b8d0cb621c214ec8010ff60e8414e46b5865a2aec04f86e287d721044338809013e22ca1c8c5270a5212c4061817902e605742718271084212e42218425093213e42c9839101ae0fbc6f582db07d634141fc80970bde187e2fa8bb110ce228c31987ce8beb1cac38186330e2917be3ab8bb10df50fae1f5835d0bde187c2fa86b5045e2c5434d869f0d16185c32d88f311d223d4456806908ae2ba230fc35d07ae027c1cf893d120624fc4968943116a251413d845700ca100430f45ef86ba17bc35a83d7073e24fc496863312891ad647588ba8bdf17bc2fa822f162a0f541ae869b0d3a1a2c314833b0cb623cc13d88f48cb70eac29045f591f22ec446045ef86ba0f5c116839f01fe22fc2d583ad0af10fae1f583d70bde027c11680ff0b661a8458a890f022624c22f7c8d3176225021f5c8bd176223da1cfc3ab0bdd0abe32d852684e3363429382150a5212c40ec826704e20e7c1f582af065a17d432dc25301a50fa61f483ed056d17d60ec825b16ba08ec2c984d509ea0fa41cb43eb8842146428b839707d20fac1db84f5088615241dfc17b09290abe1cf85291b1a12c4293827104ce099410a8425093213e40f78b3104a608ec09f803d077e2d1c157809111de13540ef43bf84ce099438286b506e60d4c0548087077e17d443d88a50cb6215a2facba30e361bf4389439f8a52363425881d90a4e099c1328215084a126427c8d9709d617d421f817b0816096c1cf823b16ba08e436283510d691b1636287058e961d643a287410dfb0d9413588ce8d8b1b143d9876b02261fc2362c3d70d8a21ec29988568d8b0d7c1eb86bb0f6e1dbc08987f48d770b941d785ef8bde1a2c29046b58e9e213443788371116196e1ee8532873f363429382150bea05ec29484b103b204fc01e825b0442122423e843f09d6365c13382650842109424c84f90a32145c5fa8cb506a21c7c1cf83bb077e196c3a7884d10de217c1ed85328cb70efc1af870f17462094405875903fa03144d7463d86be230a2fac4110a4e14a42108443096213ac6c683c5856a2cea138c529096236340ec8527042a1084394844304e217d413180070c7a04f415b8391078a036a31ec00704a608ec09f805701b117d613184210a52145c2c981ed076e04f415b42718a5210842588d8d03b2149c10a87290886030c212849907da0bc415782710a2e164c23481ed01ae2cec60980910822009c5d784f50f122ec404b84b90e5a1bf438286330e2d09c62108443055e0bc41f682db07d6099c10a81d9084a336c13885f51826096c208802708da057427a84c90f121ad431e87f90f76044c3b9463d89f218f428886c50cb61f0c3df86bb0f8d1b1643a8883111e1aee1d5829c8cb7114c23b82070cb61dfc3458b8c8d6b20dc419882f0f661b1441e83d306ba1aea31ec63d0ef61e0c3bb87610d6a0d7c1e986bb8756192622986488c7b081c3e887c30f7e1aec3e5835f07a60eac200863c8fa3114c40f880510ea220c0ff822503760eac5e88cd68f13226c43487d10f12114c103427183b2152c1384729884214a40bd868d04b6146428b854d0a960e4438f83ed091213d238fcd1509291c3e38d87290e3e1c3c38b83ab0a420f4c16f8c388a4f14a42588b3d0842111417a852704ca099c47788dd11c523ee11b81ae91bb0bd405780ab06f623ec46e859291f708fc2648c2908fa155a477c37311ba164c263835091db0dcc1a948e3967a1084294844505ea12c44718d9708fa13ac46e8d7291c714a42588d8d03b223b401388e291db108429486110889238e293826704c62cf42108529088a0bd42588baf11c60edc15b857b072d238e2938b3d084214a422282f5096236340ec859319a2083411d825b012212045d280eb11c5239619981ab0ff9237e55d80b111ab07ac4b348cf87560c4c5c28520917f237c47288bf119e23541178d768a4f2cf44778593076e14a421085170a4e0be422282f511da12c2477cb3d084214a422282f5096236340ec88fb076e23ba47dcb3d084214a422282f503b23344106823b04b612046b984e311cd149e59e84210a52111417a84b11b1a07641fc80450a4e164c668823b041a096c24083ef09c635ca293c42107f20114293832d060a2cf4294844505ea12c447d851711db23f447648ff866a29f247ec0d707de0dec04848fb88422cf4294844505ea12c46c681d911df0fbc27584e311de1534240819504b523be6c9849491db0edc1cb48eb91da23ac47783d305be2f1a293cb3d084214a422282f50a4e0d6c473c3ef008a0fe246ec3b707dd149e59e84210a52111417a84b1093213e446e83b707de0dcc29348e39b4a125246ecd8d032a108429484450962076424c84f90b26334411d825b0902155c263852787f221b4443879f04120eac29348db803a2366090898c8adb33141b7856c91af132465048d185ea302a465c03700e923260ba823d02ad) (q (ReplayFast.packedGroup 6 0xaa4688428987ea133c0b685170a2a135411b8527089206bc055837b012e12e40028289051e0a841c98be903de0a1c12b820d0422017c62984f7063a364409485a502ae001403a851305b20aa41e345a589061862289c75f15c21eaa154c2a900ca01a43a343c79432269c15289fc85531ac436b863310590a8626783f50a2e135411b816d035e14542938289051e1124055837b000a0aa415084991aea0f1c0f782570c32125c17980771bf90a860b683f50a2e14541bd804509ee144c15082570c32120c1f74513808a0ac6139832a855309cc26783f50a2e135411b816d0a2a149c144828f0552126415881ef078f030c06b87951082169438642b187ea1124002821100be1e54420870d00a210cc4ec42a9899e0fd428b84d5046e05b40d7851501560dec022832b054208341088094854305b40cb8664851f0fd42be4289899e13540b683f50a2e08dc0d780970a2a12e427c82b1054212646ba828f05121d0c4e9860e851312641fa85270892001415481ef0186035c02f84910512144c1e2c7310eae321437d42a989320fd4224800504ae0844095805f09220a242898d91040e1cba150c2b1050e09cc1fa84cf02da145c28a84d5046e149c22481af01560dec04b84b9008a001427c84f705420cac1c98be91b22022404581ef00be095c0fb815702520f1420882f31152267c53a828d15ae0a944da42a1899e13540b683f50a2e08dc0d780ab06f613dc15882730a2a12e427c83050cb61044464868f16be0f1c53a82a110a20bac15442a184d60a8443e82330f791a3e12b8de10ccb07bc06b80948cb70114242848f07dd1216022868d072d0ac613983f5099e05b428b851509aa08dc2938449035e02ac1bd84b9008a001427c865b05621384242825b16be2d7430c81f700be2dec2418289078a2fa4172826b09220cac3a48b6710f9196e13984cf02da0fd428b851509aa08dc0d780ab06f60a3c27b848516ba18642418be916be0dec022864986560252312c36506be21b230cc0451b9e32bc0aa8593859a0fba242c485082205d46e7428f899e05b41fa85170a2a135411b8527035e02ac04b84b91aea0a3a293c0d3041e035c2b4813d09490a3e24c828704e60fd428b84f9167a149c4e9860f0b260d7c443879f08662adc1478ac08c1f216442a823518ea1a6c350868b0b6604bc07f8711018617be10881ee8b27144c1d483af0922022443c45278e621d5c3a6875b0e8610cc1af83d50d750ac626784d502da0fd428b8237035e02ac1bd84f709320a1c25c800509f20ac412d812b16be2d740fb820f167a017c1e284910512144c39886fb0eae0c5402884330516275a289c2e513a62d9c3d488a308661aea144c28705120d7c18a879e89230ebc1d88726878b1d0c42c876d0fb61e5c4e982350382059c5a042b1899e13540b683f50a2e08dc0d780ab06f613dc24c8515008a001427c825703de030c06b83ef05b6121c2218dcf094a05d402e82b10d8e1db400d827085630ef430c85ef1762274c357871d075e0ac429043bd854a26da188c01b0d6d0aa6424874306222162065c3bd019626b2150c2e504d621b4365874910e621f41af83d70b6a210c34f82a10cba32ea138c8550f2e37bc38841d987622eea088c11f11b100ae24c84f9084a14a46c6842109620764293821504e2044421f817b04b608841f5862504762d741e282f307f204fc5a68045007a1c7c1f7844d08fa0dec1b984e319fe04ac014828700561fbc37587688057144c248869b05521dd401581130ff5144e3c5880d03d62f02248c54518ea0f543a642a98d16183c32d82a910a90f160888d8d0a4e05ec29484b103b209c410a825b0c4a2d7429484211b1a149c10a84b103b204440bd825b078a144c1388625047610fc212812b09220fe2289cd8d0a4e085429484b103b204440bd825b04e2189411d8593087e10942058513092304fc3b687710eea1da43c5803d0921189621085290a2e152c2a6861f09d61224473461f892a0fb427a43eb848208e428b43c5823614a42588d8d0a4e0854088843f078a00142b48285004e016c04381eb01520fac1b983570a52365c1e143eb8152046c01388df0ddd0f161388b32822314a425881111b1a149c1f584eb0a5210841e2844287d7104408842c784f60b1a1f4c23703610e7e090895e85631a2c31e41118a5204446c684b103be076427a84210886149c19483e900ae0242157c1eb0dd90a7606b8b46822314a421084431b1a149c10a84b109c6044429484b109c6108422182b10a4e05cc6e78179027614a425884e30842110c1388d8d084a126427c829d0a32145c3328deb098e132415b8b5b07f20a0c16d80c3000a01e401382af073e22043e0883510ba1b343bc8453080201a450a439f873e02b4043807d07d62ec443c88670f9e1b5444c835d075a0f4c32443eb8e462aac38687030e2a114c2008ad4873f2ebc36c873f0e8e2aec45942af800a189406c80af07ae021c1f586b5055e216c4598830855f0d741cf429d8a4e05cc6e781790276094c29484b109c612e4210844304e2363410a842509320a7415783f9008a07bc15b80c318460bc4142862509960d4c66d80970152021c30f4625800a01d444087c1106a2174366877908a610041c8c06514290c461b28b66855f0a74293825304e2363410a85290962) (ReplayFast.packedGroup 6 0x2ac12782530e6a2d941bd8529074205043a38297114e1cba030c00509f212e426a84cf02da0a24255807f00c21d343ad83d503ba1d241ae83890a1e1cf411485430d4219d41d0c0451bd60fbc3a182db075218ea1c4c35d0eb60f541fa84f90a361d44109823703de0e8417d81af01860e2404b8cdf0c5d0776030875b0e9a0f5403f8289099e05b426a84b9000a0fd40ee851b042608dc0f781af01b60f9604480aa83bb0ddc2558737008a001427c850f1bd61cf41f78743045207e417985430ea61ac434d86a302e22c8c5e88bbd03861bec04486d880c301fc14484cf02da135425c804507ee13e4030823d035e025c055837b090a07741f283ef05e616d443e8b5b018610ca2dac0ab06f605b469b84111b222d4a1f2c4b909aa133c0b6828900c208f40d780ab06f612140ee8097000a0fd427c851b042607bc06180db08660f92242c04505b60fba0eec4d5099e05b4030823d035e025c14484b907ea13e40ee851b042607bc0618433111222541ae83a1184107761858305099e13540b68061047a06bc055837b012e274c03f82890972011427c850f1bd60e5c0618433090a222441383a906ba089c628406180fe133c144816d09aa0114030824f0a5a06bc055837b18fa0fbc179841101720772175c35d0c4a20d2030c07f000a0a1c267828900c201d41754589895622aa030c0451b9e0bcc03084e108fa14e21f2c08910f90bae16c807e858f09cc42c884510fa0a86135811080ff133c14484ab02da135425c804507ea13e403f851b042608dc0f781af0186025c055837b07de0b1c15088a913a610cc3e9823101fe16ac175878b07ca0ee445343e583821f4c118818d0bdd0bae11b825b02ba359c3d482010c310a8611b825b0ea21d343ad87470e6e0f2c39a82a104661cbc6b38d7b0e621d4c358820103162d0a163c0051ab201dc657815885431d1c3ad82db02ba1cd411985430d3e15ac3588069023e020a03fc4cf051212ac26a84b9000a13e428782a10442093c12981ad047a01ec03f873d0e9a1d6c3a387370e6a0f542a184570d3e197414b872f02c231ca14bc16d02560fec2058aff0ea501fe1fa846f02da274c03f8129025600541fd840b05520b1c2da869d0d3e182432e82970f7220b443182eb19f50a5e23a87c10f620d7c16f8296858f274c444886b0fa6211444e8071058d01fe4e983f508de12ac1f28889104e21ac3f5878b0fa607e40e0816100e2368c12685ab0b1233d408180c3018a026c39586f919b22ebc01e801500fe1b5a1f2c5b5167e0f9423a85f48c33062c2f445f58f561d7c32d816f02ce1f241dc878c88eb01c422b89f487cb204c3ee87710f7205846d142a18512143c26784ab02da135425c84f9035e025c15083e513a611d430c82350b6a1a8459f85b30206018c6fe81590bea22a410f825b02ba196c31988131b461dc232dc7af1b461d7a30cc4b9104e1fac395878b044e07e410f81c10bde0ee46ac88a68bdf21ac657889d13ce16ac081806300e205643e9447587ca0a24267816d09aa001427c847510d61cac10f825b1af605d465782a90fa601ec293c07113e911d64e984d502da06bc04b84b9008a08d42da869f0d4219742d9810300c62d8c2fa821f04b635ec6c8815d055204b41fd84e10a72109423a86d100ce218a1f2c4cf051212ac0b684d50972001427c873d0e9a1d6c37d87470e6e08a41ea821f0a86096c59f83e50e5e35ec0ba8caf00f60aa439a86b100d227d21f2c15d0452368a150c4d5099e05b40d780970512143c25c84f905410f8e1f28cbe85430a84444875b104e21ac42283d7044e031413d835f01fe0cec31485ae85430a842f783e3101e149c39f45ef8e9a205c293c0c508650f8e002835f07c61cf43a3822904f6231c2a143e386be10cc2da80c50d3a204c314827b06750a26267816d09aa12e402283f509f2145c28a8237035e025c055837b051237ac29383df054217bc1f18841110e1d5c433835f04f6231c2da45ef8df61c741508aab0e1a16d41af88c687bf035c2f742a187be0a821f1c527008a0fd426784d502da145c11b81af01560dec1448deb097213e41d9861905430f8c1ea83d9054220d230cc4cf07ea145c26a823702da06bc055837b051201146f583b30416149c04b84b909f2183c21982350b6a1a6c350868b0b66149408180631bfa030c0f780d304ae018c2128d6117ca305c31980650d91183e3a68747078a1cfa293c04507ea145426784d502da145c11b81af01560dec1448deb012e12e4444875b114621ac1eb852703de084439583b3108a0f161af827b05be0f12293c0451bd621ac06b83ef0e56211416d83b306be09ec1e2cd830af10a2626a84cf02da0fd428b8237035e025c28a84b909f2149c144825703de030c06b8485078a10cc3d4872b190a228a242c74310b210ce4e9823514a90a261fa84cf02da145c28a828909090f1e218843311310a3e3c087a3020a1f92144c4d507ea145c11b8289089a055c5ae84cf02da2d7c28a8527035e02ac1bd84f917d20a3c62984f685531bdc61d845708a62272150c85d0e8e0f1c435428f812e05b425c84e11b2204a414382db000a113403a82d911520a842488513051e0aa422b885d0e8e0f1e1af8b6685531e2c08287a885431d0c42c87b50c66211a147c44d000a01d416c88a90a26))) (q (ReplayFast.packedGroup 6 0x9409687650f0a12fc516440582ea01dc0aa43258212008c0e380af023600a4163c11f0dd9071e35a8abb0db104260118061021209640db816d039e074405581b3097215242098495038e00a421c42978e6a026c36f41c78e5e1b6c04d86db0f0a07d42b6410980c208fc02281c7035d008e02280230212071e68583ee8213018401180af047e02ac0e881b1099222142a48109038e0a7c209829702510a7e09684390ef10a5e12b87c10e9a00141fa8d7b02f204b444086cd00ea1e7c1da80651096111c02e8431009626920e3c2db033200140a381591192055c03180770ef2057436688350582252c2c541099b22008a03fc1c702ad008e03080230212152c0d787fd034601fa0e3c175004d01fe084802300c2152c0d784d30ffa01fc40b874d09f206043f084ab110e0a5c062871d0336071a14bc109004601842a581af09a601fc40b87fd03021f8425588870e9a001427c8a1d033603640e3c217032e096c046849902ba21b41d585ea821306cc3fe8109035306945164109836604220a4c217172a065a011c74d00fe205c113806104a209640db816d110a052437881a90fc207340ea87fd1576134c3bc81c7052e07ec0ff879f110e0ee4011840f0dd5071e0b0816f0f82071c440429786de2ea20d4c1490de205b4442825904a21d3403f8817044e01840fc81a90366073c25c85490ef2055c3e0816116e6100c41a41a980fe205c0c087fc829301fc40b81d103ae1ff40c087e0819b00141068087064901fe03f80610476144443f850b110e0e9427c80cd029222140d187fd1a0a06bc0e78b5d036e07443bc87e10de208141b784fa829305b40d78108819b01fc030850b110e0334084c1a30ff9041e093848f082103360d98d0509922d74442849d0fc101fe3a680610476144443f80cd07a2142c44383a50612078c00284f91446287406d8107093201fa083c8870d5628ac08387fd036613245cb41079456066411681a501fe28b46a985ad09a6138434584d7144a14840908473199218d420240cd8186031c0f782110e3901fe0c88af70fc2177431c8b0b02da0bf424d888480c301fc0668889046a0a7c4e9806107ea06943fe81b3015607441f485170212041c3f0410983a20fa440b81b3012e379c04384af0e3a21b41d68aa6820f0184066829f034a1ff40d980ab03a206c4129824f07ea0fa428b852f0f8201fc444823513a613e4084819107720504440846b0a52114455640cd853e01fc4e9806107ea13e40d285ef036614bc05581d107d206c428b851b0442093c12985f502922d94255852902820b1c06687ab08aa2bca066c09702121a9c3eb878f03f606a406681830bb636440948763020e157a084c097052e06343c986a503520334084875d08ab3644094410982c231cc084845512910a5e0c5820102be0a5c2f4814d1b310b1e3d487eb1b2204a4082878a829302ac143809713a601143178625010e150c0fc81a9018633646c88089007a04a425a8539084a18cc0a4848502be04e42e78b3f0b56040c659814d18ea1b5a0a4c6330772015c20781490b661a8425d82c70f1512ee25d854508a2225a319c7d309761f320a4c103196605340a482970dad06a607f81a903d11896317800501b21894062872b09761c92317c82709762082312ca4f065e294a2facc530be9188e6d085e88beb01842f781b30a5e0a7c31184bb0fa602ac0e883e9104e0c141fa85171b6625340d88253044201fc27c8de71b22150c094808903f21e2c2fa872a8c47018418285ef036602ac0e883f507d2145c6d9894d0362094c110852f053e01fc27c88210f9a314c6f38d910a8604a404481f90f0a1c942fac1611b4603146d045ef853e0184057843307ee05b42fa837709e60a1c30c8c530bdd18661978333143d17d618285ef065e0ccc1438a1e8bdf288c19a828714f916d619988fe8a871fac25d87e6890b1ea425d87a4886712ec25f880c87ef228426088068743075431c438981121c22189c2611b5e0fc215fc08901b50a7e0308a90852f062c0c68b40851308e427781ee80ff01843ad807f0e9a06cc39c80e9898202760d18a2c80ff01fc3a4875b0e9a0f5403083f509f2025c29780af01561cd40cc81d106f208cc1f485170a3625341bf875509760d8462f869d0cee18a419c82ff0c42177c0c181c50322136a03fc75b0e9a01841fa830b060a027403f851b0ea20bec07481b317ae0fa2074c74d015e1ce426081a3148902763ad874d00c20fd427c85170eae03a40b683e9015e1ce411784c1162a1a6c34e868b0b2e027424c84a10c721cda04ec3e90e721d5c1ae830b051212dc09786fb010e027436c40e98eae0c2c3a684b10eaa126c25d80e90512274405742898366292c0eec1a30e7103a605586d903662aec525407f8e9a0d743ad83d500c2001427c850f0e7a08a403f87550976317c34d869d0d422c8c31186770b2e127c39b80e901561b640d98abb039602ca074c219008a075c04381970df6126429481fd075a18ec074831305b600f414f8269057e1d0a03fc75b0e9a01840b684ab0e6e01fc2608739036606c4055824f04a62d9429481410e6202e40b68129020a1cba03fc4ab0e6e0014287873d00fe060439c407f89f21d6c3a683d5000a143c39e82290a861a7c32e86a109561cdc0b6835d00c206cc0d880970a5e) (q (ReplayFast.packedGroup 6 0xac419b817502ad0cde4e182d885670ebc2168c390a490ac625789c305621d1c3dc83630d910ac625789c313be01a6159873500d21ac2123c109050e03340708061099201fc123802705610ace03880670d710ac65d78411055e1b6c359876901620064178896f12d609cc22d424785e609145d781a111aa02c605886da834305b40d0424582da009c5e1861080ff018407084c90a92152c0b680cd050e008c0e38baf002a01fc4e1802701fe0686205861081ff03fc39a873f0d621d4c16c874708a609ec0348a0281ff027c3d688030fde1afc03288e10b02185407f82d90fed03fe2298d7c81c30334011806101fe03842a584d3035e073c0e884130052068404d84390e5d0686014841308721b6a070c0e101fe03340d48109050e008c0d981dd013e1fbc35f81a105e622dc3fb41a18fde201c206880307fa2a8a070c0cd035201844e1824101c2323454840ff819a0424030800501fe270c12080e1059a01da07fc0cd0352018407f824102b20554646846702ea27842098a4702421cbc3b880670d6503fe06681a9145a0334030854b0a92134c0d781cf03a2104c01482c70ebe0e2c51440e18aae055c68284d2819b06a4084828705b6008c03083f509f2025c05780ab047e07440d885490992038418481a10a3203fc06682450ea222443f183d706c2320c0e2849d0cfa2eb431d872107560224438424585b60e94122835d074a0f2c1f385f1184216a433b824719061f7c044870704160392123c3a510ee1f9c102808901ca1c92122c7550e6e0d841028c83093a0aca0d0c3f5000a08fc16d804509f2142c06f833703420bcc16c840d06ba018c03a88c906aa055c03f805d088e095c29c8da9093209141e582b1048e1d0c39f86b10e621cbc02583818036178a158c3a707461c42123c5f1173e19dc123822709b62082122c7511032213c3d085a10e41068619b800501be0b6c257807b03420ee402e82450ea2218441c86cf109e1e8413d80670096268a122c00500f609141cb835d0561068616d800500f6091406f835d0702068415883978e861cfc3a383a307890ac61588813108e034411383a318a10ac615887af0f6a03446164381800a01ec44887550f9a0ac4432433785b60bc417a83b5095e0cdc1aec36106be20fa19bc00500f6091406f835d11221d5419b886486bb001403d824501be06841ae873f0e8e1d4c358873507fa09ec0348a0086bb0cdc40986c90f72218c41680d100ca0ff44f4433785621ebc35c80d100ce2792158c23100e22e7c4f28381140d06863a888611072223422487c481ff0fb416d83f50a32224c44f80cd07960d8425980ff05e20bd4257848481ff011442a83a318420ac443c40e180c202bc11f80ab03a206c42648549012e06a40848023008a001427c85090a220cdc1f181a101fe038406c839683430d7416d82f105ea12bc1228485097e12ec0d08877093e219225fc7490756183a0d0c4bb034221cc24f8862897720c43d8882d0d860eac11882e283430ff40d087bd0f72127e1d583c4834308c40d0885b0d920eac0328b9e890b1d5c44f884110ce22643e7844987fa068207fc35d015e02ac0e882db01fe1d5c43c8727113e21541eb83a9029217c43f48677093d03fe1ae80af015607441f280ff07ae09143aa86fb0e860bcc0a487530e7e1cdc21683fd085d03fe05780ab03a2025c16d804501fe030c1cb40ff896200141fa80ff02922ce406c844900be161c380435d86c20d7443b424587ae0f4c3a340ff87ca0f9c2f8863b0ade19dc34980ff0eaa320c39b40ff81fe0914113852b0a450f961d583af10910f8e0228005072e0ce604480d8866f01842888509015e08fc05581d1036213242a480970352042401182f9190e0cdc1f183e50df61c9c1eb87250672189c3398c8301161c1a1f1c36101121c9219bc097050e0b6c19b81fd090a0f5c062822701fe16bc31483e30671121616d87550eae0d841d98ce107a61d1c17882f305b21d0c3a9873f0d62018c21683fd009230da19bc73b1042208c1eb8361076633820d4c061097206a405786a9015506a625c8287004601840d981a905f2306418483050a220cdc0e383350112069c39c87ed0e12031452743378972069419b445587ea0bc41798442866f06cc00287390fda0cdc3fb8c2b0f5a1afc03a836380ca277219bc739044e0cdc17d89dc866f1ce41eb806302061fbc2d7835f04f618a419b41a9897206cc14380230352186451142fb80ce1afa0d4c28706c6008a084c02300c2042405781a9050e2eac6d9832505f60d8e47288fe85f736cc0d287ef06f209d41bd82fb147628d414680bf12d90bee3fd832f05f628c4400830f0a1212c451f432586f6134c1438a2d150636cc1988a9a83530a1c1b183250212115401181c7015e06a21b1c1090dc6121440381cb00460d8c39c83d70fde0c94209840d02fa046c030845507f6071c25d87f71856117c3d6855705ae08c412880630252040c00a8cf30b5d12ee0e5827b05be2ecc0c88c59001a1672257c005095d12161928045090a0fba257c07702b112160b6847386ee13ac69a4455808a139c269432580460424022832502da11541f784e31b3a34d222ac16d038e02bc6db84f5050e0ddc13a8025025a0b1c3b286db0ed225d40d288f1051a28da192c0230212071c05784d3064a) (ReplayFast.packedGroup 6 0xbc403b8cfd08da10b40b685eb0a2e13ec15480d3004e1044061820709ee1e1c37f849901cd10b617883f508da0ed410a83c782f20acc09542b580c2080c202804507de0b6c01e8023000a13e402d821b0282057412c817902e60f1c20785eb02920ad2207c3f50a2a0f7c28b42b5856e001403a840f096610d4229842d056a214c3ed83ff095910b63a988970da21f9444c8231039202041028cdc856b12cc15a87e90fce10b41ff8a12856b12b41ff86d3056a227a256c191142d114e3d587c90f9e1ae415a87b4886b0e440a687ab0f921f3c3da87cd0f6203fc1d7842d08690f1e00280610406016c10d814102e601d40bc825902ba101402283ef007a008c1fa84f9035211b46e782c9004e06c46458357029202a404482b705421444089874300ca1ed215bc72f0d661d7c3c3876d0f021d8c03282b5840a10b427e420387ea0ad42214061808a00141fa8143040610fc2208061056e0fbc22a807708da0fac67e42b78286008c1b88375005601a40488de1173901a6633802280c301841018023008a0adc178806880c3050c101844107ea11ec59d80610a310ade002807702b2080c0a18441087e008c1fa8411042a05b41b984f709ea00ac26384ad00c2145210ac21507210a761a183ee842b009c207800500ea1a54288875f0f02114c3b8406997ba0ada030c0230286080c0308215173a094c2ab84cd0bd600140b9807502f210fc14e82bd0722009c207800500ea307c1e3806908a61d7c288c0ff0d1d08560a1820308820fd428a829d0a2d01860118215011e080c0a184410d4a009c153843f0822011400284f907de115403b81590d1610f412980d30186036c28886750552081c03046a58286080c220843f00460fd40ed847b02f2145c09f812b049e17ac206421580460dc404a420384060ee40bd8569087a2e7410a868b87ea146400280d90d16008a351c0690e8e1b2403287b88407050c1fa8443043a04fc12c84f300460114101852d87de32a423bc3751a69080e0a184f307ea110c10e813f1bc205e40ae8253196e001403a8425008a0b6c1f6852d01a603e401380490d321a7c10186b10d721b4435e8227029a11da101c4250d46089c03287030f561f2410181c1116210043d846a380461cdc0478181054e1ce223bc1c103f22c7c23b469f8e761b0403287ae8d33047c4ac40498e5e1acc3af876d0f021d8c3b386ff00ca07e406283b1009231aa34ac069029a1ee2345cc6f012914b61f6814309e60fd4221821d027e37840bc8259196e1a2c29686908d27047c4b04691800a01d4013841109ee0e4461e80ff0d1e05343d587b10d72006c4cc468f823e257a1c8c411004e081c208800500ea1cbc359875f03ea0e42345c0050a16142406f467b8c5e024a33ac4d107ea11bc20682a9025a081c3c587650f0a07d425e8aa28ccb06444ed465b804e030231fc6bd186e1f92319c4c706ad18be6528d128c5306944d44627800a0ee421d805c8c4b10341594619881a12fc17b460f82da0dcc6dd84f68c1b064469745f5804601141fa852900562cf4222837109e117c60d181a5174d100e40384030fdd17be0b281710d7117ae26385568bc7001402c82b88b9f0b2c14245ad9a2e0fba2d4c0250b4304a4096817d081916761bb85448b171fdc3d68457101914b61fa852d08d515be1bd832708260c943fe86eb0ef115b605f83268a8b138c69a4543804a04a2296c3f5077205ec34685168a5706940d189aa8a4b0ddc04841eb83d62e2a214c4290ed9148e0d287d48a43095c0ab44fb87ea325c0bc8517043a096a202c24f1ad1014620280510f2d13ce1fa8d9489db12ac04744db843e023a25fc025025a127c242c027090a1b6a25dc845107611443d844338f521e8c228878c87ef10cc1fb8884886710cc44484bd0ff903fe25d80ff112d12ee1ff84031075127e0f583c2890b0bc434a84ec88b70ffc33d4449871601444de44298f0210c43ae4051880a0144380440b8f221e4c0c0878e880b10140238428880b1abc025871087c71afc0c086c0878f200c40e81810fc90f163b2876719f21d8a150cb4d0d8e1b0c15086ca82270a6c1398411004e0f143f781130f610f161fa829b088604441e283c70f92044c40143c7880210b4569828d13290f1640481130f9d0e0608d8027082203241c5860d07021b1a1c5c3c70715032608f895280a3032402886b684e309c4363435d8d6e006436e420b810a05c40b187c880c305b420886ff0f0e13dc105849900c10cde00282f305ea09cc1fa82871a7205ec246817d091e0d74013833707661e541b1857c8767006c4be8110866f1de43ae8771066e1da21d2c17702ad0e5e3b88d7d0ed10e2e3d1842d0f4d0d8e02589b686bb1b3435b86c90d860cde13d83148567076c158c025025909161ff8b20835305e4274412f81ce04bc06486910d321b42084c48307da2faa07fc401107d038600a8d62819b0b3431f407f89061032030c12f07662332011c061004604241f6828703520334070816d00fe06cc27a84f3145a071c5d78015048a104409380ff04820656615824681ff0b6c00283f509f2270c07f854d1a1e096c17881f70a5a065422184b70112016c0a182b10d621d5c37d8def0e610ac61eb809f10061fbc3f9880906be0aca123c005080901fe066828700c2152c2a4807f048e))))) (q (q (q (ReplayFast.packedGroup 6 0x40a156c12702fe008c12781af014e136c093824f004606bc053829582fe0766207808e82ff008c1fa8de1039a379c5ae8197099a086428b412780ae0014173805d02fe049c6f083b902ae32946f241278046015c15a82e7024e05fc0228273000a0fd4047809506ea0cac1f7830318e20bcc22381d90a32146c29c82410a41076611c852103dd031e39b878f0e0e1f8c063858682ff049c022802305ce015c0bf801501420b6c4e18051137e09e43c687030d7207643da4279829a26820bfc12705ce008c15a804500ae09e414a808107de0bcc0bf4295808a0a541798ccf07de0dcc20942958822183c07f8051137509e6093827918222cdc0944279800a0b9c0938057008a008c13983f504a6095c12c817d1bc21684223837314fe14e428b81ef18e21922093c2e7008a008c15a8057000a0fd41688127025a090c03a82790b4204a453f81a104a6095c20784470a7109e60b6840d05e60b52121c175025209440ab412785a20b9c15a8057004601141fa836905e6111c156812704860ebc0ab424380460b4402282b500ae0b9c1b4802503b60bcc156840d14fe0b7400a800500ea022416c82790486001403a83f505e6111c14a89bf13ea0efc1e3c13715490efe39880650d6d0a561798433052a064435e83630fb50ab6168804500460ad41fa805705ce0da401281db05e6111c1f682db002a13dc095825304ae05d429c89c30172022420782d90aae09e425c82ad077e0f1c0a682951a9a27721e3c7b10f9a0ff43e443c58f1a1ae402587b4877f2ab46a68a28855b27c415687ad0f621ef43e68365037e182a1b4c3ef05df0dd401242d1804e008c15a804506d20b441b984f707de0bcc20842d188260b441dc82e7056a015c17743b985ce0ad402b804507ea193c0ab8447075f093c29c83ea85a3011401182b508260b9c139805707ea094c12b82ef02b2193c2238539081e30ac16885cf097e02241d2838105420ecc414804b0f290e963b4875d0eea1acc3b687870096112a168c3ef06860b421c8c3ef07070dc423b436985ce0ad402b825104b205b40ab82ef8826001403a82d505e6186407f839105ba27c40a68512827703fc09d42e780460ad402282f107de0dd41b88d35000a094412c8cc705790ad625782b485bb085c29e42b58d46001403d89ec855b0534550420b800a017c03d86a300a22682101c00500f6017c35180510c5107d635189f483531ce43fb80710f5905ee0228972827b0dcc1f740a187de02061b88dd880c304b45bb816d0819015e011805707da0dc41b98375004a0284030867b000a051c03a812d077e0e4407f814d13e1018600280a1028e01d4011805706ea00941b98081082607ac4c180ff00c2042e351895880c3008c02b837306ea0094040841306e20fb4030800507ea0ee40bd849708be12c421f85150a2e016c1ef82511a69028601180a100ad03fe07f81f481430dd401283ed17ba0dcc1ad810b0102028420981eb058225ec142897c821700940858179025a2ddc5a483fb081a09441dc88d109260e943e784250f6a1eac3e683af085d042e012841303d6260c4bd812112fa07d40bd8c0481430dd401283730102104c0f5898308721dc43af846303e902061b9812d16ee369c20682550705015e0988023065a011400280570a3a0ee410e80810142034c09e814702e633f40a0841f0a520b042d18411081a046c26b882b02162a0209ec04507ea11b46e783ef17d60bc40d484f302810286050802300ae0ee404080450406103410e841102f205042948bf102da018409e822116ee005421283ef05e20b6c25584d702360fec28e803d0262042c14a820b1bda0564031863f1a46062c0c0818d07c622c440e420b8f921ae43da85ef06d22edc1054295800a051c0a6807513ed090e39a86b90fa61ec43da87bd07ba0d9414a40a18046015c1dc80810406103410e841102f205042948bf102da29fc5f58b77004a1094030813d0956135c08d82ad07f600f409880a100c618fc0c88aac814314740ac82430a1e07b416c80b904f22cac0858a6d15862b9c0508a4882170644251810a8407001403b81590d46015c1dc8203040b0aa44fa42038102015c1dc8023008a0fbc17b840d088210142f54081878e02040138438827707ac4c140d38b2601da040c057043a0ee4030803d0d661e040b8808102e6050421285290882034c3b6844d05ce33dc32e806319fa2d646b0823916720f12040c78105de05c439784f90ebe01940408581167e16ac09d850b0a121d9c3be83d101a236c209dcc3d18ea1e2a069c05707721e04359872f00c200f40118425027614a4069875f06aa0564128806309ee07d461b40d38f021acc0328c37004e183c0fa405780c200f4022800509f20fbc02b82f51a720bcc02d807704360504212847f09120564069820304a20acc207802701ce1db43c287690ee208141b582dc840b1cbc359875f0f0e1db43b3816300ca07fc27e420380ae0184002804507de0bd402d821b01a60bcc03b8d39028211fc0ac8489084a00f427c81490256009c073872f0d661d7c3c3876d0ec6058c032820509f9039e002807702b2081c34a869881a701141f78061000a0bd469c8141091211fc1fa802302da187c27b84c700561ca4637851480af01141f78061007a008c00283f509f2080c20282b500ae) (q (ReplayFast.packedGroup 6 0xac2050c02306ea0dc4026804907ea145c1d08092809b01240348023008a15342a4804d04b2076c0ea80a0809b008c034854900920e0c026405f80be0f0424d87e6809b01141fa83ef02120134243812d02ea031c23640b382da2f6a050c0b319320fba040c045000a0fd41f780d3072608e45a84059809202841d080230102023c02c804900d2008c022854d0a9204141f74059800a015c02481db00b2011403480230102034c0b3816b02fe143c1818a67065632bc15d827282ff01a4022800507ea145406d821316620a2429c8ced193505ae002804500d2008c040804903b6034c0b383f502d6145406d821303de0a2429c825319da04aa0b5cc89191e02e4084812c82cf024404a81d70c71028601180a10102044e0248069004601141f782e7049e095c12a80b30b4a04aa050c04900d2008c022854d0a920284082c3f507da02cc2438175021211b409680c785922c6401240b387da363c02681db0152168c1ab404d821204aa024c06900ae008c02283f509f201240bf80b3032e18e40fb82170432146428b854914fe031c1ba808b07de01343a4872f0eaa1ce43ab83670756126c0dd81c919c60ffc3a9404d85b6001406c844d07ea04140e4844502261d743c287670dfe1e1c0268775018a126c5354113845a06ec0b58113122a09143d1411382ce15942f4865d0bc2044c1ff847882271c8c089881c8393117c23082f5040505ae39287a510ee208444f8167075617e2089c0c503d104163c888070eca1fb438487fb02ce072411383ad0bf1031e0548c891a6902ce024817f00d206dc0b681d7015200a40638ca5022602cc3b284030dc62b6c4c140b380ae08b408287690eba1e1436d836b013202cc2cd816b049a08240fd87870a161d9a0b5c16b02be1e04230875e8227075c054872f0e723294082c1a3058d031e02481d7005205fc034816d1a3606dc22684f9018e0f84082872f0eaa1d6c39c86d9097a08bc2a0869d0b2e383439f410587ba1e2c4068ca50dd5031e02480450046075c014817f015201a40b68d1b036e09446f0844d07ea13e408980c7020a018c0aa846b08de0bcc5ee81eb194a0fbc24b83710102103c313843b184e030c1e4866112ea1d943f787fb04d6236a082c4f900d21134024817f036e05b40eb8113018e011401480a904aa094402b83f5020a030c0f782e717e60fbc684835b03ba1e2c40686f901320b1a0eec23518ea040c34e859703ba026456d80b683bb1b6c36e86e502ce07ec5a041138092075c0bf806902da06dc22687550eb61ce436c84bd045e0dbc2a3869d0b2e07740594105818e040465e822d1019031e2d785b30b2e1a8463a88a1101a1be404c836f0165017e25083c08093017c0248259004601141c8405f8092096414a8069089a015c16d83ed09d2009c24384f701fe346c02f80c7020a1f543ec86bd0036266a082c20113320c443ca40c78ec608043ae405f851e031c3b287630ed21cbc3c286b3037208b468f4049852a01a4011804503c20dd42d182dd049e0fbc2748c7d1a360d4402f820b0091031e07f83ae8093009c274802306ea168c02b8045000a0fd4069815508d611b4178844700ba044c18380df011201242058105018d044e02b800500ba008c1818509074a144c28882a1022601943a1420b83c20b7412a802306ea01a4127804507de009c2d1829509d231f468d835105a2025c02b800507ea0bd417980d302aa11bc351820b0606142428986990eca1da439787850ee21e1c359822b06d60f94171420b860e0224105405f80d2008c0f083750b460b7414a804507de13a463e8d1b06a2095418e805707ea13e4109868d04220254181851500be117c1b4405f808a00141fa828f088a178c02f80d300a20a241c085ef056d0ebe1d781bb0392201a1d7c28f122a2c840cf8791020a1f5216ec02303c20dd402282dd04b60fbc034854d07ea0b9c11c839388d60bcc23742dd852a078405d82dc86d30bd4230820a85cf01a402b804507ea145c29c847f08d20bc422342dd80d2008c1ba85a305a205b468d835683c30a5401180a903c234d41b882d180d2008c02285a307de0d5c274854919350aae10f840e83c305b40f0429580d2008c02283f5052a09442a6823d046e145c235846f05e614b214ac0230556174c14a8092855700a45b58c9c852b008c1b88045054e023c14a832b06060aac0d883ef00ae008c5f882a7055a01a40ec8413008a00140f580d312f62d64351895f12c6256c4b2828b09b10ab617882f30c310aae0348057004601141fa84cd1a52353c1f7821f0a7207bc23f80eb08d22b1c2234295804601a40ec8045063a09cc14a84cd081e087c29c82ab17b90a561a8802283b3168c1a183450365049e3ee84570f5501a602281d9024e05fc03483ee83b3076412c825102ae049c0e881cf04aa05fc0118bf100ae01141fa80290826270c14a8539055a111c17986a301ce34443b142ad88760bc410a429583b20944011812703a232ac14a41d98046049c655817f17e2015c02282ad04a6095c68281b1014e0d1c1f782d10a720762168c3f5091a111c1da802505e204b42578214855b049c02b8023008a0fd4156825b046e145c28d85390a5a0b74168828505e20bcc22342dd82fe015c0118045000a0c0c1c980951a5a03e2168c3ed120e06b41a842b587ba) (ReplayFast.packedGroup 6 0x209c1d0823502b213bc1d7844d0fda0c2434d8b23075a0c1c5dc808b011214d43eb870b0b0a0392184c1a50a8d019e3b38067023e0ffc6b141a9804607cc18483aa81eb008c0f983f503520ef41df846f0726204c07a8a8c877f0fd40ac804913890ef601180ab190202a21d7c3f502b213bc5ac8d5908d10e8601181f310260fd43d7846f01ea149a0d4c02303e600140d486e7000a008c0f9873d10260e843d7807113d90e86002802303e61cf414487ed013228820d4c3ad075e0ee40d4828903461ce40688a5083530ee41bf830900460fd40d183a103ce14044f181a9190211bc3e9814d14ad0ee60118a1d03ce28ba1d7c3af13ba0d0c430875100ce1b3a1dac39b06110ebe011804507360eba1d9c02314ae079c5574297852e1f021d7c3ad00460fd418488610de61d4404c88011a0a32046b0889508de11d43e243ad80460e740f98393075720641d3ca51074b37d41d0c02315250e4e0118a510723079c54941c79576068c0e388b8871b184c3fb43839b6a0fba1b5c40d0826118c012824286d31ed43de826b0f610d9e3dc87c104f61ec21abc37709c60dec69a4343804601141cd417384ba30fa02ac18900a9055e0b98157049e050218dc51d08850c460a689ec85d7008c6fb4261828234940a1425d84c20c7412e42e7950a293a171c17d17c60a1216ec02307f10b460118dc8858f0e345f6425d84ba29ba130c261150d0af61a283ee8503003414042bb8616028a15bc9ef19aa294a15aca9d0a3e2a62158c55302aa11ba155ca790543079c5264125823e370a063c0c7134102d60e580b4816f0dbc33b8597198a049405b4073829a35742bf8072852b008c59442819b7217ca12fc7610ebe0022037c3db0201002e15281370016198a036c039194d01ae12f806b163a0294648858f00de157a035c25f00d6181c140807100da352a035c56700a601ac08c428f81b2037c1dd8394851334146b0424d834a093213ccc3113d509be0118265188d09360068d46848b113c59242198246043e006810e842f179401541ff83fe1a5a105c2f30909033e12f80ce80bf0c2c02f40e5874e0392104c25f082d080e11a82b483df0c2c17541dd918a07720bbc177127507a6009826e83c3084c70541dd876e37aa0e4c25f0855042e0a1817917dd0426130861c80af135447684d0809b04dc2f94049847a02a2011c10b0092008c026837306e212d402b85f507da0dd40c980250b4207ac31785a10211042e0248023009a0dcc1b88375096a042c0cac1d50b5105fe0de81cb100d042e085804d00460d0c1a281b306e6104c1ba802903d605ae4c1897508061d92085c04d0216001403a8df282170124011804d06e60dc425a80570bea0dd41b9800500ee0094317812d03d6042c1b9862f025a0fb4084cc9f00b303fc4c1404d8092015c002810900b2013459e805d019313740644113908e1d0c03386c681931cc43cd80670d6d0136026804509e1013602283ef00b205ac657810900c61a8c5ac83f508d215340d8804900ae17d40268023050a104417b835106ae044c18d80a90bc6021c04484b480b304240318059009a012402b8023065a011400283ef0bea0bcc178805d004e05fc0ac875f0f1a1ed43e486b90862012c064417f85e209cc1798411004e001402e82c1059205fc3ae87950d6e1e8c3cb8111003610041de899482ff1044013800500ba0c5421c882a82130164026804900ae011408483ef0bea04bc16689ec825f0bcc2088027025e05643af87c90f621004347412f85e209cc1798411004e01146b5812f0eba1e541d986b6825f2a2c2088027000a0174214812f06c610c4368412f84e60fd42be83b30d8d0426084812f02d701640268005004e104403b80e702b21d7a097c10900b2015c022800507de0bd403b815900d1044e0b68c8a821300144f6804501a5041611c8d02818b1d74040c1210d1d016602c8147138627b202cc147009a012402b8023065a011400283f500b20fbc2fa86a305820b2417982f1004e13a402e83bf08d6373c13983150a760a04301866f010225f44bd408183d6077c07f866d154501660a6804900ae011400283ef0bea0204178805d020a0efa026c059028e01141f789c30092015c2fa804d000a0314178805d04e603e41df814d020b0f1c4df40f9941a09e4063879714160a944fd40c7826e27ca062c0590143051c4e189ed0103051c351405980ae016402689c300d20af435189ec80d31ae43c6800500ba0d8c3da4059809a01240118045000a0fd40ac81750486055c12883eb025614a41f785cf004a01dc6c08b18809b011400283f5009a01641f780d305e611ac0ba8b5916ae04ac02480230b4600946748b1880b3013402283ef07ea11a42378045000a034c6738b590c2101362a68549032a01141f783f5009a11b468782b30c210136022802307de1524344854d089a117c17882c906a20d5c054804d01723042026c057000a0174024804504ae01346ed80f8809b095c0ae86890152015c002805d008a0fbc16d80490bea126427c805118e207bc18f8bb90172142409683fb009a1cc438087930f4e0314097404d8b0e01644de804d07161d0a02cc80f102a208c2258810809b03146e889bc8093016402680c7009201a405080810225031e12782aa8143008c1ba804900d2011405085391b4e))) (q (ReplayFast.packedGroup 6 0x309404f40cb809203d407282c1028e005c01189b105ce034c196882b0236047c06540d3809203d407280231ade051c0318045000a0fd405780ab0a5e133c11e837b02ee0fbc06982f111920d54223812e8197009c04dc0170046026a05bc1270fd5026e4c48976802f01244e1802303e6026c3f680cb0092054400b80b70a9e03ec567816d04b607dc0818461103a063c3608063089a03843b381bb033e1592070c12b02520fec0704103804607cc02480cb016e03ec2338813102e113403186171afa203a07dc02303e6032c05b84671026118440e82e1002e026c3f684b9089a01240318005098e20840df873d07b6203c68086730c2a0b1205bc09b002e134426a837301960124022800501a5026e00b84b9019611340248063004607cc002809b0492092c0de882102063204413873d01f60f743d7854702a61a7435085b30406025c0d785e703a21d9c05b86e68207026c00b80cb004607cc26b84cf020635bc22f87af02ca2072081c0170196135c267854f0136012401181f3000a040c0d7807b039e11843b3816f1039040e01181f31026005c065881706c212e4226804900c6025c081418f8196008c0f98461103a05c43604103901e0f4c13d8d7d0c560cea04dc02303e6005c0c7882719020124065854f008a026c0d780ab020603344e0410381960124002846700ed026e002802303e61cf400b818f104e13244108c81102e12e4065844d0092018c0db81d1039e1b9c04d8767020608c43d7846708c2204c40e82e108b5040e1eb81030b5e165c5df418f802e12e4065844d0092018c01181f3000a03ec3d78153037a208439e83dd046a151c34e86a1167e19dc2d98203012e06bc0db81d1039a17a437387d7031e31e20dec0170996008c02283b50092032c5c1802303e6205c02283991032298c0de83ef059a204c13d880e837b05b41ab801681f714ec00b84b901961134024802303e601141fa814704660334237834307de20641e785470d3a19dc07d802303e6032c0248343103201141f782cf002e12e40028821099e0dd45ee833f101e1b9c52f8a630516331200bc02303e6005c4138cd301e9005e02489c3000a008c0f9873d0092018c0de81cb0fda06cc04b82030b5e165c11e852f0362363c053816d0ece1b9c410836f016a005c36041cb800a008c0f980cb0092011426084bd102e20841b980d2837b001401181f30e7a08d41ee80cb089a012403185470d4216cc10180970366068c3f6418d832206345b8415797b206ca065c02303e6032c1a18c250755040600284af00f503ee0b683568197032c072c04901a3001403b40cb808a03441f782db004607cc07d87af1a3a209c0248063000a0bcc178839b101e1b0440e88110e7a20640b883a3046a0f740de86e502ae2e845da85810b560404065870b06ca03920abc81107ea00f40258cb702ae1e4a0dec36d00320f9c5c9899281a3008c0f980fb0f5e00141ad837506e61b9c410880f039606f43f680d106d61b04012864f003204b407f85f081a3008c0f9800506ea1b9c07d87af1a3a209c0de87ed01a20dcc2688371008a36ac1cd8306837b008c0f980fb0f5e08f41b88375037a169c0d741bd86e20dd41a385ba81f7051c07ac9c30091034601181f3008a0d6c1a2834706820dc41b9839904ea20844078819097a03d40688a61158a0e1c55f40f594ca2b641c38ad081a306f4146828b0be1027e0118d8714a5026e002809b0dcd019e0b6859c80cb3674269816d0a890126068806700ca027c07a8049015503d6068806505120c2407a832d038d01265ac8049015233f40d884cb055903d6033806502b2027c164814701a20b0401181f305120c240d187ed12960b9a04fc06502b2019c2318b5901a201140ec809f17ba0af41f780f505120dcc012840d0b4207ac07f830912ea25ec4aa80fb12f1027e033828705a501960688067008a019404f80ab057b0af416941d980ce008c0228c251bf60b4a04fc06500ce0d0c0228a2103460c4416983ef05aa0cf40ec809e8623008c03380651442068c1a18c25074e200407a81b28137205c04d873c81eb0114169829d050d027e1d3880080cb019c0688023008a0fb404f83bd00ca167c07a88d7061218cc0e34309804a008c0f980050772259c0d4c6e7101e006436040f581a2019c01282f3055a1034030813a80cb027c033834300460b640328b2b0aa1027e03383f505e611ac16c834300ca2cac63181b3004607cc0d483b901ea068c52e809f100106a61fa846b0f5e1a7c413881d08a227d207ac0670582008c0f383b3077201cc4fc406581a200941a1802303e60e9c03288190de620e43678019131103460688a5080cb0d0c4f183a70ea21f1403286ce813f008c28084ff074e228c1838bcb013e1faa072c0891029034601181f301a20d0c1d283911031034601180450736008c0f983070196039404587d70e6e03443f140e5860e008c0f9819101ca079c044870a81cb008c18f8ab2813f064418f8a5880cf0e4c0334081800a1e7c3c8809f0e65019e01180450736001401181f30e7a204c07a81a901ca019c3d780710102091e1888a0c810301141ba83ef07ea11b45338d0f0ece009c0404067800a1cf4409802302b211846698241089a207426382471042019c36040e581ea008c0f988191026001439e83db008a) (q (ReplayFast.packedGroup 6 0xd7c17283d50116022435e86af03f20ec467240e381ea006402780e3101a21f4413808b03021faa071c0f50032008c07183b102ba05a438584910e322f2c0c0870682d3021c044881503021f7a0aec3890ff5038e09383d501ea006400b80c302ba1fbc3fd863d01122c8c071870882bb049c03080f50032019c00b800509820c940ae8339102905760c0815d010e02243ef415d83b6030400a82e902ba022c59d879d17761c620aec3d505d21f64383835f03fa2dba093c04f00c203d426a801900ce005c06180450d9a1ff4444884b102e08bc093886d06f2022c1f787e101120bcc0dc81f90e3a22041d8817118d9049e366883505da212c1398017018600140f783a904d6049c3cf817902162cec09f8b9d043a10943f0871d115e221a093c023009605a40fd89cb139a14fc0ce40f580ce013c030828707ea06cc2f384cf0342270c23582d880cf013c00c806101c2019c0e8865a80cf03d4033801881eb013c03084d500320384022841307ee0fbc17980ff154503861bd84cf03660fdc066c0bf0add013e00c8061002e00140278081049e094c11f823b01b2021c066837b06f2008c00b800501be01146d981dd07ea104c26980fd01fe12d429a8443028201b40db40cd80c20064027808104a2196a040c02300ce32745674067804e2eba027c01900c2008c02281db009e0fbc1bd8067035e2b3a033c02304a608fc09584d301fa1032027c0670032076c0118061050e005c00283f505e60bc4066822104a608fc09580df01b201b41fd837f0112021c5ce8305088e2f340b78a97137a063c5138081062a013c0218594819b00640ed83ed00ce008c0308017000a06bc567833902d5019e00c81db0046018400b804507ea03d411d8c97159e33bc0f8837b0422084c1f7857b088a0bc4032c05102de26f200cc01900ce01940308287002e008c0028025025a038409485a104a6095c68281f102ba13540938555019a375406f415d80320194012812904a6008c12b81f11a0a05f40ae812d07f616845bb80e100c20a1c00b804507ea154c0bb81cb1bc212ac190857b093213ac22283ef05e205bc1c781a912ea26744b8898f066a1ff20d4c287013e06a44de8a73054606ec422883510821fbc11584c103fd06ee1ae828d062906a600281a882ef0094002817712ea06040d441778f5a1fbc37187ed101a1afc40182ed038608940fc8451164100660328061004609440b681cf01360754269855307ee06ec0bb802505660fec0e58987013e07643f786e300321afa0ecc1f70de21ab437a86e502c607620fbc3e30032058c41a883f101e07660fc8b74839700943ea87d90dc21af400c8974837705b43128064825f071c51640fb82da06ea033c06500ce03ec09781bb85e61892097c061008a16b207dc0670b520192033c06700ca01840118045000a0fd40b681a103760bc4012812916ee095c223805d0a6e05bc4c2406780c201940118045000a0fd400a806702da06840dd812916ee0bc412b8d05088e017429b816f038e289a033c065002a04b40308045081a0bcc2d6406580ce019407d816d035e08f44e140fb80c203ec022812f0b5903ee03380f500ca005c07d8b80837701141c14127808a139a032c02900c2008c0f5806502b235bc144846309aa10444ba81271305028e23983ee80cb0194033c061038e07ac014896680cb01941798061050e01140d983ef05ae117c03384ce80cb00a40f58061050e0fd420881bd130605b403283ed05e213d413980a3038e1324235829712fa09e2051c1eb00520abc4b58e0912d1019601481eb0822260c0de8061050e008c02283f507de0b5c23588d700ca25d4093406180c201140dd83ef06ea00a41b9841306e20cb40f5898312ce068c6a180a30b9106f60f58029082601620ddc061002e008c00283ed05e60bc42088027037607ac0e5805b037a050c22a821d027e094c64941cb802e03ac03083ed05e60bc40dd81eb004e104400b8023008a00140de8143173a086c22a825303e2037c1ca8303012612ac02c41bd8786082a0ddc0270822005c0118045000a0fd40608baf1a62096412a809b01fe03640368089027e12d42238535036f05bc54f4061802e008c022800507ea01841ba81db07de0bcc178816502d61034095825304ae05e40f8805d088e06dc06c416b83b6030400a82f105e6005c0b580ed01d62e2401183f5088e06de5e6819582de2a2a0c7c7f30fb6332c42886c703720804458416f87ea111c1c58d2082d70bc417982db063202542558b3b08aa11241384165808a005c01180050112312406d40619b96005c0118045000a0fd40b283ef05e60bc4012812d00c21034223816d0252094c12b81f10a6e037c0b5830312ba32220b5c005081a05b41fa844700ba008c69a84e10aa60e3c1c58a8a82cb0dcc1b881950125027e3d8809f0dbd04be209802905e604ea093c7ef0eca10044014103882605aa07ec45f0aa103ee0118045072903d604d88fa81cb08b404c80fd17bd0386096817506d6034e0b6812881970cf46b5409b8046026a04fc0190d71026e128825503e1012633d812c802f008c0228049002e03d40a380e50582032c1dc81a3013e0cb44a582e71ad60b2c14e83750366009435f87ef0dc6006404d409f802e032c1dc81a301ea0394160814700460a1c173894b0662) (ReplayFast.packedGroup 6 0x1c404281551a4e0562037c755097a1d6a00ec2230132005c061806f0cfe007205ec821097a209a04cc83f097a211200ec019050a005c06180990dea039400a801d0c5e04b43c24099802e030c25e81bf09be1be404c80e50522287a059c0450046001400b808d01b2087c29a8499179a006406187f70dc6201c3f6880d0e721fec3f783d902fe0b7c05e8cf50b5e16ac33b857909be0ea41fe80b2817b1ce400c82fb0fed02d605484d1008a008c0028017011a036410f8535003212645e6809d0fee1b8c40387ed101a1fec3f783d918f208a416f86730cfa18ec59f83a9048a02ce3f9843b1005027e2678157015e0fdc066812e811b008c07b405f808a017c1f7408b8d46022c50781a713b9022e00c858b13e902163e987cd097a1eb202fc0450046093c29a832300be0114011824f0a6a14dc12982510b12006425a837d00fe0094094862f03d602141208c810d460e7c058408584a2094c012812903d60064042823d178a125410a408581521344081407f8032034203ec1c713b9017e0228023049e14d42c4805e80cb02fc1f7405f802e011400283ef06ea0de425a80bd010e038411d80d880a31a8c102404f9bc627f2024c019050a25d41c6896a8033013c028804909da01440278049008a017c00c845500c900660278049003201140a1807d07de0dcc055407d80a20014178805a80bf01f422a805e80fb01440278049008a019629283ee80bf014400b82f305e22db40324051809e01240b68019002e008c02283f500a20dcc1f782f305e2009402f807d01d635ac67882c9191605642088b77088e2f340b78991010a027a02fc04f008a0144024837307de009417882f302da005c1fa825701e2086c10f8129088e05bc208805e80fb0114028804906e60fbc17882f31b96006400b802301d601f404680b5179a050c0b7805f00fe02cc1a6832a80ff0c7c660835080fb005c075804f008a0144024837307de009417882f302da006469a8093095615a422a816f00be1044674812904a606c4054405f809e009409681eb041604844ca4051809e02ac00c404f80920dec00b8023008a00141fa83ef05e60bc402f805b01b2013c22a84470426022a027c005003201fc00b805f01b60364022804906f60fbc178805b05e605b401184a503c201440b783810172312400b80c3012a059c027849904a604a403e405f802e03b400b80eb0046038c5e6804902da021c00c807f008a0dec1f782f105e60fd40a1816f0172022425b8c7d0c1e29fc208817508d6017c4e1808481c70124022837b00fe0fbc17882f30032372c1fa8447016a038c65b813f0172270c0bc841103be131c678846b012e09e4074897d01eb0fd42358293051a2b5408f8c3c81d30fd423584110ed212ec10340e381d6005a03fc01901720a1c024837b008a038c03f84ab010e0fbc17982f108aa0c640a1806481c701241bd804501120fbc18580490582008c022800505e60bc4190805b016a050c02880e302de12a429840e392a6271c4e7800d1a7502d617882f30092008c1fa845509522f2203fc04906f601141f780450092005c04a80ed004601fc25b8537093205b41fa82f305e2111c5bb8411053e10e43b487750eda14cc1eb872e812f09d4002825f06d20442042c9f3029a2a9203fc04918fa011400b809501da008c29a8c5506f600141f782f305e21154208810b0329017e13a836914e5012e02f804b0fbd01860e785a080930184071837506e20094024801900c2038c1a3802300fe03f41ba802506e20d6c04b84130c9e024c699843903d61da43c286db0d661d7c3c580b505da058c11985990bda15ac042803d026a0f343ae40e3803202ac03080bd003101fe0308019017a01fa05dcdcd01bd01fe2068067804a04b409d40618032011403083ef05e603ec05d81bc80c3005c022800500c203641f782f300ce06f4076804500c20fbc002801701b20bcc206806701fe037c2728023010e01b404484b50a6a11542b481b680cf006460385a080c30064011804500c20fbc17982f1081a019c054807f0256029e129825703e101fe206801700460fd407f802700fe084404380d7011207c44e484b5047611ac348407f8046001402d807f041e022e21e825303e101fe002805b07ea0144223895113ae047c2144067881a008c0538237004a07c40968211041e2e4407f81eb00a22542030c0190046011400280af046e0fa40f8804f099e355c12b8211041e084c1f78cef08aa12cc178807f00b60144095816f070219943b1404f80462d3a025c05f0782127443b401980c2013c03380f50116006423d812700961e7c36683631095012e23d84d501c6203442c86d70f52012c29540e388f6135407486bf0fe60d8c3c84019808a057417883ef0032038c033415d82ba005a045c017024e022c0aec0eb0631049e00c8067008a0bc41f780e386f615b2045c04f00c203d426a801904e6049c04580e302d2057436186bf04d6130453b4169901a21140d2826b034628da0aec1ef09aa057407487ee82bb0f54658860905d21354135815d07ee29da0aecbaf03be00541fd829881c7013c03080f506160c140f78023008a0fd42be87f30d8e204442c82ed098218c41ca884e811703d400c80e30fe62044424808b03021f6a071c1270032013c00b80c301c61b0c36b86c10d96)))) (q (q (ReplayFast.packedGroup 6 0x114212802300fe013c29b801b003a011c012802703b60bd4037801907ea096c0a08067182d013e00d8047004a009c0ed824f04ae13bc09583fb00c9012603787c90bde1ae400c87b90052007416d80170186008c1548e050e6a1a8c3d783db0b61011e00e805f000a00a400d801d004e013c244810b00b900a6037801d007a01440148059090612240308143078900a600c800500ee007417a801b00a200a400c83f50092006c00e8051004a0bd401483fb007a01bc00c802307ea1f2435c846d00ca093c09f878d008e1c0c04387ab00d20aa42a886a319d23442034c06f0d72006c00a80190d46358a032c019003a0bd41fa846d00de1ae43e4801b002a008c2aa86a30552358a028c01b0032008c00283f5009e009401381db0256094c0ba807908da014202cc059007a01bc1fa87b5196e0192033cc7b02b1019601e8019000a01dc66580190226031a02cc01d00320a6c17b404982b231ec0aa401b803a006c17a827300b201946ee801d00360bd40248483025a10e43b64065803a006c00282f50092121c23f807100bb01744db4059803a006c024847f1515006e024801907ea11b400d812d02ea019a00dc01d00360fb403280c100b2026c0eb81d108721d943b381810ec5019600c83f5009211b400d8065051201a4058406580ca01a6208843880cb0074024806300320fd4234844d00360fb416d87810d6605c40f58d630106160430a828501fe0e5c319877880930124034841100d2012402c83fb048601bc3e48019002e030c01180650d72155439a86a3055219643e94069809201bc00e82f50912123c030806900e30014130404980de0064002812d050a01843dc875f00f20484024406f80320282033c0d30819016600d801d07da03045d781db0825013e013802503b6184200dc01d00b2006c012804f090604b40f5897e809f001400c801d00b20bd400b8c65003600940ac8067009e07ac037875f093e1224247826100d101be0a68958809f019c00c801700b231940ac804f003600940be8129039e075404d858b016e0604374881280cf005c00c8c6502b207d202cc04f00b1019612882530a85016600c8059002e31940ac82a91519017e00c82f680b3006401183f508d211b400d801718ca00945ab841103d6017c05688d700b1013e1de801b8172006a024ca0915be0b0c564401b803a006400b8023008a00141fa801b00ca0bd4139807702ca013c1a6839501be036c02481050422021c60886a303e2315411d843d08de019c244807a80cf0064002807704e6039c04b807104f1013e002801907ea007417a816500ee0fb415380170046013c23f8483090e299c158840516da0324033404f800a006403b8273050a0cb401181590aa21a8c027801902b209cc2c5824706d206944ff4065802e0014032827500de0afa032c06500fe056400c86a3050a005c002807d00de037a03ec1590032008c0248e0518220aa420880e912c203d44fe407b81f201a2037c06500fe056400d832d0032008c022839516fe0c0c1a682750aa20aa4351804f92c2280c0278a1a80cb006c02fc019002e008c022800507ea11a423682410aa60d341ca806e803702bc00c82830046001400d805f0972055c29780851942094c03d82a918220194501869316f1006e0e88019050600740028337182201dc6b086a300fa091c3af86b906ce1ec400d895a80fb358400e82f5003200141fa8d0f08fe11bc11f825b1a4a050c033c0c70189017e0578019002e008c022800507ea017c236807f1ac2012406f80d901120c141ca405f815e0064011810102b2017c0d680518aaa0142032c0190d45017e00c810102b2008c65082a90d46286a014c107003b0074014804500c9012e0d2809c803b01f4014801d00be2ebc26784d3047e327200ec029008a37fc00c807d00fe00a400e802300be06cc5d784b1009603042b7832707ee0204669824f032e148c3518d1080970074014805f175e12c40d9807d04a2075c033804b07ee2ac2042c01907ea14bc236407d82f600a2037c9c901bd019e011855280c30064257405f805201144e04029808a017c0b6806100520124051812a8093008c053402980be05b402283ef06ee151402f804507de0dcc030816d07d202b401481c703d60122030c017000a037c022805f00460fbc1bb8395008a04f4182405f80be019c00e8019000a0184014807703d625643518b590292024c2598c8f01560a2426981d280c3019c00c800500ee00940308b570b4202a435181d50126323c03e406780ce005c00280de80cf005c02f80ed0032008c00283f501ae07c44e4823b046e01ec23784d10152022a02fc04507de024400b808f004601140028323062e019c04d805e80cf005c0118045000a18e402fc39501b9007600b800500be023406c804507de1624011821f0a6a00741bc80870969007602283ef0046087c29a83230b12011402f801d07de008c2a9821f0a6a2f342aa84b500de369c033819304b501c63ba876904d61db2033c02300be00742aa85890902019a037c4d3039a02ac0d7401d80be02342c480170046011400280d9043e14d41f7809f195212d400e81cd03620d1c0d7401d808a008c0028017011a036410f8535096a027c1ba835b09322f3400c80a9016a02cc05e806f003a219425e886a803b00641fa801d00c6) (q (ReplayFast.packedGroup 6 0x4dc03f409981862a3c18780990bba060c08a81991c01020e27c852900560c2c04c86470b7e17740cd8b0f026602ba02ac529005633041858d9b1521005e0058011007601ca008c055002e002c008831d0016015400b801104ce02a40764011802203d413180a91371015602a831d01050156537808314a2002c13380a900aa00c601889b680ab26dc16880551515020e00b8a8680ff0ae40a1879880d7099c0044069882a020a00bc01700a70044009809d0015005e00b8a51001601ac0638053006201fa029c3131b5e177402986690c42031202ec29b0635005e537801700d2017402380cf92fe047c1468d41152215242708d7509a20cb40cc8bf6802f01a402e8a6f002e011e547897f0322047c6974017802e25fc6e3811f051a011c0278a9080bb294403480cf0221005e02e80171521031617c81051b8d01a600580c501be01a453d40df94f609940148051082a2a2c024897e818b29bc528850502210276537807f80fe26da034c0bf136d015609b82a500a9002e005806914a2031404e80d7802226da062c1030015020604080ec80cf038c038400b801627b2023c32f034a021c02380e08017002c0338263052a098c5448a8d01c602d2033c00b018a098c03c84151ae205341618066818b002c035c26901f9002e4f68a6f001601a4528806b01422a1a035c06914a2002c27c80d70312315418580990b7e01aa04cc5fb161631340f482fd01320bfa035c1890d0e020453d80c50be625fc05c806a81af020453d80d70b7216f4300857315d6176c074818312fe068c08840d7961e0316098857a815f060c0c2819f01cd02ae62a8c030ca102661e583a306be0b94316400b936e01a40058a50812f2dac6048b98801703142ee802f14de02ac543800b013225fa005c02f012e15c406285cb0006181c08f800b01ae03a45458a8d04de29ea055cc191bb62a3c08a8191069a03e45484099805e13e404c8a7b039202ac035ca21034601aa055c0c50b7e02ac086811b16d502ae06285cb005e04dc099813516d6046c06885611886062c0a580f68133000c31082651abe2ffc1858a8f00560b740578a8a80d70cc40354073803229ea034c9ed00e601a4019897f05d6035c546406980e601a400980fe80d300cc039809901f601a40808a8d180e037c05540698066024c2ed8c07015601a408a40ab944202ac54840fb980e044c19680fb144104565658a2082270a1c53d40ff863a29ba072c34b1b2101ce4f680e501fe040c063800d151a25fc16180730223301c510410f84ca0a5207fc0ff01c9040e0098a6e81ff004c07eca7b1bd229ba072ca8713da03f407f80e5006602640808a8d01bf040c06f40e589f2039454840ff81fe03f2085c1991be103fe08580330132310427c8a8b041235c454680e51522037c08d8cb901062a3c2138a6e81cb310433885dd0b9600cc19780e5070a03fa085cd450c42310433385dd01860416210810b151e0414041867914dd042e02e82170a522a440f186831981041e13280a681fb27b407e8a7b1516099401982dd015f02bc6b840fd81fa29ea082ca911a322a3a081c1211511040605a8a8880ab015404b40ff834a362c60d8afd181a131408e8c7281fb099402840fb834602ca07cc1a5019103de20e8564804f1a045c7802681d3004c08f8d3f051a375a055c33501d1015602a80aa80cb064403240bd834a02f207ac01314e1035e006811f01ae310a076c013002226ca074c1ab0165039e0fd862281cb0cbc58940e3805a0022070c657010d037e57586010a92108c08b81150332051c5938bfb08dd037608f810e81b7138406d802918fe0d3c2328d7481b70d3c6ab40d7810a172a033c067010d035612e82b681a7097414040d184ba36fa002c005165903360028e06819709742e240c984ba2cd2063c00517c1031612e8c768183001406a40bf800a170a05ec25d160502de12e8470816b09746b640b384ba35fa058c25d173502be12e8d48815b097420c40ab84ba2bba054c00515d9029e0028c468147097461740a1800a2d5204fc00518290276002865e813700145be409984ba157204bc25d0ab1024e12e855e81230974325408f84ba2bea046c25d0c81022e12e8644811309741f8408784ba190a042c25d162d000e12e8002810700142e34081800a193203fc00517a901f612e8af480f709745804079800a0fe2038c25d129101be13e8b1a80d3001413383f9063e2ee42868d9680cf195422c406584ba370200ec66b00390026002800880c3004c149821902460624010405f8526156a00ecc1d0039006e00d828680bb0be401582170616078c5824059823e0112028c0051665013e12e864b02e617041858dc3031235e2026c33103461732024c25d0b6e0132023c4d70039011612e8922805300146274027851a07a2011c25d18b500765758cc3022d006e0658284803300145974017800a372429484e119d2085c660841309162d7410681d509a2152c12d4005800a006403b802300360074023802705ea00a4037801907ea005c0ba87c908da1ae402486a319ed005e00e8047002e013c00d8025004e076c17a806f003204ac12d83fb083e05643e4804900d1005e02780230036009c0148017137a2c1c2bd402380360074023802705ea01bc0118045084a01fc027853700a205d40bc8c1680a3) (ReplayFast.packedGroup 6 0x4c020802d00d500260048a7a808b078c00d400f80222942000c001001d00e6630802680670c3c0224021866200ca008c57b17ce00441db8020802300e4008804a807303ac01c80d9041e00140f8404b81420e545f3402181d600e402d400d801a0082023c00d00b1011600685f6808300340e4403f801a02c2019c00d0ca500be006808e80470034045401f801a141a00dc00d00f90066006807a802f003404840078152301c003801704ce0994534802f09a60bbc1a9401784ce09941ac81b30036005c00d82670366288c006826704ca0d6400c81a5000a01f40118a41011e078c0f38189161202ac528401b945a00340d1804080330cbc0d287fe802f099c13281ab0b6a1ffa003c267000e06cc132835900961ffc13280170032006c1978a388037099c511401984ce09942da401784ce290c56e826506622b32008c1ed00d9001e0088007002e06bc0758956802f00140088007002e02ec003801b01e6006200dc2670729005e1338265000a0044003828f0476015a008c01111960014133839d14a2006c0f9801f002e206a00fc00d04ce098c15581e700260c4c54e401b84ce098c019801f1b11005e006826704c6359455c4011802e00440ac801b19fa15ea00dc26704ca08f42a7803f11da135200bc26704ca001c0088005002e011403b801b1701011611c852103e1005e133800702a2054c00b825b01e209dc6fc401194a2099c1318010807700346b2402f83a21812013c00d011900760068088802b00340384011944229bc2828a86801b00d4006801514de004408f828d000a0074026802f150d0036006801d08362a340838a7a802b288400e8069000a29bc0138a87002a29ec132803a802b004408f8a6f1b0a007400a828d1a822a443068a8f0076011402340278022047c0048a7b051a009c1858c8715220694126804f0b99009e008800914f60a3408f8b87004e013e0c8832d18a62a3a00ec00516210046002841500220072017c0cd1b090076543804912fe00740018a7a803b0074017832d06623644510402f8026013c5448121051609fc6cf8bd3061a17fc3038af90c6a159c6ef8c350812312c0cf815f005d013e5888d8508fa0144187804e80a33614588847d152233a4547401d95260cbc0d28d9f151200742ec861b15fa140c180404f882a158c02e8b0c809300d4537400b823e0a340058124808f04b43b5404588fa33a200bc017072901067018044807f08f4695403b814e361201bcb81007603640778394806b001418e8583006e0ca413a830b162237a40468637006a2a5c15a8a990322129a01ac08f161202442b38275061600d46008096806f0ca4588808d15f225fc547819101b900d65438a7b006a2882018c03114a100ae01589ec806b023c58485fc805f07140c64029951e00a4548402b805e26da014cd791511007e4ef850513f5002e0c4800a801f0a4c2ba85fb003e0104007402583ce051408581868043048c1498089012202342fd85c10c6a101a00dcd3d072900661db805a800737a40108a51003629bc13280130032026c01689ed000618840128a911abe2ffc1858a8f00562a2414280291b2e33a465c845d086e0b8a015c005152602d40388a8d014e056a012c111034e0ccc04982bb021100866f48021000a36140838b10804329bc6ad89ed017e00c46b2401b80122a1a00bc037076e0eec02d400997f20d2401f801b05d600245c1832d089a018c13280a71622005c50e8a2d004228ba00bc1a3002e296c55a80ad1551005e0d1807b008a022401180870b222bac0528119044e058400b401b94422a3401f82650036371c02880348037006c0158a5b156a068c012402b8056006e163801b001100fe04f8008806b11346c2402b834e0a1c19680b71525002618e89ed00122fe4510400d800a2a4a004c00d04ca068c0408009005a03240c48191151e0c7c5dc80c101290036528800d0692079c0198103010a00ac622400d801a00d41a4802b17fa02ca01ac013021e2af2006c9ed001a03b40028035151a0d240658bf9009500d657189d5069202f4572400d800a00d400682651b0a019a006c013001a28cc072898a806b00f40028103007e284450681a30836008c03e8071008a079c0f28035023a368a01fc00515262a340d180ca8057069c548402583ce01f2010c1e700f5005e0fc81c1002d00461338078801f003c136400b801e0082002c05300160094002802d024203440c88329151d002e081803f14de26dc0088a89001602fc0158a7a807f0094090803f0346350c051858d14de172c01680430bf6341c039403f804a04440908a6f12fe0a4c023803f036a30d40208c0e807f010c01f857718b9011e537805f00ca034c14d82a515163714547402b806e004c0548d5100ea0b040a3806e804b004454440178baa053a008c00b002e027c0084017802e002c008803b0009005e081801712fe29bc0058a87023e009453d828d008e35040678a91009e371c294802b19820c2c0c48d0c804b099405f89b70052014420a80491515005e53780170016004401d8a8700aa26dc075857b00b604c414d80250172288419881a3161a175c1858c5680ab002c008803b001201fc041818903222a3c2948055198212cc30d8a9109ae19ac19781a50985020e01d800907e6030c27c8083013101fe01e8a8b054a))) (q (ReplayFast.packedGroup 3 0x3802005c007001500360048a868017035c00a4007806a002c0078005000e29e40178011161229341c38145065a0014011868514f20a8400d801f033214ec26a4007800a002c0178b09002e177c009800d001e12e40088a51007e006400389f9004a277200cc005152600bc58480170b820074656830b061e25fc0308125031200a2006ca6f001600442828a5080170024538800f0012004c00b800b1302001c00880d48017002400b85670b82007401e8005008e17cc0928dbd0402057c0dc822b0aca174409c81a3032200345118a99152a002c06d8a7a801f00145498a910032079c007402d83320112004c0090092) (q (ReplayFast.packedGroup 1 0x159c5788001031217cc0218c4d00660c2c60d8028800725fc0068007000a002c017800314f600c4015800914420cc401081a3057500260048037005a) (ReplayFast.packedGroup 0 0x1a8a6f000e26dc001811f001a001c06b803b002e009c00e80390b82))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23684 : (runProg 6 (evenMask 217) (s23684,get4 s23684 0) p23684).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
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
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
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
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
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
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3915 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3951 := (m.poolC true [42] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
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
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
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
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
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
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  intro h3 h9 h21 h37 h50 h51 h57 h66 h67 h72 h73 h74 h79 h82 h83 h85 h89 h100 h101 h111 h114 h115 h121
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u37 := negOk (f:=f) (i:=37) (fun eq => h37 ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u16 := (R (R (R (R Z6461 u21 21) u37 37) u85 85) u101 101)
  have u80 := (R (R (R (R Z6462 u21 21) u37 37) u85 85) u101 101)
  have u64 := (R (R (R (R Z6463 u21 21) u37 37) u85 85) u101 101)
  have u128 := (R (R (R (R Z6464 u21 21) u37 37) u85 85) u101 101)
  have u18 := (R (R (R (R (R Z7504 u21 21) u37 37) u82 82) u85 85) u101 101)
  have u19 := (R (R (R (R (R Z7570 u21 21) u37 37) u83 83) u85 85) u101 101)
  have u25 := (R (R (R (R (R Z7635 u21 21) u37 37) u85 85) u89 89) u101 101)
  have u17 := (R u49 (R u18 (R u1 Z840 1) 18) 49)
  have good : Claims4 f s23684 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4494,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u32 Z1530 32),Z7139,(R u32 Z1530 32),(R u32 Z1530 32)⟩,Z2647,Z3644⟩,⟨⟨(R Z377 u16 16),Z4678,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R (R Z1791 u3 3) u51 51),(R (R Z7657 u21 21) u85 85),(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,Z2870,Z3866⟩,⟨⟨(R Z748 u16 16),Z5333,(R Z748 u16 16),(R Z748 u16 16)⟩,(R (R Z2109 u9 9) u57 57),Z3121,Z4130⟩,⟨⟨(R u25 Z1255 25),(R (R Z6822 u21 21) u85 85),(R u25 Z1255 25),(R u25 Z1255 25)⟩,Z2302,Z3392,Z4298⟩⟩,⟨⟨⟨(R Z165 u3 3),Z4542,(R Z165 u3 3),(R Z165 u3 3)⟩,⟨Z1572,(R (R (R (R Z7335 u21 21) u37 37) u85 85) u101 101),Z1572,Z1572⟩,(R u113 Z2712 113),Z3706⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4726,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨Z1941,(R (R Z7674 u21 21) u85 85),Z1941,Z1941⟩,Z2965,Z3885⟩,⟨⟨(R u19 (R u18 Z993 18) 19),Z5459,(R u19 (R u18 Z993 18) 19),(R u19 (R u18 Z993 18) 19)⟩,(R u74 Z2177 74),(R Z3179 u64 64),Z4170⟩,⟨⟨(R u25 Z1372 25),(R (R Z6889 u21 21) u85 85),(R u25 Z1372 25),(R u25 Z1372 25)⟩,(R u48 Z2349 48),Z3452,Z4350⟩⟩,⟨⟨⟨Z251,(R Z4582 u100 100),Z251,Z251⟩,⟨(R u96 Z1607 96),Z7369,(R u96 Z1607 96),(R u96 Z1607 96)⟩,Z2780,Z3765⟩,⟨⟨(R Z616 u80 80),(R Z5072 u79 79),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1977,Z7754,Z1977,Z1977⟩,Z3018,(R Z4006 u72 72)⟩,⟨⟨(R (R Z1143 u82 82) u85 85),Z5691,(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,Z2219,(R Z3233 u64 64),(R (R Z4216 u79 79) u100 100)⟩,⟨⟨(R u32 Z1424 32),(R (R Z6979 u21 21) u85 85),(R u32 Z1424 32),(R u32 Z1424 32)⟩,(R u112 Z2387 112),Z3496,Z4398⟩⟩,⟨⟨⟨(R (R Z299 u66 66) u72 72),Z4630,(R (R Z299 u66 66) u72 72),(R (R Z299 u66 66) u72 72)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z7451,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2822,Z3831⟩,⟨⟨Z671,Z5173,Z671,Z671⟩,⟨(R u48 Z2038 48),(R (R Z7809 u37 37) u101 101),(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z3080,Z4070⟩,⟨⟨(R u32 Z1206 32),Z6744,(R u32 Z1206 32),(R u32 Z1206 32)⟩,(R u48 Z2248 48),Z3325,Z4260⟩,⟨⟨Z1463,Z7066,Z1463,Z1463⟩,(R u48 Z2457 48),Z3589,Z4446⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73),Z4506,(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73),(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73)⟩,⟨(R u32 Z1534 32),(R (R Z7146 u37 37) u101 101),(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R (R Z2652 u50 50) u51 51),Z3654⟩,⟨⟨(R u74 Z498 74),Z4690,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1820,(R (R (R (R Z7661 u21 21) u37 37) u85 85) u101 101),Z1820,Z1820⟩,Z2878,Z3873⟩,⟨⟨(R u18 Z897 18),Z5382,(R u18 Z897 18),(R u18 Z897 18)⟩,(R (R Z2135 u73 73) u121 121),Z3134,Z4142⟩,⟨⟨Z1307,(R (R Z6828 u21 21) u85 85),Z1307,Z1307⟩,Z2318,Z3397,Z4308⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u100 100),(R Z4554 u100 100),(R (R (R Z191 u66 66) u67 67) u100 100),(R (R (R Z191 u66 66) u67 67) u100 100)⟩,⟨(R u32 Z1576 32),(R (R Z7339 u21 21) u85 85),(R u32 Z1576 32),(R u32 Z1576 32)⟩,Z2743,Z3719⟩,⟨⟨(R (R (R Z559 u67 67) u73 73) u79 79),(R Z4755 u72 72),(R (R (R Z559 u67 67) u73 73) u79 79),(R (R (R Z559 u67 67) u73 73) u79 79)⟩,⟨Z1950,(R (R Z7680 u21 21) u85 85),Z1950,Z1950⟩,Z2984,Z3931⟩,⟨⟨(R (R Z1036 u82 82) u83 83),Z5483,(R (R Z1036 u82 82) u83 83),(R (R Z1036 u82 82) u83 83)⟩,(R u74 Z2182 74),Z3189,Z4184⟩,⟨⟨(R u19 Z1378 19),Z6899,(R u19 Z1378 19),(R u19 Z1378 19)⟩,(R u48 Z2359 48),Z3458,Z4366⟩⟩,⟨⟨⟨Z262,Z4594,Z262,Z262⟩,⟨(R u32 Z1629 32),Z7392,(R u32 Z1629 32),(R u32 Z1629 32)⟩,(R Z2785 u114 114),Z3773⟩,⟨⟨Z627,Z5091,Z627,Z627⟩,⟨Z2009,(R (R Z7770 u37 37) u101 101),Z2009,Z2009⟩,Z3032,(R Z4018 u72 72)⟩,⟨⟨(R u19 Z1154 19),(R Z5757 u100 100),(R u19 Z1154 19),(R u19 Z1154 19)⟩,Z2229,Z3248,(R Z4226 u79 79)⟩,⟨⟨(R u32 Z1431 32),Z6998,(R u32 Z1431 32),(R u32 Z1431 32)⟩,Z2399,Z3503,Z4406⟩⟩,⟨⟨⟨Z310,Z4644,Z310,Z310⟩,⟨Z1712,Z7469,Z1712,Z1712⟩,(R Z2834 u115 115),Z3849⟩,⟨⟨(R (R Z697 u10 10) u16 16),(R Z5233 u79 79),(R (R Z697 u10 10) u16 16),(R (R Z697 u10 10) u16 16)⟩,(R u48 Z2045 48),Z3087,(R Z4082 u100 100)⟩,⟨⟨(R u32 Z1215 32),Z6769,(R u32 Z1215 32),(R u32 Z1215 32)⟩,(R u48 Z2255 48),Z3333,(R Z4274 u100 100)⟩,⟨⟨(R Z1490 u21 21),Z7076,(R Z1490 u21 21),(R Z1490 u21 21)⟩,(R u112 Z2477 112),Z3614,Z4462⟩⟩⟩,⟨⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z4518,(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨(R u96 Z1548 96),(R (R Z7151 u37 37) u101 101),(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R (R (R Z2677 u100 100) u114 114) u115 115),Z3675⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z4698,(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨Z1828,(R (R (R (R Z7665 u21 21) u37 37) u85 85) u101 101),Z1828,Z1828⟩,(R Z2887 u128 128),Z3877⟩,⟨⟨(R (R u18 (R Z908 u17 17) 18) u50 50),Z5420,(R (R u18 (R Z908 u17 17) 18) u50 50),(R (R u18 (R Z908 u17 17) 18) u50 50)⟩,(R Z2159 u10 10),Z3147,Z4154⟩,⟨⟨(R u25 (R u18 Z1316 18) 25),(R (R Z6858 u37 37) u101 101),(R u25 (R u18 Z1316 18) 25),(R u25 (R u18 Z1316 18) 25)⟩,Z2331,Z3428,Z4322⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z4562 u100 100),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u32 Z1580 32),Z7353,(R u32 Z1580 32),(R u32 Z1580 32)⟩,Z2750,Z3756⟩,⟨⟨Z565,(R Z4812 u72 72),Z565,Z565⟩,⟨Z1967,(R (R Z7685 u21 21) u85 85),Z1967,Z1967⟩,(R (R Z2993 u114 114) u121 121),(R (R Z3982 u72 72) u79 79)⟩,⟨⟨Z1095,Z5571,Z1095,Z1095⟩,Z2204,(R Z3205 u128 128),(R Z4194 u79 79)⟩,⟨⟨(R (R Z1408 u83 83) u89 89),Z6939,(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,(R u48 Z2363 48),Z3464,(R Z4382 u100 100)⟩⟩,⟨⟨⟨Z267,Z4606,Z267,Z267⟩,⟨(R u96 Z1644 96),(R (R (R (R Z7426 u21 21) u37 37) u85 85) u101 101),(R u96 Z1644 96),(R u96 Z1644 96)⟩,Z2796,Z3806⟩,⟨⟨Z634,Z5118,Z634,Z634⟩,⟨(R (R Z2024 u101 101) u111 111),Z7780,(R (R Z2024 u101 101) u111 111),(R (R Z2024 u101 101) u111 111)⟩,(R (R Z3047 u115 115) u121 121),(R Z4034 u72 72)⟩,⟨⟨Z1184,Z6725,Z1184,Z1184⟩,(R Z2236 u111 111),(R (R Z3258 u111 111) u128 128),(R Z4234 u79 79)⟩,⟨⟨(R u96 Z1445 96),(R (R Z7009 u37 37) u101 101),(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u48 Z2405 48),Z3531,Z4416⟩⟩,⟨⟨⟨Z320,Z4654,Z320,Z320⟩,⟨(R Z1737 u50 50),(R (R Z7645 u21 21) u85 85),(R Z1737 u50 50),(R Z1737 u50 50)⟩,Z2840,Z3856⟩,⟨⟨Z705,(R (R Z5271 u79 79) u100 100),Z705,Z705⟩,(R u112 Z2058 112),(R Z3099 u128 128),Z4098⟩,⟨⟨(R u32 Z1221 32),Z6774,(R u32 Z1221 32),(R u32 Z1221 32)⟩,(R u112 Z2269 112),Z3351,Z4282⟩,⟨⟨(R (R Z1514 u85 85) u89 89),(R (R Z7112 u21 21) u85 85),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),Z3618,(R Z4476 u100 100)⟩⟩⟩,⟨⟨⟨⟨Z159,Z4534,Z159,Z159⟩,⟨(R u96 Z1558 96),Z7163,(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u49 Z2686 49),Z3697⟩,⟨⟨Z518,Z4714,Z518,Z518⟩,⟨Z1844,(R (R Z7670 u21 21) u85 85),Z1844,Z1844⟩,Z2946,Z3881⟩,⟨⟨(R (R u19 (R (R Z962 u3 3) u17 17) 19) u51 51),Z5438,(R (R u19 (R (R Z962 u3 3) u17 17) 19) u51 51),(R (R u19 (R (R Z962 u3 3) u17 17) 19) u51 51)⟩,(R u74 Z2169 74),(R Z3156 u121 121),Z4162⟩,⟨⟨Z1360,Z6871,Z1360,Z1360⟩,(R Z2344 u111 111),Z3436,Z4336⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4570 u100 100),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u96 Z1600 96),(R (R Z7362 u37 37) u101 101),(R u96 Z1600 96),(R u96 Z1600 96)⟩,Z2768,Z3761⟩,⟨⟨(R u74 Z593 74),Z4996,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R Z1973 u101 101),(R (R Z7741 u37 37) u101 101),(R Z1973 u101 101),(R Z1973 u101 101)⟩,Z2999,(R Z3994 u72 72)⟩,⟨⟨(R Z1119 u21 21),Z5624,(R Z1119 u21 21),(R Z1119 u21 21)⟩,Z2212,(R Z3210 u128 128),(R Z4206 u79 79)⟩,⟨⟨(R u32 Z1414 32),(R (R Z6975 u21 21) u85 85),(R u32 Z1414 32),(R u32 Z1414 32)⟩,(R u112 Z2377 112),Z3489,Z4390⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u72 72),Z4618,(R (R Z294 u66 66) u72 72),(R (R Z294 u66 66) u72 72)⟩,⟨(R u96 Z1652 96),(R (R Z7431 u21 21) u85 85),(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R Z2810 u51 51),Z3826⟩,⟨⟨(R (R Z665 u73 73) u79 79),Z5158,(R (R Z665 u73 73) u79 79),(R (R Z665 u73 73) u79 79)⟩,⟨(R (R Z2029 u101 101) u111 111),Z7796,(R (R Z2029 u101 101) u111 111),(R (R Z2029 u101 101) u111 111)⟩,Z3054,(R Z4054 u79 79)⟩,⟨⟨(R (R Z1197 u83 83) u85 85),(R (R Z6736 u21 21) u85 85),(R (R Z1197 u83 83) u85 85),(R (R Z1197 u83 83) u85 85)⟩,(R Z2241 u111 111),Z3317,(R Z4248 u79 79)⟩,⟨⟨(R u96 Z1452 96),Z7027,(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u48 Z2409 48),Z3555,(R Z4430 u100 100)⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u72 72),Z4666,(R (R Z349 u67 67) u72 72),(R (R Z349 u67 67) u72 72)⟩,⟨Z1765,(R (R Z7651 u21 21) u85 85),Z1765,Z1765⟩,(R Z2865 u64 64),Z3861⟩,⟨⟨(R Z721 u80 80),(R Z5312 u79 79),(R Z721 u80 80),(R Z721 u80 80)⟩,Z2083,Z3105,Z4118⟩,⟨⟨(R u96 Z1238 96),Z6787,(R u96 Z1238 96),(R u96 Z1238 96)⟩,(R u112 Z2281 112),Z3361,Z4290⟩,⟨⟨(R u32 Z1520 32),(R (R Z7117 u21 21) u85 85),(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R (R (R (R u113 Z2521 113) u114 114) u115 115) u121 121),Z3637,Z4484⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17),Z4498,(R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17),(R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17)⟩,⟨(R u32 Z1531 32),Z7141,(R u32 Z1531 32),(R u32 Z1531 32)⟩,Z2648,Z3647⟩,⟨⟨(R Z378 u16 16),Z4680,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R (R Z1812 u100 100) u115 115),(R (R Z7658 u21 21) u85 85),(R (R Z1812 u100 100) u115 115),(R (R Z1812 u100 100) u115 115)⟩,Z2872,Z3868⟩,⟨⟨(R Z749 u16 16),Z5361,(R Z749 u16 16),(R Z749 u16 16)⟩,Z2110,Z3125,Z4134⟩,⟨⟨(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),(R (R Z6823 u21 21) u85 85),(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57)⟩,Z2307,Z3393,Z4300⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z4546,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨(R u32 Z1573 32),(R (R Z7336 u21 21) u85 85),(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R u113 Z2718 113),Z3708⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4730,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨Z1942,(R (R Z7676 u21 21) u85 85),Z1942,Z1942⟩,(R (R Z2968 u50 50) u57 57),Z3886⟩,⟨⟨(R u18 Z1005 18),(R Z5464 u100 100),(R u18 Z1005 18),(R u18 Z1005 18)⟩,(R u74 Z2178 74),(R Z3181 u64 64),Z4174⟩,⟨⟨(R u25 (R u19 Z1374 19) 25),Z6892,(R u25 (R u19 Z1374 19) 25),(R u25 (R u19 Z1374 19) 25)⟩,(R u48 Z2350 48),Z3454,Z4354⟩⟩,⟨⟨⟨Z257,(R Z4584 u100 100),Z257,Z257⟩,⟨(R Z1624 u79 79),(R (R Z7375 u37 37) u101 101),(R Z1624 u79 79),(R Z1624 u79 79)⟩,(R Z2781 u114 114),Z3767⟩,⟨⟨Z618,Z5073,Z618,Z618⟩,⟨Z1996,Z7763,Z1996,Z1996⟩,(R (R Z3023 u51 51) u57 57),(R (R Z4010 u72 72) u100 100)⟩,⟨⟨(R (R Z1144 u82 82) u85 85),Z5703,(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,Z2223,(R Z3234 u64 64),(R Z4218 u79 79)⟩,⟨⟨(R u32 Z1425 32),(R (R Z6981 u21 21) u85 85),(R u32 Z1425 32),(R u32 Z1425 32)⟩,(R u112 Z2388 112),Z3498,Z4400⟩⟩,⟨⟨⟨Z300,Z4634,Z300,Z300⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z7453 u37 37) u101 101),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z2823,Z3842⟩,⟨⟨(R (R Z693 u10 10) u16 16),Z5176,(R (R Z693 u10 10) u16 16),(R (R Z693 u10 10) u16 16)⟩,⟨(R u48 Z2039 48),(R (R Z7814 u37 37) u101 101),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3081,Z4074⟩,⟨⟨(R u32 Z1209 32),Z6745,(R u32 Z1209 32),(R u32 Z1209 32)⟩,(R u48 Z2249 48),Z3326,Z4262⟩,⟨⟨Z1466,(R (R Z7070 u21 21) u85 85),Z1466,Z1466⟩,(R u48 Z2458 48),Z3591,Z4450⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4508,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u32 Z1535 32),(R (R Z7147 u37 37) u101 101),(R u32 Z1535 32),(R u32 Z1535 32)⟩,Z2672,Z3656⟩,⟨⟨(R u74 Z501 74),Z4692,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1821,(R (R (R (R Z7662 u21 21) u37 37) u85 85) u101 101),Z1821,Z1821⟩,Z2879,Z3874⟩,⟨⟨(R (R u18 (R Z905 u17 17) 18) u50 50),Z5385,(R (R u18 (R Z905 u17 17) 18) u50 50),(R (R u18 (R Z905 u17 17) 18) u50 50)⟩,Z2136,Z3135,Z4146⟩,⟨⟨(R u25 (R u18 Z1309 18) 25),(R (R Z6840 u37 37) u101 101),(R u25 (R u18 Z1309 18) 25),(R u25 (R u18 Z1309 18) 25)⟩,(R Z2319 u37 37),Z3399,Z4310⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u72 72) u100 100),(R Z4556 u100 100),(R (R (R Z192 u67 67) u72 72) u100 100),(R (R (R Z192 u67 67) u72 72) u100 100)⟩,⟨(R u32 Z1577 32),(R (R Z7340 u21 21) u85 85),(R u32 Z1577 32),(R u32 Z1577 32)⟩,Z2744,Z3721⟩,⟨⟨(R (R (R Z560 u67 67) u73 73) u79 79),(R Z4767 u72 72),(R (R (R Z560 u67 67) u73 73) u79 79),(R (R (R Z560 u67 67) u73 73) u79 79)⟩,⟨Z1962,(R (R Z7681 u21 21) u85 85),Z1962,Z1962⟩,Z2985,Z3951⟩,⟨⟨(R (R Z1037 u82 82) u83 83),Z5525,(R (R Z1037 u82 82) u83 83),(R (R Z1037 u82 82) u83 83)⟩,Z2183,Z3190,Z4186⟩,⟨⟨(R u19 Z1380 19),Z6930,(R u19 Z1380 19),(R u19 Z1380 19)⟩,(R u48 Z2360 48),Z3460,Z4370⟩⟩,⟨⟨⟨Z263,Z4598,Z263,Z263⟩,⟨(R u32 Z1636 32),Z7395,(R u32 Z1636 32),(R u32 Z1636 32)⟩,(R Z2786 u114 114),Z3774⟩,⟨⟨Z628,Z5093,Z628,Z628⟩,⟨Z2010,(R (R Z7773 u37 37) u101 101),Z2010,Z2010⟩,Z3035,(R Z4022 u72 72)⟩,⟨⟨(R u19 Z1165 19),(R Z5759 u100 100),(R u19 Z1165 19),(R u19 Z1165 19)⟩,Z2230,Z3250,(R Z4228 u79 79)⟩,⟨⟨(R u32 Z1432 32),Z6999,(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u48 Z2402 48),Z3505,Z4408⟩⟩,⟨⟨⟨Z314,Z4646,Z314,Z314⟩,⟨Z1723,Z7480,Z1723,Z1723⟩,(R Z2835 u115 115),Z3852⟩,⟨⟨(R u74 Z702 74),(R (R Z5248 u79 79) u100 100),(R u74 Z702 74),(R u74 Z702 74)⟩,(R u48 Z2047 48),Z3092,Z4086⟩,⟨⟨(R u32 Z1216 32),Z6770,(R u32 Z1216 32),(R u32 Z1216 32)⟩,(R u48 Z2259 48),Z3335,(R Z4276 u100 100)⟩,⟨⟨Z1502,(R (R Z7108 u21 21) u85 85),Z1502,Z1502⟩,(R u112 Z2478 112),Z3615,Z4466⟩⟩⟩,⟨⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z4522,(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨(R u96 Z1549 96),Z7158,(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R (R (R Z2678 u100 100) u114 114) u115 115),Z3679⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z4702,(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨Z1834,(R (R (R (R Z7666 u21 21) u37 37) u85 85) u101 101),Z1834,Z1834⟩,(R Z2890 u128 128),Z3878⟩,⟨⟨(R u19 Z941 19),Z5422,(R u19 Z941 19),(R u19 Z941 19)⟩,(R Z2162 u10 10),Z3151,Z4156⟩,⟨⟨(R u74 Z1349 74),(R (R Z6860 u37 37) u101 101),(R u74 Z1349 74),(R u74 Z1349 74)⟩,Z2340,Z3430,Z4326⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z4564 u100 100),(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u32 Z1581 32),(R (R Z7354 u37 37) u101 101),(R u32 Z1581 32),(R u32 Z1581 32)⟩,Z2754,Z3758⟩,⟨⟨(R (R Z588 u10 10) u16 16),(R Z4819 u72 72),(R (R Z588 u10 10) u16 16),(R (R Z588 u10 10) u16 16)⟩,⟨Z1968,(R (R Z7686 u21 21) u85 85),Z1968,Z1968⟩,(R (R Z2994 u114 114) u121 121),(R Z3986 u72 72)⟩,⟨⟨(R u18 Z1107 18),Z5599,(R u18 Z1107 18),(R u18 Z1107 18)⟩,Z2205,(R Z3206 u128 128),(R Z4196 u79 79)⟩,⟨⟨(R (R Z1410 u83 83) u89 89),(R (R Z6972 u21 21) u85 85),(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,(R u48 Z2364 48),Z3465,(R Z4384 u100 100)⟩⟩,⟨⟨⟨Z270,Z4610,Z270,Z270⟩,⟨(R u96 Z1645 96),(R (R Z7427 u21 21) u85 85),(R u96 Z1645 96),(R u96 Z1645 96)⟩,Z2797,Z3813⟩,⟨⟨Z638,Z5131,Z638,Z638⟩,⟨(R (R Z2025 u101 101) u111 111),Z7782,(R (R Z2025 u101 101) u111 111),(R (R Z2025 u101 101) u111 111)⟩,(R (R Z3049 u115 115) u121 121),(R Z4038 u72 72)⟩,⟨⟨Z1194,Z6726,Z1194,Z1194⟩,(R Z2237 u111 111),(R (R Z3260 u111 111) u128 128),(R Z4238 u79 79)⟩,⟨⟨(R u96 Z1446 96),(R (R Z7013 u37 37) u101 101),(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u48 Z2406 48),Z3534,Z4418⟩⟩,⟨⟨⟨(R Z326 u3 3),Z4658,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R (R (R Z1761 u66 66) u100 100) u114 114),(R (R Z7647 u21 21) u85 85),(R (R (R Z1761 u66 66) u100 100) u114 114),(R (R (R Z1761 u66 66) u100 100) u114 114)⟩,Z2841,Z3858⟩,⟨⟨Z706,(R (R Z5275 u79 79) u100 100),Z706,Z706⟩,(R u112 Z2064 112),(R Z3101 u128 128),Z4102⟩,⟨⟨(R u96 Z1229 96),Z6776,(R u96 Z1229 96),(R u96 Z1229 96)⟩,(R u112 Z2274 112),Z3352,Z4284⟩,⟨⟨(R (R Z1517 u85 85) u89 89),(R (R Z7113 u21 21) u85 85),(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,(R u113 Z2516 113),Z3619,Z4478⟩⟩⟩,⟨⟨⟨⟨Z160,Z4536,Z160,Z160⟩,⟨(R u96 Z1559 96),Z7168,(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R u49 Z2692 49),Z3699⟩,⟨⟨Z519,Z4716,Z519,Z519⟩,⟨Z1924,(R (R Z7671 u21 21) u85 85),Z1924,Z1924⟩,Z2958,Z3882⟩,⟨⟨Z989,Z5443,Z989,Z989⟩,Z2170,(R Z3157 u121 121),Z4164⟩,⟨⟨(R u25 (R u19 Z1362 19) 25),Z6872,(R u25 (R u19 Z1362 19) 25),(R u25 (R u19 Z1362 19) 25)⟩,(R (R Z2345 u101 101) u111 111),Z3437,Z4338⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4574 u100 100),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u96 Z1602 96),Z7363,(R u96 Z1602 96),(R u96 Z1602 96)⟩,Z2774,Z3762⟩,⟨⟨(R u74 Z594 74),(R Z5061 u79 79),(R u74 Z594 74),(R u74 Z594 74)⟩,⟨(R Z1974 u101 101),(R (R Z7743 u37 37) u101 101),(R Z1974 u101 101),(R Z1974 u101 101)⟩,Z3005,(R Z3996 u72 72)⟩,⟨⟨Z1137,(R Z5666 u100 100),Z1137,Z1137⟩,Z2214,Z3211,(R Z4210 u79 79)⟩,⟨⟨(R u32 Z1418 32),(R (R Z6976 u21 21) u85 85),(R u32 Z1418 32),(R u32 Z1418 32)⟩,(R u112 Z2378 112),Z3491,Z4392⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u72 72),Z4622,(R (R Z295 u66 66) u72 72),(R (R Z295 u66 66) u72 72)⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R Z7432 u21 21) u85 85),(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,Z2815,Z3827⟩,⟨⟨(R (R Z666 u73 73) u79 79),Z5160,(R (R Z666 u73 73) u79 79),(R (R Z666 u73 73) u79 79)⟩,⟨Z2030,(R (R Z7798 u37 37) u101 101),Z2030,Z2030⟩,(R Z3075 u64 64),Z4058⟩,⟨⟨(R (R Z1200 u83 83) u85 85),Z6739,(R (R Z1200 u83 83) u85 85),(R (R Z1200 u83 83) u85 85)⟩,Z2242,Z3318,(R Z4250 u79 79)⟩,⟨⟨(R u96 Z1456 96),Z7028,(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u48 Z2410 48),Z3559,Z4434⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u79 79),Z4668,(R (R Z352 u67 67) u79 79),(R (R Z352 u67 67) u79 79)⟩,⟨Z1770,(R (R (R (R Z7652 u21 21) u37 37) u85 85) u101 101),Z1770,Z1770⟩,(R Z2866 u64 64),Z3862⟩,⟨⟨Z735,Z5316,Z735,Z735⟩,Z2084,Z3108,(R Z4122 u79 79)⟩,⟨⟨(R u96 Z1242 96),(R (R Z6819 u21 21) u85 85),(R u96 Z1242 96),(R u96 Z1242 96)⟩,(R u112 Z2287 112),Z3372,Z4292⟩,⟨⟨(R u32 Z1521 32),(R (R Z7129 u37 37) u101 101),(R u32 Z1521 32),(R u32 Z1521 32)⟩,Z2628,Z3639,Z4486⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),Z4500,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u32 Z1532 32),Z7143,(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R (R Z2650 u50 50) u51 51),Z3649⟩,⟨⟨(R Z379 u16 16),Z4682,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R (R (R Z1814 u67 67) u100 100) u115 115),(R (R Z7659 u21 21) u85 85),(R (R (R Z1814 u67 67) u100 100) u115 115),(R (R (R Z1814 u67 67) u100 100) u115 115)⟩,Z2873,Z3869⟩,⟨⟨(R u18 Z894 18),Z5364,(R u18 Z894 18),(R u18 Z894 18)⟩,(R (R Z2133 u73 73) u121 121),(R Z3130 u57 57),Z4136⟩,⟨⟨(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),(R (R Z6824 u21 21) u85 85),(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57)⟩,Z2308,Z3394,Z4302⟩⟩,⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),Z4548,(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100)⟩,⟨(R u32 Z1574 32),(R (R Z7337 u21 21) u85 85),(R u32 Z1574 32),(R u32 Z1574 32)⟩,Z2734,Z3710⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4732,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨Z1943,(R (R Z7678 u21 21) u85 85),Z1943,Z1943⟩,(R (R Z2970 u50 50) u57 57),Z3915⟩,⟨⟨Z1008,Z5473,Z1008,Z1008⟩,(R u74 Z2180 74),(R Z3182 u64 64),Z4178⟩,⟨⟨(R u25 (R u19 Z1375 19) 25),Z6896,(R u25 (R u19 Z1375 19) 25),(R u25 (R u19 Z1375 19) 25)⟩,(R u48 Z2351 48),Z3455,Z4358⟩⟩,⟨⟨⟨Z258,(R Z4586 u100 100),Z258,Z258⟩,⟨(R u32 Z1627 32),Z7381,(R u32 Z1627 32),(R u32 Z1627 32)⟩,(R Z2782 u114 114),Z3769⟩,⟨⟨Z621,Z5079,Z621,Z621⟩,⟨(R Z2001 u37 37),Z7768,(R Z2001 u37 37),(R Z2001 u37 37)⟩,(R (R Z3025 u51 51) u57 57),(R (R Z4012 u72 72) u100 100)⟩,⟨⟨(R (R Z1146 u82 82) u85 85),Z5707,(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,Z2224,(R Z3235 u64 64),(R Z4220 u79 79)⟩,⟨⟨(R u32 Z1426 32),(R (R Z6993 u37 37) u101 101),(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R u112 Z2389 112),Z3500,Z4402⟩⟩,⟨⟨⟨Z308,Z4638,Z308,Z308⟩,⟨(R u113 (R u65 Z1701 65) 113),Z7459,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2827,Z3847⟩,⟨⟨(R (R Z694 u10 10) u16 16),Z5192,(R (R Z694 u10 10) u16 16),(R (R Z694 u10 10) u16 16)⟩,⟨(R u48 Z2041 48),(R (R Z7817 u37 37) u101 101),(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3082,Z4078⟩,⟨⟨(R u32 Z1210 32),Z6746,(R u32 Z1210 32),(R u32 Z1210 32)⟩,(R u48 Z2253 48),Z3327,Z4266⟩,⟨⟨(R u25 Z1479 25),(R (R Z7074 u37 37) u101 101),(R u25 Z1479 25),(R u25 Z1479 25)⟩,(R u48 Z2461 48),Z3595,Z4454⟩⟩⟩,⟨⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z4510,(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨(R u96 Z1546 96),(R (R Z7148 u37 37) u101 101),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R (R (R Z2675 u100 100) u114 114) u115 115),Z3660⟩,⟨⟨(R u74 Z504 74),Z4694,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1822,(R (R (R (R Z7663 u21 21) u37 37) u85 85) u101 101),Z1822,Z1822⟩,Z2882,Z3875⟩,⟨⟨(R (R u18 (R Z906 u17 17) 18) u50 50),Z5389,(R (R u18 (R Z906 u17 17) 18) u50 50),(R (R u18 (R Z906 u17 17) 18) u50 50)⟩,Z2138,Z3139,(R Z4150 u100 100)⟩,⟨⟨(R u25 (R u18 Z1312 18) 25),Z6842,(R u25 (R u18 Z1312 18) 25),(R u25 (R u18 Z1312 18) 25)⟩,Z2327,Z3424,Z4314⟩⟩,⟨⟨⟨Z194,(R Z4558 u100 100),Z194,Z194⟩,⟨(R u32 Z1578 32),(R (R Z7341 u21 21) u85 85),(R u32 Z1578 32),(R u32 Z1578 32)⟩,Z2748,Z3735⟩,⟨⟨(R (R Z562 u67 67) u73 73),(R (R Z4782 u72 72) u79 79),(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨Z1963,(R (R Z7682 u21 21) u85 85),Z1963,Z1963⟩,Z2988,(R Z3974 u72 72)⟩,⟨⟨(R (R Z1038 u82 82) u83 83),Z5530,(R (R Z1038 u82 82) u83 83),(R (R Z1038 u82 82) u83 83)⟩,Z2189,Z3191,Z4188⟩,⟨⟨Z1405,(R (R Z6934 u21 21) u85 85),Z1405,Z1405⟩,(R u48 Z2361 48),Z3462,Z4374⟩⟩,⟨⟨⟨Z265,Z4600,Z265,Z265⟩,⟨(R (R u32 (R Z1642 u16 16) 32) u64 64),(R (R Z7424 u21 21) u85 85),(R (R u32 (R Z1642 u16 16) 32) u64 64),(R (R u32 (R Z1642 u16 16) 32) u64 64)⟩,Z2787,Z3793⟩,⟨⟨Z632,Z5101,Z632,Z632⟩,⟨Z2013,(R (R Z7774 u37 37) u101 101),Z2013,Z2013⟩,Z3044,(R Z4026 u72 72)⟩,⟨⟨(R u19 Z1167 19),Z5797,(R u19 Z1167 19),(R u19 Z1167 19)⟩,Z2231,Z3252,(R Z4230 u79 79)⟩,⟨⟨(R u96 Z1440 96),Z7000,(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u48 Z2403 48),Z3506,Z4410⟩⟩,⟨⟨⟨Z315,Z4650,Z315,Z315⟩,⟨(R Z1735 u50 50),Z7483,(R Z1735 u50 50),(R Z1735 u50 50)⟩,(R Z2836 u115 115),Z3854⟩,⟨⟨(R u74 Z703 74),(R Z5250 u79 79),(R u74 Z703 74),(R u74 Z703 74)⟩,(R u48 Z2048 48),Z3093,Z4090⟩,⟨⟨(R u32 Z1218 32),Z6772,(R u32 Z1218 32),(R u32 Z1218 32)⟩,(R u48 Z2260 48),Z3337,Z4278⟩,⟨⟨Z1508,(R (R (R (R Z7110 u21 21) u37 37) u85 85) u101 101),Z1508,Z1508⟩,(R u112 Z2481 112),Z3616,Z4470⟩⟩⟩,⟨⟨⟨⟨Z141,Z4526,Z141,Z141⟩,⟨(R u96 Z1556 96),Z7159,(R u96 Z1556 96),(R u96 Z1556 96)⟩,Z2681,Z3680⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z4706,(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨Z1840,(R (R Z7667 u21 21) u85 85),Z1840,Z1840⟩,(R Z2891 u128 128),Z3879⟩,⟨⟨(R (R u19 (R (R Z959 u3 3) u17 17) 19) u51 51),Z5432,(R (R u19 (R (R Z959 u3 3) u17 17) 19) u51 51),(R (R u19 (R (R Z959 u3 3) u17 17) 19) u51 51)⟩,Z2164,(R Z3152 u121 121),Z4158⟩,⟨⟨(R u74 Z1352 74),Z6869,(R u74 Z1352 74),(R u74 Z1352 74)⟩,(R (R Z2342 u101 101) u111 111),Z3432,(R Z4330 u100 100)⟩⟩,⟨⟨⟨(R (R Z218 u21 21) u37 37),(R Z4566 u100 100),(R (R Z218 u21 21) u37 37),(R (R Z218 u21 21) u37 37)⟩,⟨(R u32 Z1582 32),Z7355,(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R Z2759 u50 50),Z3759⟩,⟨⟨(R Z590 u16 16),(R Z4847 u72 72),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1970,(R (R Z7687 u21 21) u85 85),Z1970,Z1970⟩,(R (R Z2996 u114 114) u121 121),(R Z3988 u72 72)⟩,⟨⟨(R u18 Z1112 18),Z5617,(R u18 Z1112 18),(R u18 Z1112 18)⟩,Z2209,(R Z3207 u128 128),(R Z4198 u79 79)⟩,⟨⟨(R (R Z1412 u83 83) u89 89),(R (R Z6973 u21 21) u85 85),(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,(R u112 Z2375 112),Z3467,Z4386⟩⟩,⟨⟨⟨Z272,Z4614,Z272,Z272⟩,⟨(R u96 Z1648 96),(R (R Z7429 u21 21) u85 85),(R u96 Z1648 96),(R u96 Z1648 96)⟩,Z2802,Z3820⟩,⟨⟨Z653,Z5136,Z653,Z653⟩,⟨(R (R Z2027 u101 101) u111 111),Z7783,(R (R Z2027 u101 101) u111 111),(R (R Z2027 u101 101) u111 111)⟩,(R (R Z3051 u115 115) u121 121),(R Z4042 u72 72)⟩,⟨⟨(R (R Z1195 u83 83) u85 85),Z6732,(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,(R Z2238 u111 111),(R (R Z3261 u111 111) u128 128),(R Z4242 u79 79)⟩,⟨⟨(R u96 Z1450 96),(R (R Z7015 u37 37) u101 101),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u48 Z2407 48),Z3540,Z4422⟩⟩,⟨⟨⟨(R (R (R Z347 u67 67) u72 72) u79 79),Z4660,(R (R (R Z347 u67 67) u72 72) u79 79),(R (R (R Z347 u67 67) u72 72) u79 79)⟩,⟨(R (R (R Z1762 u66 66) u100 100) u114 114),(R (R Z7648 u21 21) u85 85),(R (R (R Z1762 u66 66) u100 100) u114 114),(R (R (R Z1762 u66 66) u100 100) u114 114)⟩,(R Z2862 u64 64),Z3859⟩,⟨⟨(R u74 Z715 74),(R Z5290 u79 79),(R u74 Z715 74),(R u74 Z715 74)⟩,(R u112 Z2070 112),(R Z3103 u128 128),Z4110⟩,⟨⟨(R u96 Z1232 96),Z6777,(R u96 Z1232 96),(R u96 Z1232 96)⟩,(R u112 Z2275 112),Z3357,Z4286⟩,⟨⟨(R (R Z1518 u85 85) u89 89),(R (R Z7114 u21 21) u85 85),(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,(R u113 Z2517 113),Z3620,Z4480⟩⟩⟩,⟨⟨⟨⟨Z161,Z4538,Z161,Z161⟩,⟨(R u96 Z1560 96),(R (R Z7295 u21 21) u85 85),(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R (R Z2705 u21 21) u37 37),Z3703⟩,⟨⟨Z522,Z4718,Z522,Z522⟩,⟨Z1936,(R (R Z7672 u21 21) u85 85),Z1936,Z1936⟩,Z2959,Z3883⟩,⟨⟨(R u19 (R u18 Z990 18) 19),Z5457,(R u19 (R u18 Z990 18) 19),(R u19 (R u18 Z990 18) 19)⟩,(R u74 Z2171 74),Z3158,Z4166⟩,⟨⟨(R u19 Z1369 19),Z6876,(R u19 Z1369 19),(R u19 Z1369 19)⟩,(R (R Z2347 u101 101) u111 111),Z3439,Z4342⟩⟩,⟨⟨⟨Z247,(R Z4576 u100 100),Z247,Z247⟩,⟨(R u96 Z1603 96),Z7364,(R u96 Z1603 96),(R u96 Z1603 96)⟩,Z2775,Z3763⟩,⟨⟨(R u74 Z595 74),(R Z5066 u79 79),(R u74 Z595 74),(R u74 Z595 74)⟩,⟨(R Z1975 u101 101),(R (R Z7747 u37 37) u101 101),(R Z1975 u101 101),(R Z1975 u101 101)⟩,Z3006,(R Z3998 u72 72)⟩,⟨⟨Z1141,(R Z5670 u100 100),Z1141,Z1141⟩,Z2217,Z3222,(R Z4212 u79 79)⟩,⟨⟨(R u32 Z1419 32),(R (R Z6977 u21 21) u85 85),(R u32 Z1419 32),(R u32 Z1419 32)⟩,(R u112 Z2385 112),Z3493,Z4394⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u72 72),Z4626,(R (R Z296 u66 66) u72 72),(R (R Z296 u66 66) u72 72)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z7433 u21 21) u85 85),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2816,Z3829⟩,⟨⟨(R Z669 u73 73),Z5163,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u48 Z2032 48),(R (R Z7801 u37 37) u101 101),(R u48 Z2032 48),(R u48 Z2032 48)⟩,(R Z3077 u64 64),Z4062⟩,⟨⟨Z1201,Z6741,Z1201,Z1201⟩,(R u48 Z2243 48),Z3319,Z4254⟩,⟨⟨(R u96 Z1457 96),(R (R Z7056 u21 21) u85 85),(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u48 Z2411 48),Z3560,Z4438⟩⟩,⟨⟨⟨Z354,Z4670,Z354,Z354⟩,⟨(R (R Z1788 u3 3) u51 51),(R (R Z7653 u21 21) u85 85),(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,Z2867,Z3863⟩,⟨⟨(R Z745 u16 16),Z5318,(R Z745 u16 16),(R Z745 u16 16)⟩,(R (R Z2107 u9 9) u57 57),Z3109,(R Z4124 u79 79)⟩,⟨⟨(R u96 Z1245 96),(R (R Z6820 u21 21) u85 85),(R u96 Z1245 96),(R u96 Z1245 96)⟩,(R Z2292 u100 100),Z3378,Z4294⟩,⟨⟨(R u32 Z1522 32),Z7133,(R u32 Z1522 32),(R u32 Z1522 32)⟩,Z2645,Z3641,Z4490⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z4502,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u32 Z1533 32),(R (R Z7145 u37 37) u101 101),(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R (R Z2651 u50 50) u51 51),Z3651⟩,⟨⟨(R u74 Z497 74),Z4686,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R (R (R Z1815 u67 67) u100 100) u115 115),(R (R (R (R Z7660 u21 21) u37 37) u85 85) u101 101),(R (R (R Z1815 u67 67) u100 100) u115 115),(R (R (R Z1815 u67 67) u100 100) u115 115)⟩,Z2876,Z3872⟩,⟨⟨(R u18 Z895 18),(R Z5379 u100 100),(R u18 Z895 18),(R u18 Z895 18)⟩,(R (R Z2134 u73 73) u121 121),(R Z3131 u57 57),Z4138⟩,⟨⟨(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),(R (R Z6827 u21 21) u85 85),(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57)⟩,Z2314,Z3395,Z4306⟩⟩,⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),Z4550,(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100)⟩,⟨(R u32 Z1575 32),(R (R Z7338 u21 21) u85 85),(R u32 Z1575 32),(R u32 Z1575 32)⟩,Z2742,Z3716⟩,⟨⟨Z548,(R Z4752 u72 72),Z548,Z548⟩,⟨(R Z1948 u37 37),(R (R Z7679 u21 21) u85 85),(R Z1948 u37 37),(R Z1948 u37 37)⟩,(R (R Z2971 u50 50) u57 57),Z3923⟩,⟨⟨Z1034,Z5480,Z1034,Z1034⟩,(R u74 Z2181 74),(R Z3184 u64 64),Z4182⟩,⟨⟨(R u25 Z1376 25),Z6897,(R u25 Z1376 25),(R u25 Z1376 25)⟩,(R u48 Z2352 48),Z3456,Z4362⟩⟩,⟨⟨⟨Z261,Z4590,Z261,Z261⟩,⟨(R u32 Z1628 32),Z7386,(R u32 Z1628 32),(R u32 Z1628 32)⟩,(R Z2783 u114 114),Z3771⟩,⟨⟨Z622,Z5089,Z622,Z622⟩,⟨Z2002,(R (R Z7769 u37 37) u101 101),Z2002,Z2002⟩,Z3031,(R Z4014 u72 72)⟩,⟨⟨Z1148,Z5717,Z1148,Z1148⟩,Z2225,(R Z3236 u64 64),(R Z4222 u79 79)⟩,⟨⟨(R u32 Z1430 32),Z6996,(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R u112 Z2390 112),Z3501,Z4404⟩⟩,⟨⟨⟨Z309,Z4642,Z309,Z309⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z7465 u37 37) u101 101),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2833,Z3848⟩,⟨⟨(R Z695 u16 16),(R Z5228 u79 79),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u48 Z2044 48),Z7827,(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3086,Z4080⟩,⟨⟨(R u32 Z1212 32),(R (R Z6767 u21 21) u85 85),(R u32 Z1212 32),(R u32 Z1212 32)⟩,(R u48 Z2254 48),Z3328,Z4270⟩,⟨⟨(R u25 Z1485 25),Z7075,(R u25 Z1485 25),(R u25 Z1485 25)⟩,(R (R u48 (R Z2471 u16 16) 48) u64 64),Z3613,Z4458⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4514 u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u96 Z1547 96),(R (R Z7150 u37 37) u101 101),(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R (R Z2676 u114 114) u115 115),Z3672⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z4696,(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨Z1826,(R (R (R (R Z7664 u21 21) u37 37) u85 85) u101 101),Z1826,Z1826⟩,Z2885,Z3876⟩,⟨⟨(R (R u18 (R Z907 u17 17) 18) u50 50),Z5402,(R (R u18 (R Z907 u17 17) 18) u50 50),(R (R u18 (R Z907 u17 17) 18) u50 50)⟩,Z2144,Z3141,(R Z4152 u100 100)⟩,⟨⟨(R u25 Z1314 25),Z6851,(R u25 Z1314 25),(R u25 Z1314 25)⟩,Z2328,Z3427,Z4318⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4560 u100 100),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u32 Z1579 32),(R (R Z7342 u21 21) u85 85),(R u32 Z1579 32),(R u32 Z1579 32)⟩,Z2749,Z3737⟩,⟨⟨(R (R (R Z564 u67 67) u73 73) u79 79),(R Z4802 u72 72),(R (R (R Z564 u67 67) u73 73) u79 79),(R (R (R Z564 u67 67) u73 73) u79 79)⟩,⟨Z1966,(R (R Z7684 u21 21) u85 85),Z1966,Z1966⟩,Z2991,(R Z3978 u72 72)⟩,⟨⟨(R (R Z1039 u82 82) u83 83),(R Z5544 u100 100),(R (R Z1039 u82 82) u83 83),(R (R Z1039 u82 82) u83 83)⟩,Z2203,Z3201,(R Z4190 u79 79)⟩,⟨⟨(R (R Z1407 u83 83) u89 89),Z6936,(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,(R u48 Z2362 48),Z3463,Z4378⟩⟩,⟨⟨⟨Z266,Z4602,Z266,Z266⟩,⟨(R u96 Z1643 96),(R (R Z7425 u21 21) u85 85),(R u96 Z1643 96),(R u96 Z1643 96)⟩,Z2795,Z3799⟩,⟨⟨Z633,Z5113,Z633,Z633⟩,⟨Z2022,(R (R Z7775 u37 37) u101 101),Z2022,Z2022⟩,(R (R Z3046 u115 115) u121 121),(R Z4030 u72 72)⟩,⟨⟨(R Z1172 u21 21),Z5800,(R Z1172 u21 21),(R Z1172 u21 21)⟩,Z2235,Z3255,(R Z4232 u79 79)⟩,⟨⟨(R u96 Z1444 96),Z7004,(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u48 Z2404 48),Z3527,Z4414⟩⟩,⟨⟨⟨Z316,Z4652,Z316,Z316⟩,⟨(R Z1736 u50 50),(R (R (R (R Z7644 u21 21) u37 37) u85 85) u101 101),(R Z1736 u50 50),(R Z1736 u50 50)⟩,(R Z2839 u115 115),Z3855⟩,⟨⟨(R u74 Z704 74),(R Z5256 u79 79),(R u74 Z704 74),(R u74 Z704 74)⟩,(R u48 Z2050 48),Z3094,Z4094⟩,⟨⟨(R u32 Z1219 32),Z6773,(R u32 Z1219 32),(R u32 Z1219 32)⟩,(R u48 Z2261 48),Z3339,Z4280⟩,⟨⟨(R (R Z1513 u85 85) u89 89),(R (R Z7111 u21 21) u85 85),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,(R (R u112 (R (R Z2487 u80 80) u111 111) 112) u128 128),Z3617,(R Z4474 u100 100)⟩⟩⟩,⟨⟨⟨⟨Z158,Z4530,Z158,Z158⟩,⟨(R u96 Z1557 96),Z7160,(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R u49 Z2682 49),Z3684⟩,⟨⟨Z512,Z4710,Z512,Z512⟩,⟨Z1843,(R (R Z7668 u21 21) u85 85),Z1843,Z1843⟩,(R Z2892 u128 128),Z3880⟩,⟨⟨(R (R u19 (R (R Z960 u3 3) u17 17) 19) u51 51),Z5434,(R (R u19 (R (R Z960 u3 3) u17 17) 19) u51 51),(R (R u19 (R (R Z960 u3 3) u17 17) 19) u51 51)⟩,(R u74 Z2166 74),(R Z3153 u121 121),Z4160⟩,⟨⟨(R (R Z1355 u82 82) u89 89),Z6870,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,(R (R Z2343 u101 101) u111 111),Z3434,Z4334⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4568 u100 100),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u96 Z1599 96),Z7360,(R u96 Z1599 96),(R u96 Z1599 96)⟩,Z2762,Z3760⟩,⟨⟨(R (R Z591 u10 10) u16 16),Z4972,(R (R Z591 u10 10) u16 16),(R (R Z591 u10 10) u16 16)⟩,⟨(R Z1972 u101 101),Z7736,(R Z1972 u101 101),(R Z1972 u101 101)⟩,(R (R Z2997 u114 114) u121 121),(R Z3990 u72 72)⟩,⟨⟨(R u18 Z1114 18),Z5620,(R u18 Z1114 18),(R u18 Z1114 18)⟩,Z2211,(R Z3208 u128 128),(R Z4202 u79 79)⟩,⟨⟨Z1413,(R (R (R (R Z6974 u21 21) u37 37) u85 85) u101 101),Z1413,Z1413⟩,(R u112 Z2376 112),Z3488,Z4388⟩⟩,⟨⟨⟨Z293,Z4616,Z293,Z293⟩,⟨(R u96 Z1649 96),(R (R Z7430 u21 21) u85 85),(R u96 Z1649 96),(R u96 Z1649 96)⟩,Z2807,Z3823⟩,⟨⟨Z654,Z5157,Z654,Z654⟩,⟨(R Z2028 u111 111),Z7787,(R Z2028 u111 111),(R Z2028 u111 111)⟩,Z3052,(R Z4046 u72 72)⟩,⟨⟨(R (R Z1196 u83 83) u85 85),Z6733,(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,(R Z2240 u111 111),(R (R Z3262 u111 111) u128 128),(R Z4246 u79 79)⟩,⟨⟨(R u96 Z1451 96),Z7022,(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u48 Z2408 48),Z3553,Z4426⟩⟩,⟨⟨⟨(R (R (R Z348 u67 67) u72 72) u79 79),Z4662,(R (R (R Z348 u67 67) u72 72) u79 79),(R (R (R Z348 u67 67) u72 72) u79 79)⟩,⟨(R (R Z1763 u66 66) u114 114),(R (R Z7650 u21 21) u85 85),(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,(R Z2864 u64 64),Z3860⟩,⟨⟨(R u74 Z716 74),(R Z5296 u79 79),(R u74 Z716 74),(R u74 Z716 74)⟩,(R (R Z2079 u72 72) u100 100),(R Z3104 u128 128),Z4114⟩,⟨⟨(R u96 Z1236 96),(R (R Z6781 u21 21) u85 85),(R u96 Z1236 96),(R u96 Z1236 96)⟩,(R u112 Z2280 112),Z3359,Z4288⟩,⟨⟨Z1519,(R (R Z7115 u21 21) u85 85),Z1519,Z1519⟩,(R u113 Z2520 113),Z3632,Z4482⟩⟩⟩,⟨⟨⟨⟨(R Z164 u3 3),Z4540,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨(R u96 Z1561 96),(R (R Z7334 u21 21) u85 85),(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R u113 Z2708 113),Z3704⟩,⟨⟨Z531,Z4722,Z531,Z531⟩,⟨Z1937,(R (R Z7673 u21 21) u85 85),Z1937,Z1937⟩,Z2962,Z3884⟩,⟨⟨(R u19 (R u18 Z992 18) 19),Z5458,(R u19 (R u18 Z992 18) 19),(R u19 (R u18 Z992 18) 19)⟩,(R u74 Z2172 74),Z3163,Z4168⟩,⟨⟨(R u25 (R u19 Z1371 19) 25),Z6878,(R u25 (R u19 Z1371 19) 25),(R u25 (R u19 Z1371 19) 25)⟩,Z2348,Z3451,Z4346⟩⟩,⟨⟨⟨Z250,(R Z4578 u100 100),Z250,Z250⟩,⟨(R u96 Z1605 96),Z7367,(R u96 Z1605 96),(R u96 Z1605 96)⟩,Z2776,Z3764⟩,⟨⟨(R u74 Z606 74),(R Z5071 u79 79),(R u74 Z606 74),(R u74 Z606 74)⟩,⟨Z1976,Z7752,Z1976,Z1976⟩,Z3009,(R Z4002 u72 72)⟩,⟨⟨(R (R Z1142 u82 82) u85 85),Z5685,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,Z2218,Z3223,(R (R Z4214 u79 79) u100 100)⟩,⟨⟨(R u32 Z1420 32),(R (R Z6978 u21 21) u85 85),(R u32 Z1420 32),(R u32 Z1420 32)⟩,(R u112 Z2386 112),Z3495,Z4396⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4628,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z7445 u37 37) u101 101),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2821,Z3830⟩,⟨⟨(R (R Z670 u73 73) u79 79),Z5170,(R (R Z670 u73 73) u79 79),(R (R Z670 u73 73) u79 79)⟩,⟨(R u48 Z2035 48),(R (R Z7804 u37 37) u101 101),(R u48 Z2035 48),(R u48 Z2035 48)⟩,(R Z3078 u64 64),Z4066⟩,⟨⟨(R u32 Z1203 32),Z6742,(R u32 Z1203 32),(R u32 Z1203 32)⟩,(R u48 Z2247 48),Z3323,Z4258⟩,⟨⟨(R u96 Z1458 96),(R (R Z7060 u37 37) u101 101),(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u48 Z2456 48),Z3561,Z4442⟩⟩,⟨⟨⟨(R Z374 u16 16),Z4674,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R (R Z1789 u3 3) u51 51),(R (R Z7655 u21 21) u85 85),(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,Z2869,Z3864⟩,⟨⟨(R Z747 u16 16),Z5322,(R Z747 u16 16),(R Z747 u16 16)⟩,(R (R Z2108 u9 9) u57 57),Z3115,Z4126⟩,⟨⟨(R Z1250 u72 72),(R (R (R (R Z6821 u21 21) u37 37) u85 85) u101 101),(R Z1250 u72 72),(R Z1250 u72 72)⟩,Z2295,Z3385,Z4296⟩,⟨⟨(R u32 Z1523 32),Z7135,(R u32 Z1523 32),(R u32 Z1523 32)⟩,Z2646,Z3642,Z4492⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23684 ok23684)
