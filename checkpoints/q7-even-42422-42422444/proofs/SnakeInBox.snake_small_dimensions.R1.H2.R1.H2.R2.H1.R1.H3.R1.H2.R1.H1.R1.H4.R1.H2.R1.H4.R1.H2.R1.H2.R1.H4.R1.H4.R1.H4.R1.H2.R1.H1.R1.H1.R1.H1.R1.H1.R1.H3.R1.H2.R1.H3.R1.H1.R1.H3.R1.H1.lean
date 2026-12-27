import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def s18260 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 1098966828892192776) (lf 548875) (lf 548875)) (node (lf 4228341787) (lf 693636809342795798) (lf 4228341787) (lf 4228341787)) (lf 1684412239320891446) (lf 954865386523361338)) (node (node (lf 5704687641) (lf 1157540564095877158) (lf 5704687641) (lf 5704687641)) (node (lf 9445588753034933305504) (lf 8560235090792355086362) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 3260675) (lf 9371657643955939688476)) (node (node (lf 86441664369572614550765582) (lf 7748380183268449107976) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 65426780905495) (lf 13153894450) (lf 65426780905495) (lf 65426780905495)) (lf 3522871) (lf 9150368779262130241576)) (node (node (lf 103365905588364) (lf 9076842996352382992396) (lf 103365905588364) (lf 103365905588364)) (node (lf 66528037642313) (lf 137455463252086) (lf 66528037642313) (lf 66528037642313)) (lf 3375481) (lf 9150548930943806783542))) (node (node (node (lf 110510650499205) (lf 17248124940) (lf 110510650499205) (lf 110510650499205)) (node (lf 4094124077) (lf 882787994900512790) (lf 4094124077) (lf 4094124077)) (lf 113643749955258445145505848) (lf 5829873768000938803216)) (node (node (lf 100615985488019) (lf 13154656324) (lf 100615985488019) (lf 100615985488019)) (node (lf 1468220762355195970) (lf 107756837699620) (lf 1468220762355195970) (lf 1468220762355195970)) (lf 3244303) (lf 819740900128636956)) (node (node (lf 160532187643941) (lf 76969169502220) (lf 160532187643941) (lf 160532187643941)) (node (lf 67626341195859) (lf 945863679390826564) (lf 67626341195859) (lf 67626341195859)) (lf 3211591) (lf 8855401018067335692328)) (node (node (lf 11879686313) (lf 945840589646282766) (lf 11879686313) (lf 11879686313)) (lf 9150666052579047833768) (lf 3383707) (lf 1080966172667232314))) (node (node (node (lf 221195) (lf 141304022384654) (lf 221195) (lf 221195)) (node (lf 1564735) (lf 9224317875248083648534) (lf 1564735) (lf 1564735)) (lf 138555311407290) (lf 9372080975723843518480)) (node (node (lf 50029725442059) (lf 17248698450) (lf 50029725442059) (lf 50029725442059)) (node (lf 1613965) (lf 15570108452) (lf 1613965) (lf 1613965)) (lf 3490073) (lf 6862945487022662680606)) (node (node (lf 57727112241189) (lf 693631313126834188) (lf 57727112241189) (lf 57727112241189)) (node (lf 6376087583) (lf 9076897070334237114436) (lf 6376087583) (lf 6376087583)) (lf 3359067) (lf 7896026214343152943150)) (node (node (lf 16376103093) (lf 4698030094) (lf 16376103093) (lf 16376103093)) (lf 16846332147) (lf 810737553593761820) (lf 9372026969911710318676))) (node (node (node (lf 9346855575561) (lf 882794047985975322) (lf 9346855575561) (lf 9346855575561)) (node (lf 516153) (lf 9076545766473557393434) (lf 516153) (lf 516153)) (lf 17114816759) (lf 837753099614896152)) (node (node (lf 1946378253) (lf 76974940848136) (lf 1946378253) (lf 1946378253)) (node (lf 133055269986450) (lf 9076680881059448520742) (lf 133055269986450) (lf 133055269986450)) (lf 3309863) (lf 837756398149779486)) (node (node (lf 7181131821) (lf 1098955282677383180) (lf 7181131821) (lf 7181131821)) (node (lf 1876131) (lf 1126035154961088582) (lf 1876131) (lf 1876131)) (lf 3178857) (lf 9150539922645040398388)) (node (node (lf 3825655833) (lf 137447141326862) (lf 3825655833) (lf 3825655833)) (lf 136905641074869) (lf 963864889196724268) (lf 725156514947497992)))) (node (node (node (node (lf 1335443) (lf 725162012774154252) (lf 1335443) (lf 1335443)) (node (lf 67623924949019) (lf 84672461881366) (lf 67623924949019) (lf 67623924949019)) (lf 136905775308983) (lf 1135009371618508858)) (node (node (lf 1237015) (lf 1125991177113255974) (lf 1237015) (lf 1237015)) (node (lf 1613893) (lf 135250265948186) (lf 1613893) (lf 1613893)) (lf 3326211) (lf 774704903854850076)) (node (node (lf 1318945) (lf 9127378952) (lf 1318945) (lf 1318945)) (node (lf 14430126230) (lf 573490) (lf 14430126230) (lf 14430126230)) (lf 3408193) (lf 7896026211044618059816)) (node (node (lf 11142112670088899641358) (lf 137448349712396) (lf 11142112670088899641358) (lf 11142112670088899641358)) (lf 1621357445551554600) (lf 3473785) (lf 9372026953419035902006))) (node (node (node (lf 92919001391241) (lf 17247272974) (lf 92919001391241) (lf 92919001391241)) (node (lf 4094074909) (lf 1098960780235522070) (lf 4094074909) (lf 4094074909)) (lf 1153058410180968632) (lf 6862900443329807499280)) (node (node (lf 963870386419859607) (lf 115459526115398) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 48933166964805) (lf 1098986069003108388) (lf 48933166964805) (lf 48933166964805)) (lf 3457297) (lf 837755298638151708)) (node (node (lf 1324087980348211239) (lf 1044912086343335948) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 12765696389844770185242) (lf 1107993268392083524) (lf 12765696389844770185242) (lf 12765696389844770185242)) (lf 3424585) (lf 9298239969427482083368)) (node (node (lf 168228903354419) (lf 3355738126) (lf 168228903354419) (lf 168228903354419)) (lf 2089201) (lf 3506559) (lf 9150666026733141884986))) (node (node (node (lf 1206988890464952330) (lf 88520752775190) (lf 1206988890464952330) (lf 1206988890464952330)) (node (lf 8523341883) (lf 9076897045045469675542) (lf 8523341883) (lf 8523341883)) (lf 14020102025499227619388) (lf 702645110793535512)) (node (node (lf 50031738740763) (lf 17248878696) (lf 50031738740763) (lf 50031738740763)) (node (lf 7583965257) (lf 16778215460) (lf 7583965257) (lf 7583965257)) (lf 3391773) (lf 6862972508620426952734)) (node (node (lf 89464347826477860678565896) (lf 9224065668171392303116) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 778329) (lf 14093533254) (lf 778329) (lf 778329)) (lf 3408225) (lf 9371783754641110941742)) (node (node (lf 30239992635415) (lf 134148203626510) (lf 30239992635415) (lf 30239992635415)) (lf 16846315731) (lf 1134996726765027356) (lf 9150666042126304673878))) (node (node (node (lf 82209907429036952849072140) (lf 1157560354500165658) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1564861) (lf 945840589646479386) (lf 1564861) (lf 1564861)) (lf 1056893) (lf 9372080980121890029592)) (node (node (lf 990895282853224588) (lf 882780298318823432) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 7852433491) (lf 9002956955159259398182) (lf 7852433491) (lf 7852433491)) (lf 3195179) (lf 9371783745845017919518)) (node (node (lf 7181033483) (lf 107761535320076) (lf 7181033483) (lf 7181033483)) (node (lf 133056343867554) (lf 9224416987425234813010) (lf 133056343867554) (lf 133056343867554)) (lf 3408241) (lf 7379535399074901999670)) (node (node (lf 3825541145) (lf 1108000964973576206) (lf 3825541145) (lf 3825541145)) (lf 134705544077493) (lf 837768497676632116) (lf 88519813136392)))) (node (node (node (node (lf 13221601413) (lf 141296639705100) (lf 13221601413) (lf 13221601413)) (node (lf 138001528610971) (lf 882787994900398102) (lf 138001528610971) (lf 138001528610971)) (lf 9372063017957968363702) (lf 117658683654230)) (node (node (lf 47832447049751) (lf 141302814277682) (lf 47832447049751) (lf 47832447049751)) (node (lf 14295834821) (lf 1044926379994693668) (lf 14295834821) (lf 14295834821)) (lf 3482023) (lf 6862999529118679597084)) (node (node (lf 270353) (lf 127552476479496) (lf 270353) (lf 270353)) (node (lf 8120901719) (lf 1098993765584617522) (lf 8120901719) (lf 8120901719)) (lf 3522881) (lf 7379535391378320605224)) (node (node (lf 3288719377) (lf 882787994900283406) (lf 3288719377) (lf 3288719377)) (lf 136904835899561) (lf 3219847) (lf 900822186095870010))) (node (node (node (lf 756688309946753156) (lf 107762944606222) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 8389107741) (lf 7748515298953851863062) (lf 8389107741) (lf 8389107741)) (lf 69827377979451) (lf 7379508356586416799760)) (node (node (lf 84628054252200188107210760) (lf 2105414) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 57729259970569) (lf 134148203790372) (lf 57729259970569) (lf 57729259970569)) (lf 3277077) (lf 9371783744745506291740)) (node (node (lf 100617059377319) (lf 675616914617319436) (lf 100617059377319) (lf 100617059377319)) (node (lf 6241869853) (lf 9076743947946906239044) (lf 6241869853) (lf 6241869853)) (lf 3162451) (lf 9372080988917983051816)) (node (node (lf 31339638579237) (lf 294926) (lf 31339638579237) (lf 31339638579237)) (lf 2089135) (lf 774708756306296856) (lf 8855401035659521736776))) (node (node (node (lf 10537246853) (lf 10805755926) (lf 10537246853) (lf 10537246853)) (node (lf 8523341871) (lf 945840589646364698) (lf 8523341871) (lf 8523341871)) (lf 139105067245789) (lf 7379454317788934766616)) (node (node (lf 102815008792731) (lf 17248977012) (lf 102815008792731) (lf 102815008792731)) (node (lf 50033618231379) (lf 882796790993535014) (lf 50033618231379) (lf 50033618231379)) (lf 3408159) (lf 7822230222052832739358)) (node (node (lf 828759099802173576) (lf 9395535884) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 106390194915959185433296928) (lf 15570108486) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3514795) (lf 9150548926545760272430)) (node (node (lf 93696104730989123407757334) (lf 13153894414) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 66528305913909) (lf 837759151492251678) (lf 1144046255204073562))) (node (node (node (lf 96767761850504) (lf 115459526115364) (lf 96767761850504) (lf 96767761850504)) (node (lf 1548465) (lf 882790194058133530) (lf 1548465) (lf 1548465)) (lf 2105597) (lf 6862900449926877265948)) (node (node (lf 34636696870927) (lf 1098953083653832712) (lf 34636696870927) (lf 34636696870927)) (node (lf 120960574963908) (lf 9076843010646034153510) (lf 120960574963908) (lf 120960574963908)) (lf 3326251) (lf 1080950779504443422)) (node (node (lf 1342130966965354506) (lf 1044912086343794700) (lf 1342130966965354506) (lf 1342130966965354506)) (node (lf 134155989721284) (lf 9076897078030818508882) (lf 134155989721284) (lf 134155989721284)) (lf 3506545) (lf 9150422830154240180278)) (node (node (lf 12416639129) (lf 1108013059601661966) (lf 12416639129) (lf 12416639129)) (lf 9150688575524852891828) (lf 98966985982004) (lf 1157532865501102088)))) (node (node (node (node (lf 40133852274697) (lf 88520081850380) (lf 40133852274697) (lf 40133852274697)) (node (lf 1126004373065261210) (lf 7231871356900223533078) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 9372058511608756486326) (lf 1144046257687216240)) (node (node (lf 118207768879251) (lf 141304022384690) (lf 118207768879251) (lf 118207768879251)) (node (lf 125908377182341) (lf 4698030116) (lf 125908377182341) (lf 125908377182341)) (lf 3178761) (lf 9371756723147742019612)) (node (node (lf 1319057) (lf 137448081276936) (lf 1319057) (lf 1319057)) (node (lf 8120901705) (lf 16375513138) (lf 8120901705) (lf 8120901705)) (lf 3260741) (lf 9371783751342576058408)) (node (node (lf 3288670225) (lf 84664811470862) (lf 3288670225) (lf 3288670225)) (lf 132506789159081) (lf 3473789) (lf 963872580879171642))) (node (node (node (lf 1812045835) (lf 1318926) (lf 1812045835) (lf 1812045835)) (node (lf 16980091067) (lf 10066903062) (lf 16980091067) (lf 16980091067)) (lf 139654890217714) (lf 900799096351686672)) (node (node (lf 1269787) (lf 137449758998598) (lf 1269787) (lf 1269787)) (node (lf 13490487432) (lf 14093533220) (lf 13490487432) (lf 13490487432)) (lf 3326231) (lf 1134992876326567964)) (node (node (lf 1384489) (lf 693631310845132812) (lf 1384489) (lf 1384489)) (node (lf 2072797) (lf 9076843027138708570180) (lf 2072797) (lf 2072797)) (lf 3293523) (lf 9372026947921477763116)) (node (node (lf 7852171301) (lf 1044926379994693646) (lf 7852171301) (lf 7852171301)) (lf 13577380161131920359472) (lf 734173611149213724) (lf 9372026963314640552008))) (node (node (node (lf 17043571204107) (lf 88521021095962) (lf 17043571204107) (lf 17043571204107)) (node (lf 12819292319) (lf 1125984577425539098) (lf 12819292319) (lf 12819292319)) (lf 14093889002893577470046) (lf 7822230218754297856024)) (node (node (lf 102265185861787) (lf 17249026170) (lf 102265185861787) (lf 102265185861787)) (node (lf 133605092925651) (lf 7748515307749944885286) (lf 133605092925651) (lf 133605092925651)) (lf 3309861) (lf 9371765731446508404766)) (node (node (lf 3959808045) (lf 76970511974412) (lf 3959808045) (lf 3959808045)) (node (lf 876611) (lf 16375513158) (lf 876611) (lf 876611)) (lf 3228003) (lf 9372062977818008420398)) (node (node (lf 1107989974287310998) (lf 115454224416782) (lf 1107989974287310998) (lf 1107989974287310998)) (lf 139104664576213) (lf 954855490918711336) (lf 9372081028500401651824))) (node (node (node (lf 14161240211) (lf 141303753916452) (lf 14161240211) (lf 14161240211)) (node (lf 2105529) (lf 1044919782925189146) (lf 2105529) (lf 2105529)) (lf 3187075) (lf 711654509071548444)) (node (node (lf 52231030431767) (lf 9002704737087451774984) (lf 52231030431767) (lf 52231030431767)) (node (lf 48934106587207) (lf 9224480013630762303526) (lf 48934106587207) (lf 48934106587207)) (lf 3277107) (lf 9372026940224896368670)) (node (node (lf 103365905588364) (lf 115458116829196) (lf 103365905588364) (lf 103365905588364)) (node (lf 2023655) (lf 9076897090125446414440) (lf 2023655) (lf 2023655)) (lf 3342709) (lf 9371846809433940754486)) (node (node (lf 16711622809) (lf 1108019656671526926) (lf 16711622809) (lf 16711622809)) (lf 69827109511255) (lf 837769597188259894) (lf 1157540562082611208))))) (node (node (node (node (node (lf 17314627594) (lf 1157559253780561928) (lf 17314627594) (lf 17314627594)) (node (lf 67624193450011) (lf 7231817313704694988822) (lf 67624193450011) (lf 67624193450011)) (lf 1684415537855774774) (lf 963872585778118714)) (node (node (lf 5704687645) (lf 1157552658723962918) (lf 5704687645) (lf 5704687645)) (node (lf 565315) (lf 115459056353306) (lf 565315) (lf 565315)) (lf 3285391) (lf 6862945485923151052828)) (node (node (lf 855771900802187414) (lf 945830694041829384) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 103367511432038939215151126) (lf 1107993268392067122) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3391803) (lf 7379508369780556333096)) (node (node (lf 1433647) (lf 9224416948942327840780) (lf 1433647) (lf 1433647)) (lf 66528037642281) (lf 3408249) (lf 9371909859828724056118))) (node (node (node (lf 92919001325701) (lf 1107974028415385612) (lf 92919001325701) (lf 92919001325701)) (node (lf 4094124061) (lf 945838390623223830) (lf 4094124061) (lf 4094124061)) (lf 113643749955257345633878072) (lf 6862891436130552741904)) (node (node (lf 118208171532435) (lf 17248583748) (lf 118208171532435) (lf 118208171532435)) (node (lf 179226167271490) (lf 945863679390810148) (lf 179226167271490) (lf 179226167271490)) (lf 3293455) (lf 9371765730346996776988)) (node (node (lf 160532187676709) (lf 882782497342078988) (lf 160532187676709) (lf 160532187676709)) (node (lf 67626341195803) (lf 1044942872669372484) (lf 67626341195803) (lf 67626341195803)) (lf 3260743) (lf 9150548923247225389096)) (node (node (lf 16174686377) (lf 1044919782924828686) (lf 16174686377) (lf 16174686377)) (lf 9150666052578913616040) (lf 3408255) (lf 1116994970223067194))) (node (node (node (lf 1155085) (lf 88520752660502) (lf 1155085) (lf 1155085)) (node (lf 4228341815) (lf 127553416003606) (lf 4228341815) (lf 4228341815)) (lf 139654823035066) (lf 5829873772398985314328)) (node (node (lf 50031738724379) (lf 1098993768604794962) (lf 50031738724379) (lf 50031738724379)) (node (lf 1810573) (lf 1108013059601661988) (lf 1810573) (lf 1810573)) (lf 3522841) (lf 756691604856963102)) (node (node (lf 57727112241161) (lf 7748326142271943819276) (lf 57727112241161) (lf 57727112241161)) (node (lf 8523604055) (lf 9224471022924181962820) (lf 8523604055) (lf 8523604055)) (lf 3391835) (lf 9150404811357684154414)) (node (node (lf 134153036562613) (lf 115454224252942) (lf 134153036562613) (lf 134153036562613)) (lf 16443662547) (lf 837759151358033948) (lf 9372081013107238862932))) (node (node (node (lf 26939175854093) (lf 88521021374490) (lf 26939175854093) (lf 26939175854093)) (node (lf 516145) (lf 9224119719063502241818) (lf 516145) (lf 516145)) (lf 1153061709118619838) (lf 7896107267041817853976)) (node (node (lf 6241361947) (lf 9076428662987640897544) (lf 6241361947) (lf 6241361947)) (node (lf 1744981) (lf 11140644902) (lf 1744981) (lf 1744981)) (lf 3326247) (lf 8855274911780210950174)) (node (node (lf 7181017099) (lf 1107962482066341900) (lf 7181017099) (lf 7181017099)) (node (lf 1990887) (lf 127557442535506) (lf 1990887) (lf 1990887)) (lf 3211625) (lf 9371900851529957670964)) (node (node (lf 8120639543) (lf 1044950569250865166) (lf 8120639543) (lf 8120639543)) (lf 139104664461525) (lf 94568939470892) (lf 1157502079175065608)))) (node (node (node (node (lf 10872832132) (lf 1157507577001721868) (lf 10872832132) (lf 10872832132)) (node (lf 8254873627) (lf 9002704744784033169430) (lf 8254873627) (lf 8254873627)) (lf 135805995245751) (lf 1144016570873266234)) (node (node (lf 30238650343447) (lf 1157562554328760358) (lf 30238650343447) (lf 30238650343447)) (node (lf 178125716103234) (lf 137449289236506) (lf 178125716103234) (lf 178125716103234)) (lf 3350935) (lf 6862972507520915324956)) (node (node (lf 270367) (lf 8560235080896750436360) (lf 270367) (lf 270367)) (node (lf 135254360342678) (lf 137447141326898) (lf 135254360342678) (lf 135254360342678)) (lf 3440961) (lf 8855256902879259574312)) (node (node (lf 11879702695) (lf 9224479999337111142412) (lf 11879702695) (lf 11879702695)) (lf 1621361843598065704) (lf 3506553) (lf 9372062982216054931510))) (node (node (node (lf 110511187435657) (lf 141298384551950) (lf 110511187435657) (lf 110511187435657)) (node (lf 8389107765) (lf 1107967979624480790) (lf 8389107765) (lf 8389107765)) (lf 2056315) (lf 7379409277394614468624)) (node (node (lf 963870386419851410) (lf 127554154201158) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 57729259987013) (lf 1107993268392067108) (lf 57729259987013) (lf 57729259987013)) (lf 3490065) (lf 8855274910680699322396)) (node (node (lf 161631296618535) (lf 9395355660) (lf 161631296618535) (lf 161631296618535)) (node (lf 1810525) (lf 1126007667170000964) (lf 1810525) (lf 1810525)) (lf 3457353) (lf 9372026945722454507560)) (node (node (lf 168229171789875) (lf 107756703219726) (lf 168229171789875) (lf 168229171789875)) (lf 17114734767) (lf 3539327) (lf 9372026955618059157562))) (node (node (node (lf 1206988891270258698) (lf 141297310908438) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 4228309039) (lf 747682203089272858) (lf 4228309039) (lf 4228309039)) (lf 114852675792889672658288700) (lf 6862900447727854010392)) (node (node (lf 50031738707979) (lf 1157559260223012968) (lf 50031738707979) (lf 50031738707979)) (node (lf 5436416017) (lf 1108019656671526948) (lf 5436416017) (lf 5436416017)) (lf 3440925) (lf 783713202621235230)) (node (node (lf 97318121824393) (lf 76969169682444) (lf 97318121824393) (lf 97318121824393)) (node (lf 778321) (lf 1098993765584617542) (lf 778321) (lf 778321)) (lf 3440993) (lf 8855337970971087274030)) (node (node (lf 65424633258023) (lf 107756837699598) (lf 65424633258023) (lf 65424633258023)) (lf 2007157) (lf 1144003926019784732) (lf 9372026971011221946454))) (node (node (node (lf 82209907429036952849072136) (lf 1157562553523453978) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1564833) (lf 1044919782925025306) (lf 1564833) (lf 1564833)) (lf 1056889) (lf 6346391615862070296604)) (node (node (lf 1302559) (lf 74771488423944) (lf 1302559) (lf 1302559)) (node (lf 7852499029) (lf 9076743931454231822374) (lf 7852499029) (lf 7852499029)) (lf 3244331) (lf 900806792933081118)) (node (node (lf 7181131787) (lf 9076680866765797359628) (lf 7181131787) (lf 7181131787)) (node (lf 16443580645) (lf 134154512400466) (lf 16443580645) (lf 16443580645)) (lf 3441009) (lf 7896044233139708969014)) (node (node (lf 8120639529) (lf 1126015363751493646) (lf 8120639529) (lf 8120639529)) (lf 9298276040563618513108) (lf 900818886352986164) (lf 1157516372826439688)))) (node (node (node (node (lf 107761535877253) (lf 747686058225090572) (lf 107761535877253) (lf 107761535877253)) (node (lf 104466222637210) (lf 945838390623109142) (lf 104466222637210) (lf 104466222637210)) (lf 9372063017957968232630) (lf 1135024764781297750)) (node (node (lf 1252047979033116695) (lf 2105394) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 13490495621) (lf 11140382756) (lf 13490495621) (lf 13490495621)) (lf 3514795) (lf 7379508363183486566428)) (node (node (lf 1319071) (lf 9076842994153359736840) (lf 1319071) (lf 1319071)) (node (lf 5973401625) (lf 1126015363751493682) (lf 5973401625) (lf 5973401625)) (lf 3547567) (lf 837761895707918376)) (node (node (lf 7583703087) (lf 82468069883918) (lf 7583703087) (lf 7583703087)) (lf 128108474212521) (lf 3375485) (lf 8855337977568157040698))) (node (node (node (lf 900812294652502148) (lf 141300398063630) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 12685107381) (lf 107762206408726) (lf 12685107381) (lf 12685107381)) (lf 68727732002907) (lf 9371765723749927010320)) (node (node (lf 101165808427158) (lf 134151224066118) (lf 101165808427158) (lf 101165808427158)) (node (lf 99135754527527676485861384) (lf 135247849635876) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 3293461) (lf 954848888949997596)) (node (node (lf 1035923583082487970) (lf 7748308127873434304524) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 6241820701) (lf 9224317900536851087428) (lf 6241820701) (lf 6241820701)) (lf 3195219) (lf 7822230229749414133804)) (node (node (lf 3557187621) (lf 135247849357326) (lf 3557187621) (lf 3557187621)) (lf 139654084739246) (lf 810737553325326360) (lf 9150548940839411433544))) (node (node (node (lf 11610988677) (lf 17248206870) (lf 11610988677) (lf 11610988677)) (node (lf 8523341855) (lf 1044919782924910618) (lf 8523341855) (lf 8523341855)) (lf 1153060609606779068) (lf 6641602569237720039448)) (node (node (lf 102814874558611) (lf 16510099574) (lf 102814874558611) (lf 102814874558611)) (node (lf 1522263958689046594) (lf 945847186716246054) (lf 1522263958689046594) (lf 1522263958689046594)) (lf 3178789) (lf 810734800385507358)) (node (node (lf 1044936280432255142) (lf 1107962482066227212) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 2105565) (lf 1099005860212703302) (lf 2105565) (lf 2105565)) (lf 3539297) (lf 9371909855430677545006)) (node (node (lf 135801968320663) (lf 1098986069003108366) (lf 135801968320663) (lf 135801968320663)) (lf 68727329169461) (lf 89620801601566) (lf 1144052852273938522))) (node (node (node (lf 792721505079361672) (lf 141302814277668) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 1548449) (lf 7748515301152875118618) (lf 1548449) (lf 1548449)) (lf 2105593) (lf 7379409283991684235292)) (node (node (lf 52228882915343) (lf 1125974681820708872) (lf 52228882915343) (lf 52228882915343)) (node (lf 134155184283858) (lf 134151559610406) (lf 134155184283858) (lf 134155184283858)) (lf 3506479) (lf 1116979577060278302)) (node (node (lf 1342130966965370890) (lf 9395814412) (lf 1342130966965370890) (lf 1342130966965370890)) (node (lf 1908967) (lf 9224480037820018114642) (lf 1908967) (lf 1908967)) (lf 3539313) (lf 9371783759039157452854)) (node (node (lf 16711622839) (lf 16375513102) (lf 16711622839) (lf 16711622839)) (lf 9298262528114529304756) (lf 1116991674574110772) (lf 88519813414920)))) (node (node (node (node (lf 40134926082057) (lf 945844441829752844) (lf 40134926082057) (lf 40134926082057)) (node (lf 137451571470490) (lf 7748380190965030502422) (lf 137451571470490) (lf 137451571470490)) (lf 2039929) (lf 1144052854756982908)) (node (node (lf 100615985504407) (lf 141300398080068) (lf 100615985504407) (lf 100615985504407)) (node (lf 1026937276696404100) (lf 127550328553508) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 3211529) (lf 6863008536317934354460)) (node (node (lf 1368227) (lf 9076897037348888281096) (lf 1368227) (lf 1368227)) (node (lf 5973286937) (lf 16509747250) (lf 5973286937) (lf 5973286937)) (lf 3293509) (lf 7896107275837910876200)) (node (node (lf 7583703081) (lf 84665750994958) (lf 7583703081) (lf 7583703081)) (lf 136904835670185) (lf 3506557) (lf 9150548933142830039098))) (node (node (node (lf 106507) (lf 2105358) (lf 106507) (lf 106507)) (node (lf 12685058221) (lf 1125982378402562070) (lf 12685058221) (lf 12685058221)) (lf 1144052860663513274) (lf 9150485859658302554128)) (node (node (lf 17044376608779) (lf 141304022384710) (lf 17044376608779) (lf 17044376608779)) (node (lf 15570903176) (lf 1098993765584617508) (lf 15570903176) (lf 15570903176)) (lf 3408153) (lf 1144000075715526684)) (node (node (lf 26940786663461) (lf 6125012663782550487052) (lf 26940786663461) (lf 26940786663461)) (node (lf 1810589) (lf 9224416979728653418564) (lf 1810589) (lf 1810589)) (lf 3342675) (lf 9372080991117006307372)) (node (node (lf 12617973941) (lf 11140382734) (lf 12617973941) (lf 12617973941)) (lf 13577380161131920359472) (lf 711654507528044572) (lf 9298276015816687157320))) (node (node (node (lf 25840603766799) (lf 84665751052314) (lf 25840603766799) (lf 25840603766799)) (node (lf 17114325175) (lf 747682203894595610) (lf 17114325175) (lf 17114325175)) (lf 115457138711704186634616894) (lf 7896026202248525037592)) (node (node (lf 102265051635858) (lf 1157562559697469558) (lf 102265051635858) (lf 102265051635858)) (node (lf 133055269994707) (lf 8560172046994641551398) (lf 133055269994707) (lf 133055269994707)) (lf 3326245) (lf 7379535385880762466334)) (node (node (lf 3154485259) (lf 945832893065084940) (lf 3154485259) (lf 3154485259)) (node (lf 23757406274) (lf 16509747270) (lf 23757406274) (lf 23757406274)) (lf 3260771) (lf 9371765743541136310324)) (node (node (lf 9076653869361651826838) (lf 127550328717326) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 139104664576181) (lf 810742501865848876) (lf 9372081032898448162936))) (node (node (node (lf 115459056910483) (lf 141298384650278) (lf 115459056910483) (lf 115459056910483)) (node (lf 1450145) (lf 10335338522) (lf 1450145) (lf 1450145)) (lf 3195139) (lf 8855148809891132719132)) (node (node (lf 86441664234464075638292494) (lf 882780298319003656) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 65426781003847) (lf 107756837699634) (lf 65426781003847) (lf 65426781003847)) (lf 3309875) (lf 9372080983420424912926)) (node (node (lf 12617908397) (lf 9002956940865608237068) (lf 12617908397) (lf 12617908397)) (node (lf 1892519) (lf 9224480049914646020200) (lf 1892519) (lf 1892519)) (lf 3211639) (lf 7896161326730020814902)) (node (node (lf 1531963) (lf 1126034055449444366) (lf 1531963) (lf 1531963)) (lf 69827109511223) (lf 100066497609782) (lf 1044923633363648520))))) (node (node (node (node (node (lf 1204357) (lf 1125988426656464904) (lf 1204357) (lf 1204357)) (node (lf 3959840795) (lf 693636810684973078) (lf 3959840795) (lf 3959840795)) (lf 140204444672215) (lf 102265520865338)) (node (node (lf 151738242203672) (lf 17248337958) (lf 151738242203672) (lf 151738242203672)) (node (lf 581699) (lf 9224317877447106904090) (lf 581699) (lf 581699)) (lf 3293443) (lf 7379454319987958022172)) (node (node (lf 104464343359642) (lf 9127215112) (lf 104464343359642) (lf 104464343359642)) (node (lf 135804116164759) (lf 1126007667169984562) (lf 135804116164759) (lf 135804116164759)) (lf 3350935) (lf 6863008542915004121128)) (node (node (lf 4228243495) (lf 134149814779916) (lf 4228243495) (lf 4228243495)) (lf 62129453998121) (lf 3424633) (lf 1144014369366687798))) (node (node (node (lf 110511187370117) (lf 141297310679054) (lf 110511187370117) (lf 110511187370117)) (node (lf 8389107771) (lf 1044917583901769750) (lf 8389107771) (lf 8389107771)) (lf 1153058410315284664) (lf 7379400270195359711248)) (node (node (lf 118209782210711) (lf 1157559257807093828) (lf 118209782210711) (lf 118209782210711)) (node (lf 1646665) (lf 1044942872669356068) (lf 1646665) (lf 1646665)) (lf 3408145) (lf 7379535384781250838556)) (node (node (lf 1368103) (lf 76970511679500) (lf 1368103) (lf 1368103)) (node (lf 67626072694811) (lf 13153910852) (lf 67626072694811) (lf 67626072694811)) (lf 3293511) (lf 1116985074618417192)) (node (node (lf 32439284441139) (lf 10334978062) (lf 32439284441139) (lf 32439284441139)) (lf 1007723) (lf 3441023) (lf 1135009369000984634))) (node (node (node (lf 24740957888523) (lf 141297310793750) (lf 24740957888523) (lf 24740957888523)) (node (lf 4228341807) (lf 134150485868566) (lf 4228341807) (lf 4228341807)) (lf 2072701) (lf 6862891440528599253016)) (node (node (lf 32437673615371) (lf 1108000967859552338) (lf 32437673615371) (lf 32437673615371)) (node (lf 14832672909) (lf 16375513124) (lf 14832672909) (lf 14832672909)) (lf 3244315) (lf 6862963501421172195358)) (node (node (lf 57727112224777) (lf 84671790792716) (lf 57727112224777) (lf 57727112224777)) (node (lf 6376054815) (lf 9224480030123436720196) (lf 6376054815) (lf 6376054815)) (lf 3318163) (lf 837765194242801710)) (node (node (lf 1499191) (lf 127550328553486) (lf 1499191) (lf 1499191)) (lf 16846348531) (lf 837755297094647836) (lf 1135024762163773526))) (node (node (node (lf 44531361898509) (lf 141297579507738) (lf 44531361898509) (lf 44531361898509)) (node (lf 1056831) (lf 882790193923768346) (lf 1056831) (lf 1056831)) (lf 2105473) (lf 900803494398197784)) (node (node (lf 85837127663781805736280076) (lf 693629111150690312) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 64327135158341) (lf 1125991174495584294) (lf 64327135158341) (lf 64327135158341)) (lf 3522857) (lf 9150422816960100646942)) (node (node (lf 3959808011) (lf 1125976880844259340) (lf 3959808011) (lf 3959808011)) (node (lf 1892515) (lf 9003056058540317540434) (lf 1892515) (lf 1892515)) (lf 3309929) (lf 9372026952319524274228)) (node (node (lf 3825639449) (lf 14093533198) (lf 3825639449) (lf 3825639449)) (lf 139104664461493) (lf 1135001675037114412) (lf 88519812956168)))) (node (node (node (node (lf 9463472261) (lf 725164211797442572) (lf 9463472261) (lf 9463472261)) (node (lf 94905178124558541550665754) (lf 9224065673668950442006) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 140204310192311) (lf 116559172026452)) (node (node (lf 47830836387863) (lf 107762944606258) (lf 47830836387863) (lf 47830836387863)) (node (lf 1459212463588810818) (lf 882796790993436708) (lf 1459212463588810818) (lf 1459212463588810818)) (lf 3416479) (lf 7379481341585722294300)) (node (node (lf 270365) (lf 115457848393736) (lf 270365) (lf 270365)) (node (lf 16510541974) (lf 1044950569250865202) (lf 16510541974) (lf 16510541974)) (lf 3473729) (lf 9150404808059149271080)) (node (node (lf 12819226791) (lf 82465788182542) (lf 12819226791) (lf 12819226791)) (lf 132506789404873) (lf 3539321) (lf 9372080996614564446262))) (node (node (node (lf 110512261177481) (lf 10804936718) (lf 110512261177481) (lf 110512261177481)) (node (lf 4094009373) (lf 1125982378402398230) (lf 4094009373) (lf 4094009373)) (lf 69827377979499) (lf 7895918111459421437968)) (node (node (lf 1253401) (lf 141302814277702) (lf 1253401) (lf 1253401)) (node (lf 40136939708425) (lf 115454224416804) (lf 40136939708425) (lf 40136939708425)) (lf 3522833) (lf 9150422815860589019164)) (node (node (lf 161631833489447) (lf 1098955282677088268) (lf 161631833489447) (lf 161631833489447)) (node (lf 6241869909) (lf 8560235113882099269700) (lf 6241869909) (lf 6241869909)) (lf 3490121) (lf 9298275998224501112872)) (node (node (lf 168229171806259) (lf 4697915406) (lf 168229171806259) (lf 168229171806259)) (lf 1974447) (lf 94568939282476) (lf 9372062984415078187066))) (node (node (node (lf 86321394720901) (lf 882794047717539862) (lf 86321394720901) (lf 86321394720901)) (node (lf 4228309023) (lf 882790193923653658) (lf 4228309023) (lf 4228309023)) (lf 14020102025499227422780) (lf 7379409281792660979736)) (node (node (lf 10404369013426501148682) (lf 1157560359734657128) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 7583965201) (lf 1126034055449444388) (lf 7583965201) (lf 7583965201)) (lf 3490077) (lf 6862999530218191224862)) (node (node (lf 101716168335497) (lf 76970511859724) (lf 101716168335497) (lf 101716168335497)) (node (lf 761945) (lf 1108000964973576262) (lf 761945) (lf 761945)) (lf 3473761) (lf 9150485876150976970798)) (node (node (lf 65424633258007) (lf 945863679390810126) (lf 65424633258007) (lf 65424633258007)) (lf 68727597867093) (lf 774708756708950046) (lf 9298276023513268551766))) (node (node (node (lf 82209907429036952849055752) (lf 107762944606244) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 2105535) (lf 10335174682) (lf 2105535) (lf 2105535)) (lf 1056881) (lf 6420178592157042720796)) (node (node (lf 17044242358287) (lf 945830694041534472) (lf 17044242358287) (lf 17044242358287)) (node (lf 7852433477) (lf 9224317884044176670758) (lf 7852433477) (lf 7852433477)) (lf 3260715) (lf 954849988461625374)) (node (node (lf 1342104577880981514) (lf 9224254819355742208012) (lf 1342104577880981514) (lf 1342104577880981514)) (node (lf 15638241477) (lf 135254024044626) (lf 15638241477) (lf 15638241477)) (lf 3457393) (lf 837769592289312822)) (node (node (lf 8120639513) (lf 15570108430) (lf 8120639513) (lf 8120639513)) (lf 9298276040563618513076) (lf 954862087988478004) (lf 88519813251080)))) (node (node (node (node (lf 1122313) (lf 88520081686540) (lf 1122313) (lf 1122313)) (node (lf 137451705696443) (lf 10066624534) (lf 137451705696443) (lf 137451705696443)) (lf 9150697582724241866934) (lf 138549404860506)) (node (node (lf 87421443301523) (lf 141303619682354) (lf 87421443301523) (lf 87421443301523)) (node (lf 15369674949) (lf 1098969576328445988) (lf 15369674949) (lf 15369674949)) (lf 3547567) (lf 7822230220953321111580)) (node (node (lf 1319069) (lf 134149546344456) (lf 1319069) (lf 1319069)) (node (lf 8120901717) (lf 15570108466) (lf 8120901717) (lf 8120901717)) (lf 3178821) (lf 8855274917277769089064)) (node (node (lf 3288702993) (lf 945838390622994446) (lf 3288702993) (lf 3288702993)) (lf 136905372803273) (lf 3391869) (lf 9150485882748046737466))) (node (node (node (lf 900812294652559497) (lf 17247551502) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 12685107373) (lf 9224254824853300346902) (lf 12685107373) (lf 12685107373)) (lf 68727731871803) (lf 837748701568385040)) (node (node (lf 828750302635278472) (lf 141303619682374) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 128106595131529) (lf 137447141326884) (lf 128106595131529) (lf 128106595131529)) (lf 3326229) (lf 1080949679992815644)) (node (node (lf 1035927981128999074) (lf 8559964867118130970636) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 8389369885) (lf 127556503011396) (lf 8389369885) (lf 8389369885)) (lf 3227987) (lf 9371765739143089799212)) (node (node (lf 64324987412517) (lf 137447141048334) (lf 64324987412517) (lf 64324987412517)) (lf 1657395039200673840) (lf 837759151089598488) (lf 1117002666804461640))) (node (node (node (lf 11611119757) (lf 1157560354231730198) (lf 11611119757) (lf 11611119757)) (node (lf 12819325087) (lf 10335059994) (lf 12819325087) (lf 12819325087)) (lf 1153060609204125884) (lf 7379472332187444281368)) (node (node (lf 837756402579759250) (lf 17248993398) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1522266157712302146) (lf 11140481062) (lf 1522266157712302146) (lf 1522266157712302146)) (lf 3195173) (lf 6863008537417445982238)) (node (node (lf 8560118009301034123400) (lf 91268860657676) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1810593) (lf 1108013059601662022) (lf 1810593) (lf 1810593)) (lf 3162467) (lf 9150666020136072118318)) (node (node (lf 855785096552431766) (lf 1107993268392067086) (lf 855785096552431766) (lf 855785096552431766)) (lf 1675405039931916340) (lf 1134996726899245086) (lf 9298276037806919712880))) (node (node (node (lf 10403111059) (lf 134151224066084) (lf 10403111059) (lf 10403111059)) (node (lf 2105533) (lf 107762474844186) (lf 2105533) (lf 2105533)) (lf 2105585) (lf 7822131141761518780444)) (node (node (lf 52231030431771) (lf 693629111821877256) (lf 52231030431771) (lf 52231030431771)) (node (lf 134155184283844) (lf 135251071254566) (lf 134155184283844) (lf 134155184283844)) (lf 3162419) (lf 1134993975838195742)) (node (node (lf 1417261) (lf 1125976880844423180) (lf 1417261) (lf 1417261)) (node (lf 16577798375) (lf 134155988795496) (lf 16577798375) (lf 16577798375)) (lf 3178869) (lf 8855337975369133785142)) (node (node (lf 16711622837) (lf 16509747214) (lf 16711622837) (lf 16711622837)) (lf 9298276040562678857908) (lf 1135006073083625524) (lf 141296371548168)))) (node (node (node (node (lf 1188989886728962057) (lf 1157552656979132428) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 137451705688218) (lf 8560036930209727168534) (lf 137451705688218) (lf 137451705688218)) (lf 66528440393833) (lf 7379382255796850196496)) (node (node (lf 118208171548823) (lf 1044942876494856260) (lf 118208171548823) (lf 118208171548823)) (node (lf 1468220762355195970) (lf 409636) (lf 1468220762355195970) (lf 1468220762355195970)) (lf 3244301) (lf 7379517370382741323804)) (node (node (lf 29140078370853) (lf 693631310173945868) (lf 29140078370853) (lf 29140078370853)) (node (lf 8120901657) (lf 16778215474) (lf 8120901657) (lf 8120901657)) (lf 3342661) (lf 900812290491220008)) (node (node (lf 7583703057) (lf 882790193923571726) (lf 7583703057) (lf 7583703057)) (lf 9150666052579048063176) (lf 3539325) (lf 9298122885732774887482))) (node (node (node (lf 1812062219) (lf 134151224066062) (lf 1812062219) (lf 1812062219)) (node (lf 12685058205) (lf 8560235088593331830806) (lf 12685058205) (lf 12685058205)) (lf 1144052860663513274) (lf 9298059812248247402512)) (node (node (lf 32437673631771) (lf 1044950573076250706) (lf 32437673631771) (lf 32437673631771)) (node (lf 127556839309448) (lf 1108000964973576228) (lf 127556839309448) (lf 127556839309448)) (lf 3424537) (lf 9372026939125384740892)) (node (node (lf 31338833174565) (lf 693631311784656908) (lf 31338833174565) (lf 31338833174565)) (node (lf 6376087639) (lf 134153572876356) (lf 6376087639) (lf 6376087639)) (lf 3359063) (lf 7379508373079091216430)) (node (node (lf 134153036562613) (lf 1125991174495322126) (lf 134153036562613) (lf 134153036562613)) (lf 140753663492272) (lf 756694358065217564) (lf 9372062992111659581512))) (node (node (node (lf 1215997189231337482) (lf 84671052791834) (lf 1215997189231337482) (lf 1215997189231337482)) (node (lf 17114325151) (lf 91269800181786) (lf 17114325151) (lf 17114325151)) (lf 14093889002893577273406) (lf 9371765728147973521432)) (node (node (lf 102265185853586) (lf 630578715562180616) (lf 102265185853586) (lf 102265185853586)) (node (lf 1089988771796639890) (lf 107763280150566) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 3162407) (lf 7822257243650597011486)) (node (node (lf 7181033517) (lf 1044912086343630860) (lf 7181033517) (lf 7181033517)) (node (lf 1892581) (lf 16778215494) (lf 1892581) (lf 1892581)) (lf 3309923) (lf 7379535397975390371892)) (node (node (lf 1515577) (lf 573454) (lf 1515577) (lf 1515577)) (lf 139104933028053) (lf 837764099630121004) (lf 141302814277665))) (node (node (node (lf 3557007385) (lf 882796797234806822) (lf 3557007385) (lf 3557007385)) (node (lf 2105521) (lf 1098962979258941466) (lf 2105521) (lf 2105521)) (lf 3219847) (lf 9150296715071022415900)) (node (node (lf 86441664369572614550798358) (lf 945830694041714696) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 47834326425623) (lf 945863679390810162) (lf 47834326425623) (lf 47834326425623)) (lf 3326259) (lf 7379481348182792060968)) (node (node (lf 11812577420) (lf 9076743917160580661260) (lf 11812577420) (lf 11812577420)) (node (lf 16577781927) (lf 135256305746036) (lf 16577781927) (lf 16577781927)) (lf 3252619) (lf 9371900852629469298742)) (node (node (lf 67624059232283) (lf 693636808403271702) (lf 67624059232283) (lf 67624059232283)) (lf 66528440148023) (lf 1144014371850010678) (lf 1157552656710696968))))) (node (node (node (node (node (lf 1335429) (lf 88520081391628) (lf 1335429) (lf 1335429)) (node (lf 8254873651) (lf 8559982887014198624278) (lf 8254873651) (lf 8254873651)) (lf 140204444672183) (lf 102260621729850)) (node (node (lf 151738242203676) (lf 1157560355305472038) (lf 151738242203676) (lf 151738242203676)) (node (lf 680003) (lf 127553684439066) (lf 680003) (lf 680003)) (lf 3318163) (lf 6641602571436743295004)) (node (node (lf 104464343359638) (lf 107761266884616) (lf 104464343359638) (lf 104464343359638)) (node (lf 16510542034) (lf 127550328717362) (lf 16510542034) (lf 16510542034)) (lf 3375425) (lf 7379517376979811090472)) (node (node (lf 3154436111) (lf 135249326424076) (lf 3154436111) (lf 3154436111)) (lf 66527500509225) (lf 3449251) (lf 9150666024534118629430))) (node (node (node (lf 110512261111941) (lf 10804822030) (lf 110512261111941) (lf 110512261111941)) (node (lf 4094074925) (lf 10066739222) (lf 4094074925) (lf 4094074925)) (lf 1153058410315186360) (lf 702640712747024400)) (node (node (lf 819742003801809042) (lf 1157562556342026308) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 44535120453701) (lf 13153894436) (lf 44535120453701) (lf 44535120453701)) (lf 3440913) (lf 7822257242551085383708)) (node (node (lf 30239724216359) (lf 945832893064790028) (lf 30239724216359) (lf 30239724216359)) (node (lf 12765696389844770185298) (lf 1098986069003124804) (lf 12765696389844770185298) (lf 12765696389844770185298)) (lf 3342663) (lf 9150666016837537234984)) (node (node (lf 1378133375436881971) (lf 1098962979258581006) (lf 1378133375436881971) (lf 1378133375436881971)) (lf 17114734823) (lf 3473791) (lf 1144016568389943354))) (node (node (node (lf 24740957921293) (lf 1157516373765963798) (lf 24740957921293) (lf 24740957921293)) (node (lf 4228341791) (lf 135249997512726) (lf 4228341791) (lf 4228341791)) (lf 68727732084797) (lf 7379400274593406222360)) (node (node (lf 50029859659787) (lf 1157562557281550418) (lf 50029859659787) (lf 50029859659787)) (node (lf 14765555852) (lf 16509747236) (lf 14765555852) (lf 14765555852)) (lf 3375389) (lf 774706003366477854)) (node (node (lf 57727649128457) (lf 9002704739286475030540) (lf 57727649128457) (lf 57727649128457)) (node (lf 8523603999) (lf 1044950569250865222) (lf 8523603999) (lf 8523603999)) (lf 3375457) (lf 9297996778346138517550)) (node (node (lf 34638307680295) (lf 409614) (lf 34638307680295) (lf 34638307680295)) (lf 16577880275) (lf 89620667383836) (lf 1144031961552732246))) (node (node (node (lf 26939175854089) (lf 10805788698) (lf 26939175854089) (lf 26939175854089)) (node (lf 96718788214909369626001440) (lf 84667093368858) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 1056895) (lf 9372026936926361485336)) (node (node (lf 990895282853224602) (lf 74770146246664) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 5704933445) (lf 115459861659686) (lf 5704933445) (lf 5704933445)) (lf 3162411) (lf 9297996769550045495326)) (node (node (lf 7181131823) (lf 8560172032700990390284) (lf 7181131823) (lf 7181131823)) (node (lf 1990819) (lf 9076843034835289964626) (lf 1990819) (lf 1990819)) (lf 3285391) (lf 9372080995515052818484)) (node (node (lf 8120639541) (lf 1098993765584617486) (lf 8120639541) (lf 8120639541)) (lf 139104664330421) (lf 819754099167117364) (lf 725164211529007112)))) (node (node (node (node (lf 13221568645) (lf 88520081571852) (lf 13221568645) (lf 13221568645)) (node (lf 138001394393243) (lf 82466727821334) (lf 138001394393243) (lf 138001394393243)) (lf 9372063017957968363734) (lf 1135023665269669972)) (node (node (lf 47832447000599) (lf 115459526115378) (lf 47832447000599) (lf 47832447000599)) (node (lf 178126521409602) (lf 945847186716147748) (lf 178126521409602) (lf 178126521409602)) (lf 3449251) (lf 783712103109607452)) (node (node (lf 270361) (lf 9002956938666584981512) (lf 270361) (lf 270361)) (node (lf 5973401685) (lf 14093533234) (lf 5973401685) (lf 5973401685)) (lf 3506497) (lf 9371765736944066543656)) (node (node (lf 104465417232550) (lf 82466727706638) (lf 104465417232550) (lf 104465417232550)) (lf 128108608430249) (lf 3187075) (lf 7896107285733515526202))) (node (node (node (lf 110512261243017) (lf 17247387662) (lf 110512261243017) (lf 110512261243017)) (node (lf 8389107757) (lf 882787995034877974) (lf 8389107757) (lf 8389107757)) (lf 69827377979483) (lf 711647912001781776)) (node (node (lf 1677910025) (lf 1318982) (lf 1677910025) (lf 1677910025)) (node (lf 57729259986953) (lf 573476) (lf 57729259986953) (lf 57729259986953)) (lf 3178773) (lf 9297996768450533867548)) (node (node (lf 161631833538599) (lf 5682272791614206427148) (lf 161631833538599) (lf 161631833538599)) (node (lf 8389369947) (lf 115461874925636) (lf 8389369947) (lf 8389369947)) (lf 3539273) (lf 9372062974519473537064)) (node (node (lf 1482805) (lf 115454224138254) (lf 1482805) (lf 1482805)) (lf 2089191) (lf 810737552788455440) (lf 9372080998813587701818))) (node (node (node (lf 10537279629) (lf 1157552657650221078) (lf 10537279629) (lf 10537279629)) (node (lf 4228243487) (lf 84667093254170) (lf 4228243487) (lf 4228243487)) (lf 14020102025498824769596) (lf 711652310048292888)) (node (node (lf 87421711769747) (lf 1157562558757945448) (lf 87421711769747) (lf 87421711769747)) (node (lf 1728595) (lf 1126035154961088548) (lf 1728595) (lf 1728595)) (lf 3359007) (lf 7379508364282998194206)) (node (node (lf 128104447402121) (lf 945832893064970252) (lf 128104447402121) (lf 128104447402121)) (node (lf 1056857) (lf 1126015363751493702) (lf 1056857) (lf 1056857)) (lf 3490145) (lf 8855401021365870575662)) (node (node (lf 65424633159703) (lf 1044942872669356046) (lf 65424633159703) (lf 65424633159703)) (lf 68727597867061) (lf 810737553727979550) (lf 9372081014206750490710))) (node (node (node (lf 96767761850508) (lf 10805100580) (lf 96767761850508) (lf 96767761850508)) (node (lf 1548473) (lf 1125984577425653786) (lf 1548473) (lf 1548473)) (lf 2105599) (lf 6641539521041959993372)) (node (node (lf 34636696870935) (lf 9126920200) (lf 34636696870935) (lf 34636696870935)) (node (lf 134704470319301) (lf 127554489745446) (lf 134704470319301) (lf 134704470319301)) (lf 3309867) (lf 963857187716382750)) (node (node (lf 1342130966965370924) (lf 945832893065248780) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 16443547845) (lf 137453047332946) (lf 16443547845) (lf 16443547845)) (lf 3482023) (lf 8855274924974350483510)) (node (node (lf 12416639145) (lf 1099005860212703246) (lf 12416639145) (lf 12416639145)) (lf 9298276040563618382004) (lf 963869287243235380) (lf 882794046778015752)))) (node (node (node (node (lf 22541666230281) (lf 882794047046451212) (lf 22541666230281) (lf 22541666230281)) (node (lf 1126004373065261210) (lf 1125982378402283542) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 9372063017957162926262) (lf 139648916504666)) (node (node (lf 100615582834835) (lf 141303753916466) (lf 100615582834835) (lf 100615582834835)) (node (lf 14295801989) (lf 107756703334436) (lf 14295801989) (lf 14295801989)) (lf 3383707) (lf 810733700873879580)) (node (node (lf 1319065) (lf 135249057988616) (lf 1319065) (lf 1319065)) (node (lf 5973385241) (lf 1108013059601662002) (lf 5973385241) (lf 5973385241)) (lf 3195205) (lf 9150422822457658785832)) (node (node (lf 7583703085) (lf 10066509838) (lf 7583703085) (lf 7583703085)) (lf 136905372803241) (lf 3416479) (lf 954865381624414266))) (node (node (node (lf 1006739467) (lf 141302814277646) (lf 1006739467) (lf 1006739467)) (node (lf 12685107357) (lf 945838390623387670) (lf 12685107357) (lf 12685107357)) (lf 69827243499579) (lf 7822320286348798918672)) (node (node (lf 101165808427144) (lf 141303753916486) (lf 101165808427144) (lf 101165808427144)) (node (lf 15570903236) (lf 1044950569250865188) (lf 15570903236) (lf 15570903236)) (lf 3211543) (lf 1116978477548650524)) (node (node (lf 1035927981531652258) (lf 82472767504396) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1810645) (lf 9003056050843736145988) (lf 1810645) (lf 1810645)) (lf 3277139) (lf 837764094731173932)) (node (node (lf 7852171315) (lf 945847186716147726) (lf 7852171315) (lf 7852171315)) (lf 1657395039200477232) (lf 900803493190197272) (lf 9298239987019668127816))) (node (node (node (lf 774704907479523460) (lf 1125988427595989014) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 17114325179) (lf 1098962979258662938) (lf 17114325179) (lf 17114325179)) (lf 2089087) (lf 7379508360984463310872)) (node (node (lf 86871888846994) (lf 16778535034) (lf 86871888846994) (lf 86871888846994)) (node (lf 1522266157846519874) (lf 882796791127900198) (lf 1522266157846519874) (lf 1522266157846519874)) (lf 3260709) (lf 819741999640264734)) (node (node (lf 1044936280432255112) (lf 882782497342373900) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 17181671584) (lf 1126027458379579462) (lf 17181671584) (lf 17181671584)) (lf 3195235) (lf 9372026949020989390894)) (node (node (lf 1107989974287311014) (lf 1126007667169984526) (lf 1107989974287311014) (lf 1107989974287311014)) (lf 1675407238955171892) (lf 810740302842593320) (lf 9372063014101892137072))) (node (node (node (lf 14161207443) (lf 141303619682340) (lf 14161207443) (lf 14161207443)) (node (lf 1515681) (lf 945840589646643226) (lf 1515681) (lf 1515681)) (lf 3162371) (lf 7895918118056491204636)) (node (node (lf 52228882882575) (lf 8559982879317617229832) (lf 52228882882575) (lf 52228882882575)) (node (lf 1761367) (lf 137450094542886) (lf 1761367) (lf 1761367)) (lf 3195187) (lf 1144001175227154462)) (node (node (lf 3020201997) (lf 8560235083095773691916) (lf 3020201997) (lf 3020201997)) (node (lf 15638257831) (lf 135255500439656) (lf 15638257831) (lf 15638257831)) (lf 3277173) (lf 9150485880549023481910)) (node (node (lf 16711622825) (lf 16778215438) (lf 16711622825) (lf 16711622825)) (lf 2023543) (lf 1144013272338382900) (lf 945844441561317384)))) (node (node (node (node (lf 92918464454789) (lf 9395511308) (lf 92918464454789) (lf 92918464454789)) (node (lf 4094124085) (lf 9224119716864478986262) (lf 4094124085) (lf 4094124085)) (lf 113643749955258445950812216) (lf 7895891089861657165840)) (node (node (lf 118209782161559) (lf 1157552660737228868) (lf 118209782161559) (lf 118209782161559)) (node (lf 179225227747394) (lf 134148203626532) (lf 179225227747394) (lf 179225227747394)) (lf 3211535) (lf 7896026204447548293148)) (node (node (lf 160531650773029) (lf 76968229978124) (lf 160531650773029) (lf 160531650773029)) (node (lf 67626206978075) (lf 1126035154961088562) (lf 67626206978075) (lf 67626206978075)) (lf 3162439) (lf 9371846801737359360040)) (node (node (lf 11879702697) (lf 84667093172238) (lf 11879702697) (lf 11879702697)) (lf 9150666052579048063144) (lf 3359103) (lf 9371909862027747311674))) (node (node (node (lf 122891) (lf 141303753916430) (lf 122891) (lf 122891)) (node (lf 16980091037) (lf 115458787917846) (lf 16980091037) (lf 16980091037)) (lf 139654890217658) (lf 9372026932528314974224)) (node (node (lf 50029859676187) (lf 14094180434) (lf 50029859676187) (lf 50029859676187)) (node (lf 1810629) (lf 1126015363751493668) (lf 1810629) (lf 1810629)) (lf 3473689) (lf 9372080982320913285148)) (node (node (lf 22542605918217) (lf 7231817308207136849932) (lf 22542605918217) (lf 22542605918217)) (node (lf 8523604059) (lf 137452107808836) (lf 8523604059) (lf 8523604059)) (lf 3424599) (lf 6863008546213539004462)) (node (node (lf 16376070325) (lf 107756703334414) (lf 16376070325) (lf 16376070325)) (lf 16577896691) (lf 774708756574732316) (lf 9372081006510169096264))) (node (node (node (lf 1215997190170861578) (lf 141297579343898) (lf 1215997190170861578) (lf 1215997190170861578)) (node (lf 516157) (lf 9002758790178584969242) (lf 516157) (lf 516157)) (lf 14093889002893308837950) (lf 7379535382582227583000)) (node (node (lf 1286173) (lf 630578717978099720) (lf 1286173) (lf 1286173)) (node (lf 133055135768722) (lf 9002893904764476096550) (lf 133055135768722) (lf 133055135768722)) (lf 3211559) (lf 7896044219945569435678)) (node (node (lf 3959791627) (lf 9395650572) (lf 3959791627) (lf 3959791627)) (node (lf 1990885) (lf 1126034055449444422) (lf 1990885) (lf 1990885)) (lf 3342691) (lf 837768492777685044)) (node (node (lf 3825655861) (lf 134148203790350) (lf 3825655861) (lf 3825655861)) (lf 139104933028021) (lf 954857689941966892) (lf 137449759055994))) (node (node (node (lf 5704491033) (lf 141298384814118) (lf 5704491033) (lf 5704491033)) (node (lf 2105505) (lf 1125984577425817626) (lf 2105505) (lf 2105505)) (lf 3227907) (lf 9297870667660967264284)) (node (node (lf 86441664369572614550798350) (lf 9127100424) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 65426781003799) (lf 1044942872669356082) (lf 65426781003799) (lf 65426781003799)) (lf 3359031) (lf 8855220874082240544808)) (node (node (lf 12617883788) (lf 127552744914956) (lf 12617883788) (lf 12617883788)) (node (lf 1908841) (lf 137455329034356) (lf 1908841) (lf 1908841)) (lf 3309943) (lf 8855401025763917086774)) (node (node (lf 4228341811) (lf 6125012669280108625942) (lf 4228341811) (lf 4228341811)) (lf 69826975031351) (lf 1144014369366499382) (lf 17248092168))))))
set_option maxRecDepth 524288 in
private def p18260 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1fd63f8847508de186400547f184fe09e400680b68f170d4c13f82750f1201d4073478984fe09e4059478590060ab44524773849a099a387c3cf18110eee38783bb11360abc44f471f88ea11bc38f83810ee51c7e23a846f0e3e1ee23c1c5a1099d13de27b857b8b2215ea3bec47308e20d841b383ec8e1f0eec158870e8ef322c446082fb11a91dce1c3872a80371cc41c0801a8e3f0e0c38f475b8612103a39ac47308e211bc3ed83fd0f9d1c3e15688ac8db311d423983a108de1f5c333872b0f720e1c00dc01b0ff91a8e44b8bab110d1a6623a847304fa09e40a882b906ee0e7232ec27904ea06ea319c28f0bff300409045fd88ea11cc1bb814f073d12b624a84ac853b0a745c3835a8ad711cc238835307da0e4c1e182f08ad309fc13e802d00e515562c484228a1b145414744a58aaa0d6a248c4910ad9123e13c827507eb0f2c0e143ef84fa09d4005800d03010e8e23a8473073e00bc1ce43a187460d741d043bb8fea1fc415587fc876b108c15985890ade14aa1c9c3f506be0fba1c7c08100fe1a620cbc00d0015054e13e827902a5034e03b800a80ab015423784730f1611c43c6827904ea034c468405588de11d43c484730f1601543bc8381059211c43c6846507960a4c39a8197045e0eec2b4848d0b2a113c1978784852709f413a817a81a70f3c3ad405580aa005423a847306a6034c1498291057a2edc1cf836b05e90a4e238846f0f1a11cc3c5877d079a11d43c480d30e1e0e0c46488d106d60e3a069c055002a11bc2fe835304fe09e413a80d306fe0af414882930efa02dc32e807f015e1a8c42980e701f301d400540d381a62344464839301f20e3e237847308e20fac1df83c311aa2304458830705f61e0a07cc8c907260e3c06988d108de17f41a9829105e20f0c1b440d388de11cc3c584710f1a0d4c1e583cd0efa0a4417a405588de11cc3c584750f1209f413c83b506fe0e0c387815708de11d43c484730f160ed41c1870f005a18cc017865d004e304c60780551042034c39a804717fa1a8a069c27d04ea060202ac46f08ea1e2416684730f160c7408784710f1a17f4232835304fe09d4021806d094a129c254848d091e12442648595097a14342a680b101f21a8c02a80e70e6a002c03c80d3045e2f144498773040e112207cc08908e211bc3c6846504fe09b419a823106a2039413380f90172040c36c43b588de11cc3c584750f1211c43c684650ffe303c1da856b091e161460985ff0efa0f3418a84228bff11bc239878b0ffe304c46482b5114622c415285ff05c6304418882a1051a30565cd851e982707ac0f6870f005e1972608c7ff11920ad423784750f12303c1da856b091e1614239878b08ca0d4c21183cb05e90ed623784750f1211941da4c0f83360674387802d0c6530360ce82cd00d9302e0ce82cd07753026115844e978b11bc239878b08e21e341a983cb079a2f12603c583180b165c2ca4c038a3a136c0914c0189b2146e2a2851a8eb7070c3ad4895912a06cc43b4be597ca160a5ffc28b0a2b0d6c28a858f0aa92ff61a9827f04ea03a229bc27504da2f2c10b4481800614dc2b3848097bb004400682bc8933163c24c44e389c62f741504bfb80f2002a5fcc1b902452fde237835697eb11bc1d94bf381a6002a3c7c35108b613142a347698ed202443c74bf187820da25f7c2910571167e1e281d8877b11d41de45078a12099a20bc50704cd104e2098363082d153e24a85528a6b123c2c244938926153c1a845078a0e13162d0859e896f164425b40cd819a14d42be84c497db0db414d4811873610a2407c811101e0a020bcc1a1047605e25f5c3c506d12b461028ad089db159c27640b5822e02d25f4c37906d12f9e2be84a0883311841bc841888bf119c22f4be58b2e13225f1c46d0772099c2b6856f0a1914f62d0853c89bf137c09545578aae0d6a38bc37908291c561a9800b001e0034163471188ea11cc38b871107021c52292c5450a491f265d284dc89e311d423987c88917122c2784be18916138a5efc4e305462f7624585268a430f1421c447d88fa0a1429082a2979f0a1c5e7449f8b22127a5dccbb9025d2f2e136847108de09d45e54bdb850a2e2a5ecc12b17af14942a284e097ab0dcc1ce448389f2120c5e9c48100052f46007800a8f0f11d42398385070e1e1a3e4c385070e1f225e7c2a305ae2f3629085910a652f2e109843e97930a3c23cc51508f211de23b8002978f14542c784f4978b0bcc3be44db8916136a16ac28705a9139e0918ba509cd2f0e5cd85309727000c5c98122895f163c25745398a8a14e25e0c5670a6d137e1ad84df0b22155a5dfc5390a8a13ea5dec1cb173f0d6c5cf81ac977700440054bb989be11f427b81ac976f0d7423a847305720e8a5dac0e1010d2ece0d3812f17632e1427b4baf89ee2eb623e84df02592eae0e488549753072c0d6455b8ab60d6a5d3c4f5174b163c2694ba397422e7c1ad4ba1836a06aa5cfc55b0eb3159c27c447f8afa11fa1ffc3ff0eb12e7623f80029737163c28a4b99825e2e265c484de890f0d6c2ae8485890e12140014b9782422e560018b9389a6163c23b4b9181c2012a5c7c04102e52e361518b8b8a422e2623e847b88f6000a5c3c5570ab3164429044eb86b605cc275857d0ab12e162c884de97070b240cd83850771) (ReplayFast.packedGroup 6 0xd4c13f82750142018c07486bc80c711d423787d108ea11bc0338063011209b413f8341020e1be2033c47108de11d43ec80670f5610d4039406780ce09d41368214812b09e413681d506fa0762039c073017211c423784750fb208c419a84730fae119413c82750652150424b859308960f2c1e781bd0ec9019e031808908e211bc23a827f04f209b421c83c50792076418580550f96023c033407380c6022423a847108de09fc13c826d02061be43e880bf00e6199c0458055012a21ac2cf8438812b11c423784750fb209d4136842b086a085a039c06301121e22033c0b30ccd019611883350896301c20f406388de11d4031848d0b2a11c43ec8231066a11cc3eb84650e1e113c247876480c711bc23a810d014211cc3eb827f04fa12ec2c180630eca0194333831d03da02c400a80730c7e005c395846504fa09e413a81c302ae0f2c1bf842280cb09fc13c80b30b060284237847308ea1f5c232827f04fa019c3e58311012a18fc03980fb005200ac39583a103d6207421080e100c90256237847308ea1f5c03387cb013207ac04a872a813311bc23a80630eca019c3e5846f08ea11942c184730fae0c4413f827904ea02dc04c80a303860f2c211409984f211bc23984750fae0c4430c846504ea002c04c81bd0796107a04ac27f04f202dc237847308ea1f5c188854908e21f6419a810d0c32119401780230f720b2c1a883450df20254005406788de11d428484710fb208c408684730fae119404e809f0df201540f1824d04ce11bc23a80630eca028413f827d03a2028423a846f0332065439581790e71018e28484d108e211bc23a87d90462043405084730fae119413f827d03ce01f433382d906920c4418c87cb0f721e2404e809f0df20154126826700de18fc033847508de09e4131819900c61cac080802f0df2027405a406788de11d423987d705b20c643dc83110f960d2403e866703ce142426884710fb208c408680a108ca202c04e809f0df20154126826702020664033872b005e1f8a16cc46f08ea11cc3eb807d0cce079c23887d9079e160c30c846504fe09e420f8423016e02cc0518099001503ee014802b0e3d01962a484d108e211bc23a87d9066a043405084730fae119413f827d07fa015404d86f9068a0d4407d806503a301bc31f409988de11cc23a87d70132025c3e583fd00a9028e01280230e3d028623784750a02199c32e876503a20b64051846f08ea028437c85010cce043c30c835304fe09d407380b917e60e3c3d58593048e125c3e884cf068203f21c7c47108de11d43ec84730fae19743b283cf0456028c30c846517e61eac3e8832f086a112a16cc47108de11d4239865d0eca028c05086f90a02199c30c827904da0224046808b0f9601540ec840b00fa1af4264800b00f20b641c7836f07d913261a9827f04ea039a0a3c47308e20bbc1e183ea814711bc23a85010cce09f413c8275001a00440a380a302ae0dac21ec1bb0ad5051e237847506a609e413a87f48147004400685010ffd0286280847508de186423887d908e61f5c13e827904ea09b4051814703b20284005800d002206ec3b283cf112a15ac1b58bdd02ae1b620a3c46f08ea140430c84710fb211cc3eb827904ea051c0058bbb001a06ec3b283cf05721ee436c83bb0d320dac3c288b4871f11cc238835305b20bc41c9414788de11d4136827f0146051c0e9810301720fdc23987d70a02199c0f6831d021e010c23887d908ca033c03c86bd05b20cd411883cb01ca2f9420f40a3828e11bc23a85010cce11cc051837d08220efc1e382d988de11d41a9827904ea06f4179878a8147015423784750a02199c1a9827f04f209d40dd87650146039c0e8c07d0d7903462858266814711d423784730fae1864051800b071e0ff43e5827504f206ec3b280110a02199c23887d906a601f404086bd0f82034417882d90f561f4421e8435034a2c72051c46f08e611d43eb827f04da07441fe87cb01460c2c03c810283a311bc23a85010cce074403a807910aa0c2c41041d184fe09b40e88102819f0d4c13f8275019e039a1c7c89708ea11bc13c8275037621e40d9876483a302240a3812508de11cc23a87d70a02199c0f6831d08e21f64232835304fe09d4136838f01ce0f2c35e841f066a08c42c08583092e123427f859503a2112c121842b042f085c3d5414788ea11bc30c84730fae200c3ab800b00ea051c37c80a1014601543e5841307fa21a444b8bcb0a6e236c10487aa828f11c423784750fb209d43ab88030c32002c03a835304fe039c35e82310a02199c1c783cb011211cc3eb81ed063a043c232827d04f209b4264848d097614242c180b10846107c00a837f07ee05540eb872b00aa051c3b944c988e211bc23a87d904ea1d5c4018619001601d41a9827f01ce1af411883350a02199c08780430992039405f87d0871f11bc23a835304fe09e413a807700ea06f417980e7071e1f02410c08f0f95200e280827d04f2003400881510fff0ae436c47f585ea070c3c5c7c101021d923abc75708de11d4280866704fe09e413681070df2022c0ea80548eaf211c23a846f04fa09b4412818f030e1d5a25ec4bd0b0e129a280c7890fea11d423784730fae02543c58099012e01d437c86bd0f96015420983fd10d202f429b87aa892b16340e884950a01)) (q (ReplayFast.packedGroup 6 0x9e01182b90022006c238846f0c3609fc1a9827904ea02dc0738669001601e417981bd0f8602043b3402388e211bc23987db0c36018c13f835304ea09b400a802307020e0c3df8731009a00bc01680270cd2190408781ed063a0b34067806d095215bc25f80b10112041c37d808d0f9e0c24209801b08e211bc13c82750051033e021806308de11c423987db00460e043df83830e6200bc04ac669003611c4237827f06a609e413a80e90053070c35f807d0ecd008e0148023056a01a600d806911a1009603f8024804700a4026806308e211bc232827f04fa0adc01183b9059a1904160806e804700a400d88cb009a0054238846f08e61f6c13c82750ada15cc2b7851309ca008c334802f0e6207ac0a481c303721d9a011c4bf0b121f74456847108de11cc3ed846503da0c7421080b107ee0c040448022809b018c238846f03360674398802d0c8100a600a801b08e211bc23987db00c611943df82c90632013433480cf11960254159852d0aa215c41dc8b83033a1cc40148640819f11bc238804d0cd211cc3ed87bf0632018c164801b08ea119413c8275074200a40e186410ece06740f3837307720e742b6836d0ade01a42aa404d809a0224238846f08e61f6c3df831900c60b2400a8465021e07b405884c109861544289858b0a5e108c1598095851201a600d847108de11cc3ed835304f209d40e182f50ece0f443e1404d88de11c43c486690f7e0054026847108de11cc3ed81ed0036018c232835304f209d40e187670372065414480810049013623784710f1219a4136827f020e1bec3df8015003621dc422882901ee042c238846f08e61f6c18c806307020b2400d846506a607b404687cf061a0fdc21085850b12161c2b7854b0a560d4415982eb0512009617a87c280431544255401f833a0b34034401b809a0dfc00d83cb08e211bc23987db08ea119413f835304f209d41368095002a17f4010802501d21afc086801f0cd207b418e84230b0a162c2c38551094e13040588089019e15a41cf8375061a076c20540cf821a0054031847108de09f413a8641033a0b34069401f88e211bc1a9827f009a025401082b5003e006c239861b04f202cc1d18363019e0faa012c04d012a008400a837f08e211bc031846500860094334802b0c8204440ce82cd00da12ac2a88571077100960218095002a01341bf83cb08e211bc23987db00c6119408781ed063a108c2c28587094e00946068640804b11c423784730fb60c740f68095002a043c1e5804d06fe1194211858b0aa2130405880890042006c23a827f04da00b4083839f0df60dd40468023861a1f3a010c01b009a11cc23a8bd4803f025400a804d06fe0f2c238846f08e61f6c30d806308ea119413f835304ea001400680e90d7e043401087bf07420b2418c8023003e19a432081ed033a108c2c28587094e01b402383ef0e750086238846f04ea0d4c13f800d01d21afc0868015009a0dfc1e584730fb6018c232827d004a0084334864103da0c740ce82cd084616142c384a701a701b402381810e75025600d827904ea025421e40cf81a60bc204ac0cf052211c4237827f04f202dc334809506a609d43e1807f0d7e039c03a8296812b033c238846f04fe09e405b86690572051c184847308de02540ab83bf081d055e238846f04f209b40ab40cf88e609e4026801b08ea09f41d0839d06ee0542026c47108de11cc3ed861b00c609fc1a9827904ea05d407380e9052602dc33480cf0f7e0e043fe8019015e1904427804d01f1033e238846f08e609fc149827506a605d407480e70036186c15e8bdd028e002c06780750df60c441df829107d50a4e13a835304fe05d407480e701720f2c238846f08e61f6c30d846504f200340058bf300f2033c03a87af0df61f4c0598311048e042c1a0866907ee07b418e841f0b02168426780fd011a0a4a0bac47108de05d432e876685270c243e7417588e211bc35f801b079611cc3ed806308ca09fc13c81af03ce15ac144807d0cd202dc00a819502ea1efa0cac2c907020c641da4175803615ac238847305220e4a00dc47108de006c149873a82af0764205401b88de11c41c783e90ece0dac16c801b032a0dbc30d827f06a609d40ab817508272fec073415788e211bc23987db04fa09e40ab82bd0e621c7c209417585b20dac00d817500ae11c423786bf071e0fa43b384730fb6018c24687bf070221cc08e807d0e6200a4334448d86d611c423784730fb6018c016838f0e620fa41c187670827047443942d986de0b6200dc47108de11cc3ed806304fa09e45ee87f1001a1efc334815700350e3e13a827908e211cc1c7419586de11c4239835304f209d4178838e812b11cc238846f061202543c684130329102e0ca878c87db0efc1b5837506d10c46238846f08e61f6c13c826d061607643e7805507fa024442a429788e611c413c82750622002c14b838f83760e4a188c27904ea06ec3be42d986a60b1a0a3c36f028d0656238846f0e6a06543e742178b3607562a884cc83a30efc1b44195811e21520bcc297058d03ee1b783688133026435d86b101921a0204cc0990dd202fc3d340b585220b1a051c0a30416081444c40a390d6081c42f40a180c611cc23787ad07061c6204cc0c3017a1bda039c20b02e1019e44188cd03962242031c47508de) (ReplayFast.packedGroup 6 0x2e9425042e187920b82259cb9b051512c623c828a89570ba414b44a987820dac1b4404f809e13ba251c1cd0919128609f811e893b003c5f6449b8a6a169224bc187025d123e1b68368891b06d40d44489854a0b8c14d438788020e1c096447f8556043a232c1c5027204d2231c41d07a911765e682968503121427d81a8842307bc0ec420f841e0844140445b8b0630141f4445987aa0c6427a445585360a940874453855a043a228c2e71551068e0d183bc889f0b9c147444d828a047a0c9c1c5026d03460c980d0889714e426c444987821144220406185ce107a024c061173a0d94024443d836a10ee0d48429974e048a07dc3c101f5109e0d98b92884b0b9414b4423892616a2210c47b0ab2043a20fc29717860a3a034c07900d101962348064882700bc5fa402788d2009a207c47310210a3e141828e881711ac21143ff88d61082072c10d01c90ff6233845a87f7119c22e43ef88ce1162146c28305190a2e141828a854311ac20f411188d21122087c285054101b6088806c8163043c05843e988d2112a1f1c469089d0ede23683b68007141400143d98a0a13f21e9c50509710ee628284b4876b151425943a38b0e14fa1d0c5870a510e7e2cb8542873b165c28143938b4215021c7c5670aed0e162b384b086cb15f424e435b8b22158a1a8c59109350c662c785748623163c2b042f38aba0d6a175c55306a10b5e2a6835085a7152c1a842a38a920d4214fc54706a1099e2878266800712240014297850e0b4a085c28705ad03f608580fc81ff042c07f406b822201aa149c28505450406085810080df0464037401f8222007a148c46d1815041e08981068207044c08140b7822e02da059c117016504ce08d813283b711c422a419b88e610a209ac11b026904de08d813682eb11cc213415788e61092082c1130209054e2378462829311c42294025822e0092069c1ad01a605c20a3c26706a2153c28840f984ce144c28840f7835a05cc069c4ed09f1008e1428022819f156426a40a18822074c3ad409f907e0c044124095801a03e2038c47108de1482033c3d30f99018e5c5829e809f1514251402f86f6013c1bf8153005d015601e8094805f0dec017804f84fa09b402a818f04f20dcc1bc804f11060bac456806703ae03a417b8070805f00bc027c27d04da01540c78379110e225c18881db030e236c103809e805f05241fb826d04f2075c1bf827d00aa063c07b831103b60284051829101ba036c067802f009e018c0a3819b02ea00d414983fb10fe1fac1578296814301541bf83f703b60c440a4826d04f2075c13e818f08e60284067814703361c4414983fb01a60e143ca414987ee09b413c81d701ee0d8c23a847308e211bc13a807700f2055c109843b0146052214bc47308e21eec21787b48527061c445419588e211bc21c417588ea11cc238819b024e072c1fd872d0e4e0bcc217889881ef0dec1bc80f6828f11cc14940f784da09e40eb830700aa0d8c238846f04fa063c188843b01ee05d40a3818700e2027c103889681ef11bc1b1847100aa0c4421d827d04da063c1b9827903ae0c1c14b82eb0632054c136827903ae03dc0ca815700ea033a0cac47508e6065218cc47308de028c3cf879b0ed6006c1fd88da86230d8c238846f04ea09b421c821482eb22ec0ba88da828f051c443429786e601c445b888706222332149c293052e1c041c086fc86230a1423a84730e9e1d44151838317b10bce39283810e39051e43f82fb110103de23980f7028d0bae0c38882809f09fc13e804f00dd05d617d88c681ef11cc0ba84f101ed0b66142829e828f05d43d983830e3503a61428146803711c423780e900361e7c217879c8593163c269811e82f30d4c0bc40e988e211bc0748798852711d4239829282eb11d40ba42bd85fa079a02ac05503b711bc1b184710871055e0ed88470d46073443d406380c6055a069c06308ea11cc06984310e221ea41c3879281a711d4239847101a505d639084f10f61018e239846f00c61c7c0ba83850f790a5e1c183850e990a4e3aa86ff070e1d2a148c36305c107ae0e28b9e83cf0a145c6409f84da09e40eb809f0e7d066e23a847303361e1c3ba83830eed076e35181cb039e212a02ac37b06f20dcc41b80551069066e23a84730e161c341c0870680ab0a14415883f108211d4239827904ea09b410a882f03ae072c103876f0ee201541c1838107f2008a0cac77f0e120e0c3c0417588e611bc38f872e80e311cc237807102ea0fec1fc874082eb11bc239807100aa0ff43a9415784f209b40eb806700a905263b7877107061c120a3cbdf025d03de1c0872281d31f1421887c681cf157c1ad40d38faa1ca41c387b6819f0d9415b8bd10575027e44288d50396224a00dc437086a006a04ac0ed00be000c23f84a0811b0f641f1836880e31d0c1ff875080d3041c06e404d88da0ee2017c117013a041a016c47103ea0f7c2124029822a03a2013c2310899009604f81f10165008e271812c803711c4237827f04f2008c00d80b70129006e238846f004e1afc01182c108de11c413f8279016e19a400d83530049009e238846f0c36009c005801100d1009e238846f004e1efc13e827f004601c43208005003611c4237861b04fe0d4c13c8275016e039c33480f900f2006417983090fa61fe43e182d10f9d))) (q (q (ReplayFast.packedGroup 6 0x210c05380690ce61a140a88131018a1a32034c11702261fa40578843014e005c13b827b00fa01a438186cf02a204c439e80c580b6209a034c27704e606ea009c19f04ee0464089811504e609ec13588170a06004c31586730a7e13a2009c503033e205c141800504ee0464089811504e609ec135801303f614dc06a8625101a14fc062854308ed004e281819f102e046408a80130c4a05f403f88150a8201a427d40138a06067c40b827704e609ec13582710a7e07bc409801309760714094854309b907be281853f033e205c13b811904e609ec1358117097a1f8401a880f0a0207bc09884ba897b140c0cf8817050612f40be85450a5e13ea2a3c4830359150e2a1880e8a8b150440a454397362e9414680810241150603e81a68a7f046408b8139002e00d43f0451f85b2144e289851e8a07045c08a85030c8d14de0028113022a07ec05e80d5101905f600980050232044c08b81c5014e202429b8139006a04d43f0837d10460c3440c830102fa005c3314537833e205c13b827304f609ac40785010a0514be2428059100d140603f807d0531004e08c81170a0200d40cf80128a07045c089864d000a045406b8665017e2032280c813000a044c08b8501038a029c40481c91029140609c81190226045c280861d0c9a09c40cf881704ee09cc13d826b101e04a427084dd0a362e9414680830241140609c819f102e09dc139827b04d613a603f807d0532203a25ec01504ee046408a827b022e189432380170d0a07bc25d813102a112ee08b81150c8e044c3398005014e1a74045880883df04540898673023207bc312419f800a09dc08c8113022a09ec08b800f00221f840cf86250ce6191c057801710121a140538151026207be138868c833f003c00887e103de04e40cf41ef801e00443f0800504ee0464089827304f6045c0f780af00fa202405381bb0c621b3c381815102621cf4138c05b100d07be0088270833f00440cf81ef04e309ac13d827704e6203c08b81bb102a06cc32b41ef84ee0464139807d002e06ec318419f84ee09cc08b865100fa06ec381417f85620aac3f9410b864a042a0bec62d0116187a058c17d04e205fa035c1ed063a02c425e806a8203016c127810082ab07bc0cf813102a912d617284b3852e2f0c146449f86fa2faa23cc2fd052d11d6176828d010a11ce1dc851c88e30974082446f855a12ca0d1c37b0345110e21f84430782076a151c2a307d100a619d802884b32c1c1568afe820f0ab414540a584b202940834413807e000a207c2fd179d0f6e09f812b096a13721e9c09305260f4c29343b3874a14ba0d1c3b3034604ca1e8c40903e50e361b984a8860b01dc18283c705b90d5e0fb840e83bf090c0ef85068137026c059421d83f202da10dc3bd02920e34107c4a903b507061ed8368837f0f145f44195866e0b7a00dc01b041d01c600d835680cf086c134821c805f070413781be803700bc0ca8071060e0f4400d83c108e211bc45888930ef2234414985230a06019a1e8c02f032a230207bc4790519019e23984710eb22f040d5829707a2019a017c8d9005e081c449402f88ea11bc01783b303062364458883b074a0a1407b43bb82061bd21a9c0bf0d5d063e01b84848037006c017847508de0ecc1b4811b031d0ade3a38749085e1d1214cc5ff051909fe141848684f30d1c129878e84eb01e406b426d8cd61b1c06186c48287050c0954173841605ca10cc1c9035105e65ca84a082071e9405e86b881ef00fc27540a38a6a0b4a050c2e50519027e2ad8759035101a628d828c80a312ec146401b916200bc23a846f0766006c1af818f00d21de41af8051050e11c423782930ab2155c1d2843911b101a6017847308de028202ec03f00b90146460801b80360d4c1af807905be0a54163817906c209fc136810700d2035c0288bf2803705e40ca835f005e11d4239846f003610440e280a31076104c0c1809f11b1013e027805e813f00fc1d2809f01ee212a04fc03f074a05cc274849f00be03b407b885e803706541368275043205e4081835f06a609e418682db052a076405180b305ea0dac15b8299104a023c3b485010036027c41a4299861a09b4081885304da09d410c808f0ed203b4280886510d20c0400d408f8dbe1b54047864a82f301dc1b0800b04ea09b40ca821500ee0d841a98279053214dc0bc871517de01443f880db05ea06ec051836b07761d74352807d0cbd14de1af82de85330d7c14c82de87f305ec02b429d87f20a72297c207173d14b60e580e88a570504095452983720482285c50b035514860a0811f0f9204aa289cb9b051909f622e8292831f09f4136818e832b0f240ca4511807a1212287c51505190a8e60282a2809300dc02440d3840e00ec069450b977e0b5226acbad09a914265c4812c8a0b00ec242450383f610fa280c8bb114e0aac46744ff855612ce16c84b30a3d13f61558bfe83d720c441983568327060c0c94159830605640f544f985f60a4a278c1c5026913b60c181c501ed13960e5812c83d707ac09b44e385c60b72269c2f705c60b6a267c1cb035113364ce82ad11c913264df82ad11cd130e17d810e882f105c1fd449d856a1272260cbc7035512fe5ca811e8473110c21c823903b507ce0f981568977300408f445585be0b6c00282f708a912e61028ba8896b) (ReplayFast.packedGroup 6 0x75a18fc081017a0464089862f063e06440ce86cb075a1bc2191c3e90de90c7e04080bd02260c8c36983bb0212028c11180f90b3a09cc1aa831f03b60f9c03f86ec8647020403e83ba863f020405e808f0226108c01386f4853b09ec1cc83bc8443006416581fd81c201b2051c11308da11ac37883970de502061dd811504e60d5405186b903b607f41ef83dd0d2e020435941fd822a028c35c81130cf2091c1dd827b0d6e07f41de86b5053a08842748688853b045408c8627059a06740f6846b021214020fec11506aa09cc0a481db0b8e0e32088c26b07da12c2051c113022a19e412381190c4e0eec222822501461adc0fe843f02220dfc14e8191033a1a3c1d586b4853b0c740f68469022a09dc084827301f2163420583cb079e06f434b411183da07f423481150232189c084827b077a1ad40ce82cd01f22f8c2ce8445011e044420e88d304cb0f1422040a3888a028c21f81fd811e235a051c44504ee09ac051815302ae0f0422040a38226045433c83bb011e045c20384050d4202a4045846110ad023e135842b053a054c0518407080a023c1058113022e02a437087990eda0244428408f885609ac0a983f706aa09cc0a481130212045c18f8325064607f415b835308d2099405f842d011e1b7c18982d307460c0a132c113022e02a408a86710d36022c42841fd8226045413240a3853a0d54139842b0292044c08a81fd0146099606480c3086a19fa051c42b04d6054c1fb8119022a143413280a3085a02fc31182cd088f0ea435540a3856e0c740f6835504e610ac0a4835308d20c8c18f81190212045413d80a309260dfc2c583bd0542111c0a38503017e188c0ce86aa8a0704640898629033a1b8a132c42b056e09ac0a983f70a060992286c113022a1b9405f86ac86a7044c08a83528a07046408a842d017e093c311868b059a0eac355442d8232044c31482cd07521b8a15bc113022a045c32280bf0c950996131826506460c7c0898109022a09ec18e80a309260dfc2b883bd076e1b8c05f86aa83fb10ac1aa827302920464089810904f6045c15b83bd0a1a07f437086350f4a19843d187a108d2080e11881ed033a0b3421684ad01f203c400fc0e1003d07f608c8113021207f410183bb017a1bcc37a862f0a061bc2286c1190212045408b86a90d721adc31386490d6a07f4101850388d207b40ce82cd0a0303e4216c573076d0ade215826b053a054c1fb837f04160ada211c0bd066a1bd21ddc113022a045c32780bd0c91028e23581ed063a028c1ff42b78232045c31a86610f4607b418e83ff0b12124414883a90f410a761aa82730856052408c8113022a02641dd85010c6a0a740ce81910f420eb415b429d822a1aa41aa8273085605243d283350462044c370834704a6045c33081190c6a119c084827b0846099c07c85ab08be0fdc28187a1077a0a743d183950f220b2c18d8146853b0454354835504e610ac0a487a5066a10b408986e1068e045c33081190c6a181c2338109063a124c165829d115d140e08480f90ae6045c33081190c6a09dc1668291028e0dfc18e81750f45108e08986e1068e094c08b8661023218d42338277021207a40f081ed03ca1c4c3b687a30ebe0e5c3d082cd0a0605d424c83f708121e5c22f8799061e108a281c37f073601343c885710636124a1cbc27b072e0ef21ddc113022a10dc21883ba8a03044c08a842f06a70d4c37344e984e609ec0bd44cb85f612aa25ec083051d11461748450897705dc08f44b1871a054a24cc1f507c2066a247c03d0005042e0208002819b042c19280cc88fb030c0d543f987920d460ca807084e305dc5da8123070a135a0f7c2830a1907ae1ba848e833f11f42994151822a045c329807f0d0d03de08c811504e609ec1fc40d5807600fc40340c597ae0b6205dc863055a1f9a053c1b300d310a40d54059855a004a00ec1b30355004e08c8113022a0d5408b8005033e004c006801d0c4a1874315807f00fa18dc31882f507c20f9c1e5863b0c7a07b418e8231066a035c31c80bf01ca21843f388590996140429a81450815014e11883e8803b067c002805900d2045c08980590c9a0454323819f0026029c05d8005003a035c42c401d822e044c02c864d022a191c0cf8013014e02ec0068005003a035c3f3401d822e016408a8647002609dc13980d5051a145c28e835107720074042811d00a61952053c005001a029c08b81150c8e16dc062808301ed031613b8273022e0312053c1170b6e1fbc43680a703f6121427d84770932007409c813f028a21f444e8377026a071444681b3034d035604180c58376195a053c1170226193408a864701aa197c05e886080d3045c089864d022a191c06b8665017e218202cc013001a067c0028069018a1fbc057884d00b2029c0d9888c814f045c08980a7038a09dc139888d037617ac1404059800a044c062819f00260034034827704e60d5444681bb03661b3c02c81ea818b004c002800d018a01fc146851d02a2005c14184130fc903160028013001a054400b806904ee045413980c50fd905f614184b082a301a413b8113022a09cc13d81170a0219cc342815102fa04c4053869d011606ec08a8693036621220bec115022619cc034827704e61a3402d882d018b06ec0d9869280d309dc089811504f6045c3f480af002e)) (q (ReplayFast.packedGroup 6 0xf2c013867300320acc144805b0cfa0e5c0ab803504ca201202dc3cb022604541aa83cd05ea19d2013c3cb022604542dc827b077a028c33f827704e6020433e83cf038619ba010c113022e0454321831b063a19cc040867c802f0054089801f0192030c08a85b904f60ef4051867f044a11a408c8621022e190c047810906960b2c33983a9075a020404c866d0cfa09240c881ed082d005600f808f0232044c084811504e60d5413d82b7004e19c431485d100fa008428681ed002a0d2c16682cb0dc61b6c1d483ad04360264364835304a206441188416802b007c15b80210a1a0c7403e8113022a009c3388331023218a40478109002a026419f849305d616a4256805b07f6098c11080a90db6005c14e86c080b7007c15b80210a1a0c740848113022a009c338833100fa005404c833f092615c42cd85a9023218a4047827306aa1b8c148808b07f60fbc0a4825f083a0fa41a9401580fa007c15b80210a1a0c740898115004e19c41988109011a0bac25681190c520ea4281805b04421b6c0548015057502a625681fc811b007c08980270ba2023c19e86df075e235c035c46104e60d54183830d079201dc220802d05bd016e1bf80270226007c15b80210a1a0c740f681150ce20cc42e8808f01460d4c11880e307960f3c03586cc804301f408980270ba2007c08a808d0042016c19e833f0dbe05d404c407d8226009c2e8811504e60d5413d846d08ce11a437180990dce0ef408881da8043044c01381150ce2007c15b831706361b7436d80a90042126403e40218102140c08986e3011a0464314837f07361b0400b806d004215c402640a986aa010c05a408184f60202046c113023218a413d82cd05961b8c36d8081872a0ef202dc01f02260454013867106620424249859b003e044c08a80270ce20cc415b808f00b60f2c035807d80fa1b32035c27704e6070a02dc113022a19c4139835500a61b9c0ed83dd00fe1b72013c119022a007c05f862300d61aac166819d0226016c04c8467004e0d0415b808f04ee0424139835507f6169c2d48491009a0dfc045814906a60cbc249831d0a1a02040cd408b84e60d5422140818796168c60285a90212045419783e9092608ac18b869107c21a9a035c11500b6007c05f85c3011e09ec1de80a3087e235a02dc115003e02fc2238027022a007c05f85c3056e023c13b811304d6045c1d8805b0a1a0c7c0ba869b0152022c42b846101c1016e08c8115017e188c345805b059a067423685c5018e0d0415b8109063a01ac249829f09e615c43c18189009a04041c1808b0a1101ae1d781150b8609cc1aa832f065a1abc353802d811a076a013c119022a007c05f86230b8a170c06382b7011e044c131825301e203bc127824d01321a2c34d83ab063e1aac28682cd00d6005c242868309c204c4094888908c2075a00fc113022a00b4370801f0f42009c129824f01320eac3a24027822a00b435481130dc2181413d801f0f420ef405181030462045c33080270f4607b404081190c6a023c08483a901320d1c1fd85ab01f206441d6874481c7116c20540a384e60d540a4838d03b5007e08b802d0cc2009c3d1831d03da020408a86a9023218d408986e1021209cc1aa827b033a0b34101810303b6028c00f822d02f61cda051c605022e198408c863502261b8408a825301e203bc127824d013201ac3a2876d0222005400b81550e25007e00f82cd033a038c0a3401f833a03d407982670042007a013c081005a181408b8661022a1aa408c863502261b840478277021209cc1aa8181004e07a40f081e50e261db43af8397063e1e8404c82cd068e028c0ed815706ae040c1fb8791066a0c6c13c40a3822e198408a86a902261b8408483cb07c20f7c3cb810306660c5c1514081805a181408986e1011e0454139835504f611b423384690fbe1e8404c8103077a0e9c1074027805a06640c08081022e198408a86a902261b84047810904e60d542838c0500fe1e5c05181db02060cd401341998c0a044c370811504a6093404c831f0ed9060608a802d0d52044c370827306aa08a4118875f03e6040a051c3cb07ba040c19a83e88103046431a8199033a1c4c1cb87a0805b023c08c8113021204541dd8081017a088c31785d3005a0d241a7834d062e0c4c18d831d0dda1bbc37586f3014605d404c8181040203e40cc819d0d860a743784201822607a40f286c30da60f841ab418184ee044c2d5859d07fa0fdc0ab83cb07ba0c8a0bac27704d61014070c1750962055a051c1130ba6045412182490dae0c7c04c402d8226020405e85d3023218bc11183bb011e09dc084811504e600b43618017033207a4051809907521bc423682cd01c2090c36b831f0de60e0c0c0806d00fa129c369853507ea102a0c0c113022a09cc13d8043008e060413640e183d2066400b8267004207f2051c3bb03d2046408980bd0c5e066400b82230212119c12480f904ce03842d5802100da0d2c1fd402d8226020405e85d3023218bc1dd808f0212045413983550146080413081e103da079436b86f30da60e5c37882cd063e026401683f708121bbc1a183fd0b52124c21181f387be076a016c113017a0464317822304ee00b40ba81f308461bd41bf83cb07d216642488290863f09dc135840702ea12c40f9420184020c7a0ebc27704d6) (ReplayFast.packedGroup 6 0x4c60128985126e06d4174807501822512081c36f12d2040c4bf4111804a0a1426c84fb05e604441b581f3130a2e840b08bf88223082415b84d9050a0bcc15982850222050409842b789b207ca159c02505650936126893a856709344aa420989b200944bf81f382ee06cc0914103855607ca060c539076a0a14060402d82062ec41124025858200b40128b00805b0094142802d04120acc0208205090a13ec05642b380f229d2104c02504122cf2016c025005a2cba05ac4fb0355009605a8209004902d605a8209050a00fc58c82ed179105f6020817c854b0a1427e42a385560a7e29282d8816b082405a8024853b0a3c10284c084f705f4156891482bf057c00140b584f602d403c807705220a1401f848509f60a740f48219949627f40db8218853b0a1401f8bd3070a121427d84130a3a02140f4c205015b06dc0d54085800a0bb40db828d010a07a415282ab015a00cc5294291850a06d401f8485172613ec5d0816105e502d613d8209016a21d406c40b580ee01e41048291050a00fc23d8485170a13ec05a8a0b14be072424b4291850a00fc13ec485049909ee016820916d60a14176822084f30a1401f848484db135402641e993fa07a447a426789b60132132c2850a2909861d28ac884130824132836b005a2ae403c8ac1154e0aac1308a5484cb00b4133826d04ca2c040d98a750446136427d824d024206ac0a08ad084db0dac5438223162a13ec05ac1b30169099e1b5807916c62cbc132c2850826097a131c03f090d098601e817c84bf0aac29382d880bf2f9c02f425188360e2a016c2c10059088e1428510805b094403a8223050a29d45808aa7036600b212ec1410241094e59e836b1669094616082090446086c519424d83660d740c0422582820892124c52503c10916142848e845708140b8422384460822114c13509da04ca112c1c90259088e14282e704430a3c209851c84370bf401f81e684230aac173851e841f149c14941e9815e07a2104c20913b9074e0e98134841300941b789d1004a13fc1b589ec840704e4100cba500990096160802513a107f60a28b9683ef112c29441f385ce0a32060c485010e030416a410f855a0b9408741ed855a0b620f4c2ad08e907960dc82ed010a11cc14741e185fa0a4a0cfc2fd033e11e20efc2e70556043e1468c1505fa043a0ebc2e70195046615881450531015e08a811900ad033e067810e839f0a0c2874025805e00920e1c2ad0531031e601828e804b031c01241c1855a05f2063c0c701b1051e09b8211026502d610281aa804b051c01280b4833b118421c402d8082081424181aa804b009401640a583e202ca016c289033a0d7c16d4025804a0d7c1868077032a0292012c28906e20dfc14189b10332009401640a5907201c2016c35f06ba04d409c8391024210445d2846101521292012c19905120294012802d033b0cdc17a402d881a1b4432c8763068e0fdc1e8840d0ec21d8c01682530936117a0ccc1b9036627220c4c4db07b205d20a3c9f305120dc44ee80b5028e0d740dc89c7031204d40e281918352052427d41898272053c14c82ad11dd060626c84fb02eb048409c84f1035100ce0a78032828f26bc0f789ad019626340a389b302ea0e944da4147828e26b20bac35f06ba074c230813508220e440fb819a82ab0ab414640c785da20f205ac9dd018e02d417689f2816b26ec0aa89f503de279405a82f70602265c03b82e1015102d60a4857f016a265c03b817511de0ab41468c15021d05d61b08196816b0d7c0e7840308ae02d40544155828e27d20a4c51b051d051e17d841e8263057408f412982b6047a088c1410a56137c27084dd090a2e940b1811e8213136c2944103836a0862080c2f70119031e07080c681eb010410280f389062e82063c0c713e503c60a082ab0531031e17680c681df106c20a40e3840a2e82070c46106be02d206cc2c300e1032e17e841e81930824192850a818f02a40f740bb8082268205ac2c3047102a61d289f68147087c0ef409b850618ca04cc285000500b618e802c80a70cd4029408f83e2026a046c3c50831022e12e8152810307e40cd407d83f202ca035c2e500b7130c17d845c809b06cc090403586fa074c09b402d83da0ffa013c37d06d100861d8843e803f218405d80138572004a00cc2fb04f9005e17d852c802b044c08a80d910ce09dc08c8113021204541398355022e023c00f80150192030c3218621002e19ec236819d059a00640108099011609240a483fb0cfe168c2d384c5065e08946028491053e0fa4026831d07960dfc0cd867c8043007c00a80c90186006408a8113002e19ec1d78115022616e4139835500420cbc196867f005a19d2010c021022a04640898621059a0674236810905ae12441db4021822a044c08b86430b720c4c18e867702ea19f200cc115003e005406180c902260cfc04c85b904e60d541d78019044a087c33f866f03b60f940e04019802a007c06480c30226045419f8099076219b412283af022e190c2dc833d0cee05d433e81ed0232188400b867b059a06742dd80cb011e04245f1838100d6108445c4017803e044c08a8017067e0ea404c4017803e005406480c30042005c08981150b7209ec1de80a30cfe0894197846906fe046431081170c86023c13b810909260b4c2cd83a107d2)))) (q (q (q (ReplayFast.packedGroup 6 0xa141eecb8902550ae600c888e80b30ae402c41c385ca070a109c113002a01d41ee4015802a09cc135821287bf044c1eec11501ad0f460d98870879f0bf418088c484eb044c08a8274877f061c29043bd834a04ba0cec3c503390eee0c3812a82ff05fc3fd82ad11550ede24a83fe876309a40dd439f8e2e054a194c39f065107c62da800a812f07c404b424f8ba2002a04bc097016508f611e81ba81ff093c07f43ad850e12121c3c57b170a156417d81cb070e130a16ac47d05a90eae1d58ad905d22b7a1d5c2ed05ce2ba21d0c3c305bd0d461b1835084ab0cdc0384063855e018a10ac067042a095406b439b846606ea15fc2bf00e10e1619d82c686470a0c0b3c1c902ce0e6c1914383850a12121b8c28500c5034e1d280d285b7046c24f40278236009a165c2db059501ce1d2807282e70e940b9434b83f603721a1c187007e08a20b3c4870686059c11441d786ee046c254414f86ee053c09a40cb8236002a030c2fb00c100661a582e70032075c03780cb07210d2e03781d706950d4e0e58496851f010424184b883df1474172828e8197069c00481bf0195075e0eb81ee864707242ab8487173e2e14104c165025d07be065806105fe0e0c5ad419189ee10020a4c37517d5032e19183a101960dc419183a101960b9c1a981b3029207bc1d484db0321052619183a10196082453f80751475032e1d0814905ce032c585414983ae05220c8c1630245008e1558141004505261d08ab507420b9c0c88ae506f605241c2434b869628e20c8c1c905ce06cc0c843a785f60a5a191c32300820822191c3a7064627821d4c51d051d07461bc81d082230a0c0884027877e009a039c04100e50e9e02083a504fd0e861d281ee873705ac0b48bb8840706cc101439985da118a0a8c1510e65080e020820504050e5e0dd81f507d50e560048bf0845708140e5822a87232a2403a8a46870b06cc0c04251835e09441f8415f89b60f64091815f03550e0e0d38009037d0e061ec837f840e06aa0b9c04102e50dc650b807514b10d4e516807514dd0d3e19c82c682b3039c2458158869b0f241b4422983922e620d3c025034e08a21a5c07514f50a7614e807500ee29da14eca0500f228da0d3c0251612069c03b8025066606cc5a482e705390d260db8ab080df0b9c03743198632118a037c28300dd069e0d3802514710cbe1978b48868f072414043438392151a19ac9c300f2266a02ac18700a9069e0d38333804a2aba198c2ed063d08a6114832f80f229ea114c3310665069e0d380251611069e19a832f00820724141848509f606cc10281a6840706ac114820309e90cbe19a832f050600941ae803d08ee2f4c5d287590366013409c8205034e071409a8ae2867f2d441b58b58866b0cd40128a7a866b0cc403c8333804a2d22110c2e504410cc6192832f804a2772192c2e7044107be17381ee86470b9c01e831f85062f2218ec2070359088614182208457061c5dc4159840a08ac0ac8b8e8637288403b8afc862f0ba416a4313828212fa159c2b300f201dc5004307860e01e403b89fc860f294403a8a1285eb294c03c8ab685d7284403a8a4c85b701e403a8a30810b039c04f84db01090b5e13380e6859729cc03b8a0284a7094c1b7836d16e909c6138807900ee281a138ca8100ea28f2115c04104550866138807900ee2822071caef06d62bca060cac506d62b02042c4650099009604280c100f2038c012803b008224e2042c0e3153a0304142848509f6021403c80e3043206dc0d5820514a90866553836f1589021604280e31539021607180c100f204c4142848509f611dc25780030a3a01dc560836b010a08140568ac4810b295c0428218818303040718ab882630a14001825e81c7038c09882cb00ee289a165c0c102622c3a151c205014d04c607180c1026205dc151807900ee06cc09184d70eb206ac1028a08854705dc0d9812309ae1d640d5820504e328fc03a8a828263038c01282cb00ee24da071c025050a038c098895f037205f2098c0e302622c041b78b188263038c14281310076000c12f81f3962a0dac58c413181c60304012828503c22584085836b04be2572071c025050a038c0da817d059601e414281b5026205f601d81771725038e012828504e201e40be8225050a038c0f9894706de24fa071c4fb01c609361b7896882fb05f41428225807605dc213417d84e201e401282d305460aac270817d044a0932169c97f06d62612138c0c104e20b36597836f16d509c60608285059600ec001827104be2d8a165c0c1004a25e2159ca2300ea29a2100c2250282080426e427186d62daa0f0c93d00f2256a060c1e101822a720f0c1e1056603040128b0106de2c644af8a2700ea06e4174827114d90ade15f82388493050425d41e1850a092401d847b0ab20782159c0c103ae092415b836b05ce0acc54e8271057706e458c42b78422030458a424981820922159ca6d00ea289a124c02512bd044601c800282070aac28f40c18492044408182b300760af450a8075158a06dc1748a55040a030405a42b386de2a9a124c1110076082614282e717910446081802512a101be0208bc8806301bc01840e3928a038c4c24103850a0444282811104920094142810306d6261449b8075026303d44a241038222092428d8025020604c20f9c0410909) (ReplayFast.packedGroup 6 0xfc2040c1a706be0aac040847e80170d8400540af831a068c12d813681470f241b98368813b087c0d280a3073a0832048c1b302e9023e240829680270ad400780130195022e01e80ed05fa0332014c0dd01ae08dc0144083836a05dc21d408185ee138c146407f955a06d45a5407d88c20ada033c35f000a0b7a032c1cb04d9016619c801480a711b40684047955e00be0bb897280170094005402b84b20abc1588afa801304fc1f04007866e0ce4017836706c20fcc0298ac5000e014c0db8a9c800f0ce419d833700fa0164215802f000e00242e085ed06ce0d841f985f500a617c416f8081058a0a6c05885db00fe16cc01580d70b9e02fc04589388057014c017811b011e00ac2f381dd03f217cc1e6831500ca2a540e58a9e8057014c01780b3016e027401585ef0b5e0b44023894e80b300bc00485ed06ce0d841f985f500a6019c2f882df00b2035c040826904de020c56682e9157d020e01785c10bda0d9c21785f7015e02cc05b808f013a12740cd839e8103114455182ed157501f601785e90b8217d40298367001217c406d8441018610d452c4053867600bc0298081067201f404881a102f608d404140af80fe16ca048c02f00fa0cdc2f6800906ce0d8419c83f30bea014c2ed8177032a02445b5898505ce0b1459e40918bda001c1b083cd0be60d5c14d82ed05d22cba041c5f10bea0d9c00485e90882036c0618435151501f603e8339005e0d9c1b0833707e5020601785c106720cdc1b3836107e601f2029c33900a501f60d982ba80a70cdc029405980120852029c053005e0d9c1b083f3037217d42e085ed079a01fc17482ed0be616cc10e808100fa07e424e8157060a2cba029c053005e01642eb85bd0106176202cc02f027604f402c80910bea020c3074091821a00bc195846904620f8c2ce80f9030a02440d981c703fe2eca048c36706c20fcc58c4059805e0d9c1b083f30b8206cc58c4053805e014c0dc85f50b820cdc1e5802f023617b41e6807f0be616cc03e821d03f202040ab849d060a0eaa029c02f06ce0d8408d833707e62bca017c36706c20cdc19c802f07d607d40a7809100b2082c06c80530012045c06d80af0117010c06a405981b202bc08b805300b202f404580430012036c2e180d50c0a002400380bf08e2093a045c00901b6172c30b860b018610d404540bd80b2036408b8091086210bc3024091815e03dc029405980a6002406c811701b602bc19c85c90c12185406180590c3610dc045c17714b1016619c83370c1e185400480d9022e036c1b381950c121724061805905a2184c1b0802f07d607d420283b102a5014e00480d9022e036c0578367032a0ce419b8361005e0fac19580530b92183c3048615045a030c07280590122131c19082d1086e1e0c309861b080a0c2c0a9808b0112090407e85d480a7036408b8337017a014c300860d018610d404840bd8012036408b80db0b860b0c08940918012036408b80db1515014e057822f06ce0ce419b8361005e0fac0fa832b00a604140dd8269022a10d421885d30c2e091c05e815301ca101420384c70c2217ec3c18345012203f208ac36706720cdc1b0802f07d607d40298105037609a4057822f01b2045c19586050ba210bc1a080bf0c1603940a984c707ee1014203853d0c0617e41688091061e0c0a082c00901b2045c06d836706720cdc1b0802f07d607d40dd82690209014e057822f0012036408b80db06ce0ce419b8361005e0fac0fa83cb0656014c2c9859b07260754072807f037609a408a8605017a04142e941158012001c06180bf03e2093c03e809d0c060cf41688326815f0d9c004819501b200bc1e58339015e0cdc19585e50b7e178c2ef823102a2045408b85dd018610d4072821700a5045e004811682a30ce41b3833706c200bc1f581f5029f0e6c2244115835e002408a85dd022f08cc10a41158bc616fc2d68009023607ec061843501b6014c5378a63150a164c0ff82d100761e0c2f08347141a01fc2d8809d0b9a0d0407e41138226259410289488227082c103893c81ef05dc56440d986ce0ce419b8361005e0fac0fa823c81ab29540bb8944815f00bc19c823b066e0d9c1b08396812f0024012836880e3071418e4059950a081c5344005800a095202bc00506a1011600282be8067001406c4027800a0fe200dc0050035007e0028bf6802b00140384013829e025c0194005802a09d445f88af0026001415e401186de009a002c00505820352006c0fb03b5001600283e900190016002800d04ea02e44508113022a035c00c83ef09fe22f2002c0110426003413a8309017222840098277022a0d54135811700320ae41f782f1000a07641e788c5039a1a7c32d807f0ef5001600688a1003209d400280f710360d5417882b909d209dc08a827307da0f440de88c302a20cc417680450d2900461ef800d803e2284274828304260d54163804307ce003402b8005002205fc057805917920b8c17382ed0fee079440040af800a228414182130fe621bc0578bc905c60b9c45481e587860b741f6830c803f010400f803b1019007e02084e90086003400f8056815f228400980af00b2079445943f58506000a1f7c8a904ea218a15cc2b911190fa600483de801b003407b43e7800e015a009c21310a10046021801100250f9617384b287c3)) (q (ReplayFast.packedGroup 6 0x2020eac2e105ee079a0dec041075a136427784fb03aa08a41188141037908c64e28929040a12ec0bb81ad024e05b2117c9c503be27c2114c0330082026429d83ad09c208a424b81c5011a0bdc212822d843e0432114c1d500820eb427784e10776061c0a0822904562c52114cb17130208140bb816c83ab07541b981a9138e089e07a89f283ab00cc020809906e606a40ea80990a76089c07a82e5074e2c6a113cb1904562df20eac37503aa01041d684e103de087e0c3852b018106f602083ad09b2037408f411189c21392019c03313ba08545a840338222087c0d4803316b201040de82c1164906f600181ee8223087c0d48033044e0f140de8b59164a04444b94227843e06a40238b59161210f40e58b5a82230b9408883a8844b05dc0e7421f9612077c1bc8b5a843b2c344ad8151138508560a080ee80670854022803306c608661d78218837f0d8c1ba834f088210e412b81be84330d3c21c4217808203c20f2c1cb036a079210acb4903b20094013421383660dfa0e6c1cd013d033606681c68327081c0c98156841b06d4105c1850301064e0c981e2840706d40e340858366021204ec1a510ba216c04e41ff830a13ea0fec36f03a107e626d80e683ef081c0fac185016902ce001851c812302cc04841f38166089202cc0b300b105e60598178810302cc040410981660422077c0b301dd07c605982d683d702cc0fe41e581660a020f1c0b309d5001e0038bd0831f02cc0c741df81660a3a0eec0b304510526003814883b702cc1a141d1800e07420acc0b302b10766003834c83ab001c5f541cf81660c4a02ac0b300a9071e0598b9282fb02cc0be40f5816603d2085c0b3021506fe00384b0837b001c0f541bb800e0e3204ac007012906de05984128363001c5fd41a9800e12a20d3c0b308f5068e0598b9c834302cc5e940e78166039a0cdc0b30ab5065e05982f2832b02cc2ab40038166000a024c0b3009103ee00380fa832302cc5de418d800e0da20c2c0b3090905fe0598ba281e702cc103803f01e505ee05980e7094a073c26d831105c6094409041758166098a0b5c2fb08a5059e059816680d70ab40354085816602120afc00707d9027e059809e82af02cc1d94153800e065a00fc3c9058e0bbc00f823882a305dc1df414f82ee034a0a1c17712bd031615780c5028504b60968207040a2a2a096cb1d041629b2078c0b3090d033e480890b028223f205fc1cb01a5028e00380a2817702ec102820b161502ee533820714fd02ce0228283050a2c92056c97902ee2ae202bc07900ad01960a080648123137c252815b059102065738b0f15060a3c5b64053874a2dba028c03f0175008e01f8041133100364af800d00a213d45d28023004a0d84029895112d206d41b6812112fe05145e888e080a701441ec84fb050612140118041128a019c0f7897880a302b4011c14f00462612006c02506c20d7c1ae81fb040a081c4a289890882036c11f8339001a0b1a011c97312a20f2c060802506be0aac028897900460bdc16e82e3051a145c28e855909b60f6404089550122257a011c3cb01820aac01182e30165008e4a880230366257a011c3cb00a225e4011895500a603044a8835d024204e409a81c508fe148c3ac81a912bd014e1e580c10556033a011c3cb01822544011895f0392072c49b8305130d01461e580c1017e05444aa82f905f60b9c1e580c112a20504155881f01e20a340288517044e2e141ad895f0a5604b41c583890362092c0298535054105461e580c112a2077c49b82ab06ba257c0a882fb130e074c09c82e703660a620a8c3cb017e0302040c951079603044af81410102099c28e414f849a261209ec95d06a609e4270411b80f2009a076c2fb041d024e07682fd0125045e141815e821b001c0df40fd855a0282071c3d50486078c1db40c181c6043401283610182065c16940c18182094c14180fd02f9038e071833e822b0b9c1d440e381c6149c0f6825281c70304129828309b62f8408a80e3022e0434250813f0256056c0014117804a0d840cb82d300760fd4129411583e60f6426d80c101230d74048410d922a0dac48840fd836607ca077c03f030e0f7202cc03b090d00b6016804506e62a92016c019005a0dcc17a402d86e60a0c54d837b06f22a441478ac2804b0ccc012802d1611013620e82ff039a0644251402d805a04341b7802516b100b608b811b022a00b40a080fd038a072c0da835f06ba0ba402684d909ae14e41c7805909560f540778390822f045408d8117021a0dbc1b681a716ea0b3403b82011489045e0168141043201345d381e8822b045c08a4001800201a4073411b821a0db40128b5080d305ac0b18068822f00941ae89dd007e09f41ac828704060cba08ac02515c5044e53a8075146504360d38025164904260a08b95009904160fb831681df0bdc07740fd975e123202cc4d70eb213641da82e905aa021a010c059004103e600c821881ef249c0bb89ae80fb0f1403e40af86f602ba072c3c905bd019e03c8066811f0a1c04740dd936205dc495401585d20bb457e4007800e005206cc2fb130d0276121809c81ab28a40e58a4881a30ca426840cd83660d22065c4291741018e1428062818706e42318141021215e205fc2ab07c902f614384a4816f0a1417940b38a2611fa058c35d06c6) (ReplayFast.packedGroup 6 0x2ae27f80ab0646265c0db81ef148606ec52240ab938e00fc15e8a2681330b0404a8099120e04fc07789d0813311bc27f809911de061c0db801703de030448b8149122102662378904805300341608029164a2c241918a38805300340118095121204fc07789dc80470034160802900aa29340118a4f001a00640a981c111e900a600682c1005102360d9814101a900a602a8a7500aa003453d80190052054c26688e5053e04fc11581c109c2056c0954029803200fc0db81c104be07bc0a988f7037623e2006c109001a00a4046891f030e252c00b80ab12a5023600689b1021200340c3803b153a005c0f3838305ee138424b81c5011a2b1a014c00d00aa04bc014803b001a04240f382f705f602640af89b2813304240c284e10006003424b81c5013104be006805514a904260068aae8053247c4a5803f030e017c0ee80eb0052036600c82ea81ab042403481f0809706fc0d4400d81aa012c00680d9007e24aa06cc0d9125608544bf40d986da052406c81e6815707f403e400d80960354097800d007e248c17381b3022e0ea2006c00d0156248c27f89288157079c17e82f7030a13840c3805f092e14ac07581c512ce24d400c80aa81d3072417e80e8801b000c0f382fb001a052408a896a825f24844ab803f09fe000c0f3895d03de0bec117404b81aa012c097803b030a079c26c82fb024209244f6813d13e904be02580d50076079c17d8121025e057e1a7819c825f000c28e844f13a9042e0bb803b0242061426c8249134606ec10189a680970354085804b007606140f384d905f60bf4124812f1456289409ec36d029104be0bb8075027a271a025c10b01aa05dc01d81e705fa012c4c78a21003204f2025c1770076068c1b2804b030a1364001851d00ea04f44df84bd0245042e02a899b013b00ec0c284ef09c205dc215818701de125c0b6813b013a05f206ac05502162c2406a8973008e04bc0a8803b0242264c0e481cf087a276c0dd89de82a301d4003412f807604840bc88ea824300ec0bb818f030e1384277812f02da06940e3410b821604840a889cb03b628ba0a8c15f0242042c191801913260544498415f80aa29c4090810b00aa0c8c502412182422bec00c89c112b205460bb813d8076063c0c3805f09de03ac1a5816c82430154533410b80aa042c53880751396017c075802881ab25044cf80d502a206d453c81bb14f9042e584810b003200a4075805f0242249202fc03f00bd04860bb82e70366031a02fc18700be068a085c055020306cc06ac17d1281033e01d891c80ab014402a8033008208140ef810b030a13ec0d681c5041e040456340b9821a057c0704099813202345558131158502660468aab037607bc5654039807200f448f4081816e01ee29284f880ab00cc54e402d805a025a028caaf0067015411b8081006601ec02882c1004e01dc04c823d139e08044c84099804e009401e813d021a077c11d405180f6014404c80ef02822d8a04cc10913c501ee03d8229004d01ee028818500f6026410f8148813303d40ef81bb16e101ee06a815f046101560908237010200cc04c80cf00f601dc16089bf00aa288203dc0cf0066020411b8121013202e4119808900f508ce160831a819f02040138033046e048404c80cf05822732067c051030e0024077812502a6033a04cc23d0512014404c825f0465014605c805080db01b418183a3094d0486040823700660484160837304822cba090c12106e608fc120c3c9012e009a11fc055138504860908a23047b010409e4121847a04fc156829f09b21384090812b0376061c0cc423d847a08fc013890c847f01dc481423d82a601dc5874237846e081402083ad09f6007211bc081058208dc019806f137e088c27081870a562bfa11dcb39047308544ea4237806608dc0a4815f01c2020211bc23700de2c0a11bc10b01d908ce586813d15fd007e013802517b6007a117c96302be2582115c2ad09420a7c26c413d879206f200fc3c9003e1152040c081008208ac09e8233045e24a40848920845f01040c284d90492271411780f503fa27ba119c041139e0894491413d845601040198237042a08cc09e4237830e05440bb818f09de05b41028b1484670034086413d827a2602116c3a70912130a115c081045608b41b681490376271c0ef80f513f108b64df81df01ea27540af89d284570104019822d046608dc1b68149030e00241158239003e1272115c97d0456256a11bc04102ee068c1b28b90846708b41b68149046608da11cc8df0456238a11bc95f0456261a119c033030e01041168177031e13bc0b6820506da052410c8b1a845b0104040822d12ae08ac4b5800d029108b60c38177031e13bc0b682051601007e19b801e8433026407640f781ee05e447641bd863e134c0f34081806601040de8081043208b411a81d4845b010410e80f5030a1364270822d046508d6012810c843302040de8033046a0f24020828903aa086404b42358082035410e818704560f840a08b668467278c1248926810306f4020803301020f141ba815f0292025c0ea8231030a087a118c9c301ea279a10fc4e1043e03d45874081837a0104019808101aa0754114c025014503564e181df13d10206020803301020f24144818503aa138403b8097092e06fc198805501a902060de81250172))) (q (q (ReplayFast.packedGroup 6 0x23bc01ac03f070613ec48a8ba1040e2462015c2c1005623c406e88dd036a0362015c2c1007e00ac48780ad040500ae01f82c1000603b401581b502fa2382015c07d123500560388a6d00e2271c04e801500e2001411184ef120a028401580a7163a04b458781730116060c01a40b5874a2c72053c005048a149c0208095160a2c4c0b58b1e80570014038801501422414122852703ae00aa050c217074a042458e401580e2271c00a809d80e200141118073805e029c58e402f805e009a00ac04100e2001403980151392270c26480a1137d00560388073000a027457e801512050276122851d120a2c0407e8b1880e701c44e38071161e00144828041075a13bc12280ed163601cc160814280e7010404e8073162a04f458e4037806e24f2059c52703d9028605980a0802b0054122851c802b00540aa407180c626940318005016a01c402081d7008a02dc02081c111dd02de4e780c711d101c6020818500e227da05ac063044d029e1d280b6810f0dec1e48097014d020e1bd818c80e30e940cb4063807e0dec062402d8182097c59a8063120d00160028a99005a2ad44d68207074a00fc0f181a103061d641bd8070800b00140168b0b074a05d44e04005805a00144f0803d840e0e94041401d817205dc2734005805a02d400e803d00f200141d0403d836602ec53d81ab007a07fa03fc3a501a9007603f802d058206cc5a48b5d164a0b9c064801914f600741d280e6803b06cc1dc83d9010e007406f81fb01b502d60168b5d01e62d6203fc02d007e01fc1d2837b032501fe0f98974805b2c2401689dc809b045c0f7402d805a2aba017c02501d500b601780e9005900be016802505b600fc01782c1009a01fc1bb81d9041a2d2a03fc02505b60b04026837b00fd013601f8019164e2ca40268b2306ee0832026c1b5003210740268a2f00ea29c41748205016901fe01282db03b22c8403f8b4b169a2d1c0c48579073100be017803f019900b6557802d004e2d22053c0eb052a0392016c101005a054c084802f0216029c0fd80ff14f5042e01782a2805b0f041e5810906f606340608b25005a2422084c37b01f5040608081b7021207bc5924109822a2c9a080c03f058200bc06640ff870a036a07cc177126d03de0f98988805700ac16c40ef82862fe458c40eb86f60762074c37b00a100d601a8a2681b300ec0e340b9840e00ec05c40d783660b9c0c483a881970ab4065407180e204da06ac38101cd034629d822c80b70aac173805a81970a7c0cb404982ee0122063c1b303d503160d9820a817305dc0b840b588b206aa041c1b3010502ae0208184813b061426c844c8133081c1d2817e812b0e9407840898392055a041c1ab0eb2066a036c1cb02ad017e1038190802b0a2400a405d81b20c1a02ac0f9022501460128394809f0df40e9404b836a0602021c91302a6260201cc041040a06cc0fa4033828202440b181690a4100b60d982e7023100a601d8224802b00541738b108013002409f809102d2058c1ed4023830a071c0b080b48003045c000400981e205e40ae8008803f06d40654017830a0442006c017001a007c013807905820154011401f803e003400b802900f20114011ca4d0046293a014c0270019007e02880170072003400f802900a2005c01c81df001a00b411a8023155500b60ea800c805300340168029002e00e400f402d802e00e40148aa7001a005c0ea80238792008a014c0171531008e27f802c801b005c0068ab8802f00cc00b8023004e009403c82c10052267c4ce84ff0146268a014c00d002e008c0148027006601e416080770792061c01f804303ba0b2a021c1bd03ba2812014c01700460b040138079004a00cc5328a6709fe028c5354023802e00cc0068b0f0046268416089cd13b211bc47680950105008e006801705822cbc0068017161e010c5a48023007e061c0ee80ef00be06140d1837103ce04ec2708be705520a9c1a2835300da0172011c2ad027e0a7c27083ba802f003400b8023023600a402589cd009e0544041c1671329013e493803b01ed012e0068023023625e40068023024200a608d8b0e8047003401980230216251200bc00d0512005c027811b0052022427f8099124e26544f181c90096020c4f340998236061c01f81dd024224ca044c00d009e00a408d89d9023604844b740298512046c014404f802e00cc0068023009e042c48e404f830e00fc0ee8121125d008e011804f01120cd448e803b03a9022601f809d03c20752027c943013a2682011ca67133e04844a04017801a005c0118075004e13fc0278099011207cc493409983e625da044c03f00ea009c144815f009607cc4be81e512f5013e1448029843a256c0258177162200540dc80c6804700cc0068029004601dc013402380462682014c0890066003415980271505005e144800d002e01d401380ad058e0cec06d80d703f603ac4ec8187007e013c0b640238242250a00bc03302020224019800d0566009c53b400d813200a40068023058202ac4d58a97030e005c0748aab1422025447d80c501722a92055c029015603441918a1481a300a405580991352086c50740ab801a008c04c8029012a26c447f803f038102665578029801a008c02a8029058210ac04c80ab160228cc17e81c9081e067c07483d306820cb40c380d101fd) (ReplayFast.packedGroup 6 0x2a4a00dc21915c5005e00b804515b9005e00b8ae7004e0e9457b401795c6009402083a5002e26f44db80a3026226e200bc025074a005c11184fb003601dc50f84ff0146287200dc01315da2b4c02881e915d1005e02083a507ea149c149830115ce00940078af909fe028c578401386e6006c00e801f0026001401081b3001a0de40468b7b03ee0de400b82c106e6006c00e801f00260014010808d00762602010c1b3099e01ec27d4013953a007400d801f002e0de41b982c1001a00ac010898300262dea010c00d006600a410c898a803f005c00e8379001a0b0400f8ab3153a2ad44a681cb008e034a00fc017003a0b041bc800d06e6007c5aa8b5712e205dc05f802a803f005c00e82c1008e00cc0e7401d86f62b8c00b82c106f6006c1bc8af50026255200dc37b15ce006c0068379153a2af40368abe8037006c00680530029006e1b98379002e0b0400d800d039600745b4814f12ed00761bc80170582019400dc97d03e600340158b72802f008400b801f00362a8c006801d1665008600d8017003e0de4016802f00420bec002803303cd00be002801f003a006a016c239155500860068b2a8037005c00f837906e62ce400680211675005e00f837906e6005c006801b16d22d9c010c3a500be00aa00dc01b003e005c010800d005a00745a7402d82820d8c1ae82ab02f600340294021803e00341b98017156e2ab40178abe802f008400b801f06f20dcc0168ac3001a2b3c017c3a5054900b601080170032007c00d837906e600340168b7b074a01640048042805b0aac28f82e3053e13642b2802c8043005c00f837906e62acc5aa800d003a2d8200bc01f06e60184017800d00620e9401081410066005c585402f805e00c60cd8195002a1d645c281cb17520824078402f874a003455a402d84ba05040d7838b083602c2010c00d16ad007e1bd8add003e00841bc837b15ea0dcc1bd805b15dd00861bd8ae2803f0dec573401d8066025200dc37906e60dec017801b06f20dcc00e801f005a2dc40108aba805b0b9c00683a909b6001412e8211036600ac5af401f96f2007c5b2401d86e600745b1837316a20de41b9806116ed007600282ed0372050404d401b86e60dec1bc802f003a0dcc1bd8379005e006c0168aa080370dcc1bc837b005e006c0188451001a0dcc1748b3716860194015401b95562d0400d8b3880630bec1d385330a622e145d2803115522cdc0a0852b0252023a018cb35074e14cc00d8387152d00be1d5802f15be2b8456b8ad915b6132c546853103720c62017cae715c6040c0308af0805b2c8c00d8b2680570e9400a402180ca2c4200fc06116a500765518b2d1662019457e401b837200341748141018614a40828b4509ae2e941c780bd08660f5a00ac175138d004e01d8218802300fc016400f878e0de40c6400b80062a3a002c9b1000a000c5494005801a002a001c005000626c2002c00300160014007803f06f60f2404b81d4801f00140018045001e2a9c55c81d7002200741108aca80230524070815e801f00140018045007e2a9c0988ac0801709840ba40038006271c00580030152003a005c02f0006271c001800b06f6035c4f2400f86f60212005c00b13a2000e0318003000a00fc1c180728007018c0058011000a2c3c01f8b010032054c1c18003034e13642778527096e257c0a184bb02720dec0998135030607140b681fb01fe29b40498a27009e13e458d400b8016004c4e3400b8026004400d8005001e06c40058175161e06dc00a401b8026007c00282c1010e02d400d401f8026001400f8109016a0b0400d401f80262c3c160803f075a13640774015816a043400a8b1a8037065c0788223006d004e00f80630022004c007800502a20b0400580dd005602bc09c814d0296047c26d801b0152039a00dc37b021a006c0108146803f0b0403189a501ba0dec1028159003e02a408489f2805b0104067402b86f6003c09a813303160294018401180220114482800508de2c0200ec1b701d9005629380d08023007400a802b003a0014008802d006a01241d289d7038206cc00040498196274201ac03d11e500b60eb89ed09fe2742008c02b13ca00740158005021202a4008808113e900ae00e802b002b00541e18067010500ae002801d005600b40db80e7074a24640598b3e805b00fc0db83c10796075c01680828057001400e802b021206dc02980e6805700fc0db810906de074407680951701007600a8005003a00ac01a8049036a274403888ee8093046c47889fb13a6041c1d28264806b00fc0248b3d023606dc05980348093015c1c1804a80570074002802b009204944f989d1009a02644f5404d80d623ba024c049036a274402688ed00e30ab408b851d051501360da804c809323c44f389d3055a0704145803b0a2e24b42ac84c3009227e2035c2ad036a070c07e82e5021e01ac25a81450a3a146417c83d9071e2e84071848c80570014148802a8093038416d402b803a001401f827b1679007600a802b02360b0402480a9033227dc00e892a80930054015811b0582012407980f68093046c038402b80560b0406e89f3036a071c091806903f100ae015803f058202b41018b6a80570014015804900e206d4079817d05822622038c03f030a13ec1098b7e809306dc07682c1009201f44c3402b8056)) (q (ReplayFast.packedGroup 4 0x8c4ee40038006009a009c12700550046014802117c2045c0b283bc801700bc00b40078016001a007c15300170114005801900062b74002801b0029002e00a800b02ce0042005c0050006002c007801d00f202ac52d400f801601e401280390366003c0098a6080170054008800b039200cc008800b001a00c2005c00b005a000c56981b3004a004c0868aea805b002c0018ad3036600b2009c013002100c60448abe805b01fc576401b836600440e4802c8023006c01880750582004200dc01b00a900ce0d9802c8063001401882c1144e00a426d81b301f2048a018c0311442000c50c8a110366003403f8a348063006c0128019053a00c401b8079141a00340ec803306ee00d201bc019148200340018032806b13fc1384031803600c402e403393fe01e450d4031803200f4159401380260732017c013012100b6009809e8057004c0b740298026039a013c9bb004700fc00b4021802609fa008c0130021007e01d8016803b004c0cb40158026005200dc041002d004600880f0802f03c4009c013001a02d413081b300d2008a009c003074a005c0098af715ce046c52e4013874a2bdc00e801305822b72009c01d12aa00ec167801315ba03ec03e801b15e9007619289ba802f005c037801715ba2b541d28af7059e004c07d8af301ea) (ReplayFast.packedGroup 2 0x4800f000a000c0058015000a000c00f802909160f6400b80070022000400981ac800f003400a8005000e084c4b64009803200540028003004600a400b802f0012122c00d820700fe004c0ab401b801a23ca009c11d0025003600680028033)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18260 : (runProg 6 (evenMask 217) (s18260,get4 s18260 0) p18260).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1052 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1058 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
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
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3915 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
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
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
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
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6305 := (m.poolC false [12, 24] [15] 0 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h10 h21 h50 h51 h54 h57 h67 h69 h74 h82 h85 h89 h101 h108 h109 h118 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := posOk (f:=f) (i:=101) ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mpr h101)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u37 := (R u101 Z1871 101)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u117 := (R u119 (R u113 (R u101 Z2719 101) 113) 119)
  have u55 := (R u119 Z2787 119)
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have u102 := (R (R (R u101 (R (R Z1922 u69 69) u97 97) 101) u109 109) u117 117)
  have u103 := (R (R (R u101 (R (R Z1923 u69 69) u97 97) 101) u109 109) u117 117)
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u104 := (R u119 (R u103 (R u101 Z2006 101) 103) 119)
  have u99 := (R u119 (R u103 (R u101 Z2015 101) 103) 119)
  have u111 := (R u119 (R u103 (R u101 Z2017 101) 103) 119)
  have u71 := (R u119 (R u103 (R u101 Z2019 101) 103) 119)
  have good : Claims4 f s18260 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z6018,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u21 Z1480 21),(R Z7296 u89 89),(R u21 Z1480 21),(R u21 Z1480 21)⟩,(R (R Z3023 u51 51) u57 57),Z4526⟩,⟨⟨(R u10 Z475 10),Z6424,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R u96 Z1658 96),Z7468,(R u96 Z1658 96),(R u96 Z1658 96)⟩,Z3323,Z5072⟩,⟨⟨Z749,Z6811,Z749,Z749⟩,⟨Z2209,(R (R (R Z7692 u54 54) u89 89) u118 118),Z2209,Z2209⟩,Z3579,Z5337⟩,⟨⟨(R (R Z1147 u82 82) u118 118),Z7025,(R (R Z1147 u82 82) u118 118),(R (R Z1147 u82 82) u118 118)⟩,⟨Z2645,(R (R Z7848 u54 54) u118 118),Z2645,Z2645⟩,Z3858,Z5695⟩⟩,⟨⟨⟨Z180,(R (R Z6084 u54 54) u118 118),Z180,Z180⟩,⟨(R u32 Z1521 32),(R Z7343 u89 89),(R u32 Z1521 32),(R u32 Z1521 32)⟩,Z3077,Z4751⟩,⟨⟨Z550,(R (R Z6550 u54 54) u118 118),Z550,Z550⟩,⟨(R (R Z1789 u3 3) u51 51),(R (R Z7522 u82 82) u99 99),(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,Z3385,(R Z5133 u109 109)⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R (R Z6890 u71 71) u89 89),(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z2307,(R Z7734 u99 99),Z2307,Z2307⟩,Z3644,Z5404⟩,⟨⟨(R u96 Z1238 96),(R Z7075 u71 71),(R u96 Z1238 96),(R u96 Z1238 96)⟩,Z2679,Z3881,(R Z5743 u109 109)⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),(R Z6168 u71 71),(R u21 (R u1 Z211 1) 21),(R u21 (R u1 Z211 1) 21)⟩,⟨Z1572,Z7382,Z1572,Z1572⟩,(R (R Z3156 u109 109) u117 117),Z4903⟩,⟨⟨Z627,(R (R Z6636 u54 54) u118 118),Z627,Z627⟩,⟨(R u102 (R u101 Z1957 101) 102),(R (R (R Z7552 u54 54) u82 82) u118 118),(R u102 (R u101 Z1957 101) 102),(R u102 (R u101 Z1957 101) 102)⟩,Z3437,Z5197⟩,⟨⟨Z993,(R Z6937 u99 99),Z993,Z993⟩,⟨(R u48 Z2405 48),Z7766,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3733,Z5526⟩,⟨⟨(R (R (R Z1358 u74 74) u82 82) u89 89),(R (R (R Z7119 u71 71) u89 89) u99 99),(R (R (R Z1358 u74 74) u82 82) u89 89),(R (R (R Z1358 u74 74) u82 82) u89 89)⟩,(R u113 Z2924 113),Z4138,Z5849⟩⟩,⟨⟨⟨Z354,Z6310,Z354,Z354⟩,⟨(R u32 Z1628 32),Z7421,(R u32 Z1628 32),(R u32 Z1628 32)⟩,(R u119 Z3248 119),(R Z5007 u109 109)⟩,⟨⟨(R u10 Z676 10),(R (R Z6726 u54 54) u118 118),(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R (R Z2135 u97 97) u109 109),Z7595,(R (R Z2135 u97 97) u109 109),(R (R Z2135 u97 97) u109 109)⟩,Z3505,(R Z5263 u109 109)⟩,⟨⟨(R u21 Z1051 21),(R Z6989 u89 89),(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R u113 Z2510 113),(R Z7796 u99 99),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3793,Z5635⟩,⟨⟨(R u32 Z1419 32),(R (R Z7144 u71 71) u99 99),(R u32 Z1419 32),(R u32 Z1419 32)⟩,Z2988,Z4346,Z5954⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z6038,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1485,(R (R Z7302 u54 54) u118 118),Z1485,Z1485⟩,Z3035,Z4546⟩,⟨⟨Z512,Z6446,Z512,Z512⟩,⟨Z1712,(R (R Z7481 u54 54) u118 118),Z1712,Z1712⟩,Z3327,(R Z5097 u109 109)⟩,⟨⟨Z777,(R (R (R Z6851 u54 54) u99 99) u118 118),Z777,Z777⟩,⟨(R (R (R Z2237 u99 99) u108 108) u111 111),(R (R (R (R Z7700 u54 54) u89 89) u99 99) u118 118),(R (R (R Z2237 u99 99) u108 108) u111 111),(R (R (R Z2237 u99 99) u108 108) u111 111)⟩,Z3615,Z5357⟩,⟨⟨(R Z1173 u55 55),(R (R Z7030 u54 54) u118 118),(R Z1173 u55 55),(R Z1173 u55 55)⟩,(R (R Z2651 u50 50) u51 51),Z3862,Z5704⟩⟩,⟨⟨⟨Z184,(R (R Z6116 u71 71) u82 82),Z184,Z184⟩,⟨(R u32 Z1531 32),(R Z7350 u89 89),(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R Z3104 u108 108),Z4773⟩,⟨⟨(R Z563 u67 67),(R Z6574 u99 99),(R Z563 u67 67),(R Z563 u67 67)⟩,⟨Z1820,(R Z7528 u82 82),Z1820,Z1820⟩,Z3395,(R Z5143 u109 109)⟩,⟨⟨(R (R Z958 u17 17) u51 51),(R Z6895 u71 71),(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R Z2319 u37 37),(R Z7739 u99 99),(R Z2319 u37 37),(R Z2319 u37 37)⟩,Z3654,Z5413⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z7084 u71 71) u82 82) u89 89),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,(R u119 (R u103 Z2821 103) 119),Z3885,Z5747⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u38 38),(R Z6250 u89 89),(R (R Z270 u2 2) u38 38),(R (R Z270 u2 2) u38 38)⟩,⟨(R u32 Z1576 32),Z7395,(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R Z3180 u54 54),(R Z4916 u109 109)⟩,⟨⟨Z634,(R (R Z6656 u54 54) u118 118),Z634,Z634⟩,⟨(R u48 Z2047 48),(R (R (R Z7560 u54 54) u82 82) u118 118),(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3452,Z5224⟩,⟨⟨Z1015,Z6945,Z1015,Z1015⟩,⟨(R u48 Z2457 48),(R (R (R Z7777 u54 54) u99 99) u118 118),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3759,Z5541⟩,⟨⟨Z1374,(R (R Z7125 u71 71) u89 89),Z1374,Z1374⟩,(R u113 Z2936 113),Z4182,Z5857⟩⟩,⟨⟨⟨Z377,Z6344,Z377,Z377⟩,⟨(R u96 Z1643 96),(R Z7437 u89 89),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u48 (R u32 Z3280 32) 48),Z5056⟩,⟨⟨(R Z723 u74 74),(R Z6738 u71 71),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u10 Z2146 10),Z7615,(R u10 Z2146 10),(R u10 Z2146 10)⟩,Z3519,Z5267⟩,⟨⟨(R u21 Z1058 21),(R (R Z6996 u54 54) u118 118),(R u21 Z1058 21),(R u21 Z1058 21)⟩,⟨(R (R u113 (R Z2521 u97 97) 113) u117 117),Z7822,(R (R u113 (R Z2521 u97 97) 113) u117 117),(R (R u113 (R Z2521 u97 97) 113) u117 117)⟩,Z3827,Z5653⟩,⟨⟨(R u32 Z1430 32),(R Z7156 u71 71),(R u32 Z1430 32),(R u32 Z1430 32)⟩,Z2992,Z4426,(R Z5974 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),(R Z6048 u82 82),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1508,(R Z7310 u82 82),Z1508,Z1508⟩,Z3047,(R Z4674 u109 109)⟩,⟨⟨Z531,(R Z6512 u89 89),Z531,Z531⟩,⟨(R u102 Z1749 102),(R Z7495 u82 82),(R u102 Z1749 102),(R u102 Z1749 102)⟩,Z3335,Z5116⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R (R Z6869 u54 54) u118 118),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u48 Z2248 48),(R Z7715 u89 89),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3619,Z5363⟩,⟨⟨(R u32 Z1209 32),(R Z7058 u71 71),(R u32 Z1209 32),(R u32 Z1209 32)⟩,Z2669,Z3868,(R Z5712 u109 109)⟩⟩,⟨⟨⟨(R Z188 u67 67),(R Z6130 u71 71),(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R u32 Z1535 32),Z7355,(R u32 Z1535 32),(R u32 Z1535 32)⟩,Z3109,Z4828⟩,⟨⟨Z590,(R (R (R Z6584 u54 54) u99 99) u118 118),Z590,Z590⟩,⟨Z1834,(R (R Z7536 u82 82) u99 99),Z1834,Z1834⟩,Z3417,Z5147⟩,⟨⟨Z967,(R Z6923 u99 99),Z967,Z967⟩,⟨(R u48 Z2352 48),Z7752,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3697,Z5417⟩,⟨⟨Z1309,(R (R (R (R Z7090 u54 54) u71 71) u82 82) u118 118),Z1309,Z1309⟩,(R u119 (R u103 Z2833 103) 119),Z4062,Z5775⟩⟩,⟨⟨⟨(R u102 Z291 102),(R (R Z6274 u54 54) u118 118),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u32 Z1581 32),(R Z7404 u82 82),(R u32 Z1581 32),(R u32 Z1581 32)⟩,Z3190,Z4942⟩,⟨⟨Z647,(R (R Z6680 u54 54) u118 118),Z647,Z647⟩,⟨Z2084,(R Z7578 u89 89),Z2084,Z2084⟩,Z3462,Z5240⟩,⟨⟨(R Z1036 u82 82),(R (R (R Z6954 u54 54) u82 82) u118 118),(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨(R u48 Z2471 48),(R (R (R Z7782 u54 54) u99 99) u118 118),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3763,Z5574⟩,⟨⟨Z1385,(R (R (R Z7132 u54 54) u71 71) u118 118),Z1385,Z1385⟩,Z2962,Z4210,(R Z5865 u109 109)⟩⟩,⟨⟨⟨(R (R Z404 u71 71) u104 104),(R Z6374 u82 82),(R (R Z404 u71 71) u104 104),(R (R Z404 u71 71) u104 104)⟩,⟨(R u96 Z1649 96),(R Z7444 u99 99),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u112 (R u96 Z3306 96) 112),Z5062⟩,⟨⟨Z738,(R Z6745 u71 71),Z738,Z738⟩,⟨(R (R Z2184 u74 74) u108 108),Z7621,(R (R Z2184 u74 74) u108 108),(R (R Z2184 u74 74) u108 108)⟩,Z3525,(R Z5303 u109 109)⟩,⟨⟨(R u21 (R Z1067 u17 17) 21),(R Z7003 u99 99),(R u21 (R Z1067 u17 17) 21),(R u21 (R Z1067 u17 17) 21)⟩,⟨(R (R Z2574 u82 82) u118 118),Z7830,(R (R Z2574 u82 82) u118 118),(R (R Z2574 u82 82) u118 118)⟩,Z3831,Z5660⟩,⟨⟨(R u96 Z1445 96),(R Z7161 u71 71),(R u96 Z1445 96),(R u96 Z1445 96)⟩,Z2996,(R Z4450 u109 109),Z5992⟩⟩⟩,⟨⟨⟨⟨Z159,(R Z6066 u99 99),Z159,Z159⟩,⟨(R Z1516 u85 85),Z7322,(R Z1516 u85 85),(R Z1516 u85 85)⟩,Z3051,Z4718⟩,⟨⟨Z542,(R Z6532 u89 89),Z542,Z542⟩,⟨Z1758,(R (R (R Z7513 u82 82) u89 89) u99 99),Z1758,Z1758⟩,Z3351,Z5126⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R (R Z6877 u54 54) u118 118),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u48 Z2259 48),(R (R (R Z7724 u54 54) u89 89) u118 118),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3637,Z5372⟩,⟨⟨(R u32 Z1218 32),(R (R Z7068 u71 71) u82 82),(R u32 Z1218 32),(R u32 Z1218 32)⟩,Z2673,Z3877,(R Z5738 u109 109)⟩⟩,⟨⟨⟨(R u1 Z199 1),(R (R (R Z6150 u54 54) u71 71) u118 118),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u96 Z1549 96),(R (R (R Z7365 u54 54) u99 99) u118 118),(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R (R Z3152 u109 109) u117 117),(R Z4863 u109 109)⟩,⟨⟨Z618,(R Z6598 u99 99),Z618,Z618⟩,⟨(R (R (R Z1866 u99 99) u104 104) u108 108),(R (R (R Z7547 u54 54) u82 82) u118 118),(R (R (R Z1866 u99 99) u104 104) u108 108),(R (R (R Z1866 u99 99) u104 104) u108 108)⟩,Z3430,(R Z5185 u109 109)⟩,⟨⟨Z989,(R Z6932 u82 82),Z989,Z989⟩,⟨(R u112 (R u102 Z2388 102) 112),Z7757,(R u112 (R u102 Z2388 102) 112),(R u112 (R u102 Z2388 102) 112)⟩,Z3704,Z5505⟩,⟨⟨(R u10 Z1327 10),(R Z7101 u71 71),(R u10 Z1327 10),(R u10 Z1327 10)⟩,(R Z2865 u55 55),Z4122,Z5785⟩⟩,⟨⟨⟨Z302,(R Z6294 u82 82),Z302,Z302⟩,⟨(R u96 Z1604 96),(R Z7410 u82 82),(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R Z3232 u55 55),Z4984⟩,⟨⟨(R (R Z668 u69 69) u109 109),(R (R Z6688 u54 54) u118 118),(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,⟨Z2112,Z7590,Z2112,Z2112⟩,Z3495,Z5257⟩,⟨⟨(R u21 Z1044 21),(R (R Z6983 u89 89) u99 99),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u49 Z2500 49),(R (R (R Z7788 u54 54) u99 99) u118 118),(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3769,Z5585⟩,⟨⟨(R Z1409 u89 89),(R (R Z7138 u71 71) u99 99),(R Z1409 u89 89),(R Z1409 u89 89)⟩,Z2978,Z4286,Z5871⟩⟩,⟨⟨⟨(R u65 Z450 65),(R Z6396 u82 82),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u96 Z1654 96),(R Z7455 u99 99),(R u96 Z1654 96),(R u96 Z1654 96)⟩,Z3318,(R Z5068 u109 109)⟩,⟨⟨Z743,Z6790,Z743,Z743⟩,⟨Z2191,Z7632,Z2191,Z2191⟩,Z3559,Z5309⟩,⟨⟨(R (R Z1142 u82 82) u85 85),(R (R Z7017 u54 54) u118 118),(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨(R u119 (R u113 Z2612 113) 119),Z7840,(R u119 (R u113 Z2612 113) 119),(R u119 (R u113 Z2612 113) 119)⟩,Z3849,Z5671⟩,⟨⟨(R u96 Z1458 96),(R Z7170 u71 71),(R u96 Z1458 96),(R u96 Z1458 96)⟩,Z3005,Z4470,Z6004⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),Z6020,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17)⟩,⟨Z1482,Z7297,Z1482,Z1482⟩,(R (R Z3025 u51 51) u57 57),Z4530⟩,⟨⟨(R u10 Z478 10),Z6428,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z7469 u54 54) u118 118),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z3324,Z5077⟩,⟨⟨(R Z773 u111 111),(R Z6832 u89 89),(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z2212,(R Z7695 u89 89),Z2212,Z2212⟩,Z3591,Z5342⟩,⟨⟨Z1148,Z7026,Z1148,Z1148⟩,Z2646,Z3859,Z5697⟩⟩,⟨⟨⟨Z181,Z6094,Z181,Z181⟩,⟨(R u32 Z1522 32),(R Z7346 u89 89),(R u32 Z1522 32),(R u32 Z1522 32)⟩,Z3078,Z4757⟩,⟨⟨Z551,(R (R Z6552 u54 54) u118 118),Z551,Z551⟩,⟨(R (R (R Z1791 u3 3) u39 39) u51 51),(R Z7524 u82 82),(R (R (R Z1791 u3 3) u39 39) u51 51),(R (R (R Z1791 u3 3) u39 39) u51 51)⟩,Z3388,Z5137⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R Z6891 u71 71),(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z2311,(R Z7735 u99 99),Z2311,Z2311⟩,Z3647,Z5405⟩,⟨⟨(R u96 Z1245 96),(R Z7076 u71 71),(R u96 Z1245 96),(R u96 Z1245 96)⟩,Z2680,Z3882,(R Z5744 u109 109)⟩⟩,⟨⟨⟨Z247,(R Z6238 u82 82),Z247,Z247⟩,⟨(R u32 Z1573 32),(R (R Z7383 u54 54) u118 118),(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R (R Z3157 u109 109) u117 117),Z4904⟩,⟨⟨Z628,Z6642,Z628,Z628⟩,⟨(R u102 (R u101 Z1959 101) 102),(R Z7555 u82 82),(R u102 (R u101 Z1959 101) 102),(R u102 (R u101 Z1959 101) 102)⟩,Z3439,(R Z5203 u109 109)⟩,⟨⟨Z999,Z6939,Z999,Z999⟩,⟨(R u48 Z2407 48),Z7767,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3735,Z5529⟩,⟨⟨(R (R Z1359 u74 74) u82 82),(R (R Z7121 u71 71) u89 89),(R (R Z1359 u74 74) u82 82),(R (R Z1359 u74 74) u82 82)⟩,(R u113 Z2927 113),Z4146,Z5852⟩⟩,⟨⟨⟨Z356,(R Z6314 u99 99),Z356,Z356⟩,⟨(R u32 Z1629 32),Z7422,(R u32 Z1629 32),(R u32 Z1629 32)⟩,(R Z3260 u111 111),Z5015⟩,⟨⟨(R u10 Z678 10),Z6729,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨Z2136,(R (R (R Z7600 u54 54) u99 99) u118 118),Z2136,Z2136⟩,Z3506,Z5264⟩,⟨⟨(R u21 Z1052 21),(R Z6990 u89 89),(R u21 Z1052 21),(R u21 Z1052 21)⟩,⟨(R u113 Z2512 113),(R (R Z7818 u54 54) u118 118),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3794,Z5637⟩,⟨⟨(R u32 Z1420 32),(R Z7152 u71 71),(R u32 Z1420 32),(R u32 Z1420 32)⟩,Z2989,(R Z4350 u109 109),Z5956⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z6040,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨(R u21 Z1486 21),Z7304,(R u21 Z1486 21),(R u21 Z1486 21)⟩,Z3041,Z4550⟩,⟨⟨Z518,Z6448,Z518,Z518⟩,⟨(R (R (R Z1735 u2 2) u38 38) u50 50),(R (R Z7482 u54 54) u118 118),(R (R (R Z1735 u2 2) u38 38) u50 50),(R (R (R Z1735 u2 2) u38 38) u50 50)⟩,Z3328,Z5104⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z6863,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z2238 u108 108) u111 111),(R (R Z7704 u89 89) u99 99),(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,Z3616,Z5359⟩,⟨⟨(R u119 Z1181 119),Z7036,(R u119 Z1181 119),(R u119 Z1181 119)⟩,(R (R Z2652 u50 50) u51 51),Z3863,Z5706⟩⟩,⟨⟨⟨Z185,(R Z6120 u71 71),Z185,Z185⟩,⟨(R u32 Z1532 32),(R Z7351 u89 89),(R u32 Z1532 32),(R u32 Z1532 32)⟩,Z3105,Z4774⟩,⟨⟨(R Z564 u67 67),(R Z6578 u99 99),(R Z564 u67 67),(R Z564 u67 67)⟩,⟨Z1821,(R Z7529 u82 82),Z1821,Z1821⟩,Z3397,Z5144⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z6896 u54 54) u71 71) u118 118),(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z2348,(R Z7740 u99 99),Z2348,Z2348⟩,Z3656,Z5414⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R Z7085 u71 71) u82 82),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,(R u119 Z2822 119),Z3886,Z5749⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u38 38),(R Z6252 u89 89),(R (R Z272 u2 2) u38 38),(R (R Z272 u2 2) u38 38)⟩,⟨(R u32 Z1577 32),(R Z7398 u82 82),(R u32 Z1577 32),(R u32 Z1577 32)⟩,Z3181,Z4926⟩,⟨⟨Z638,Z6664,Z638,Z638⟩,⟨(R u48 Z2048 48),(R Z7564 u82 82),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3454,(R Z5230 u109 109)⟩,⟨⟨Z1021,(R (R Z6948 u82 82) u89 89),Z1021,Z1021⟩,⟨(R u48 Z2458 48),(R Z7779 u99 99),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3760,Z5547⟩,⟨⟨Z1375,(R (R Z7128 u71 71) u99 99),Z1375,Z1375⟩,Z2946,Z4186,Z5859⟩⟩,⟨⟨⟨Z378,Z6348,Z378,Z378⟩,⟨(R u96 Z1646 96),(R Z7438 u89 89),(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R u48 (R u32 Z3283 32) 48),Z5058⟩,⟨⟨Z724,(R (R Z6739 u71 71) u99 99),Z724,Z724⟩,⟨(R u10 Z2155 10),Z7616,(R u10 Z2155 10),(R u10 Z2155 10)⟩,Z3521,(R Z5272 u109 109)⟩,⟨⟨(R u21 Z1062 21),Z6999,(R u21 Z1062 21),(R u21 Z1062 21)⟩,⟨(R u113 Z2550 113),(R (R Z7824 u54 54) u118 118),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3828,Z5657⟩,⟨⟨(R u32 Z1431 32),(R Z7157 u71 71),(R u32 Z1431 32),(R u32 Z1431 32)⟩,Z2993,Z4431,Z5980⟩⟩⟩,⟨⟨⟨⟨(R (R Z87 u74 74) u82 82),Z6050,(R (R Z87 u74 74) u82 82),(R (R Z87 u74 74) u82 82)⟩,⟨(R (R Z1513 u85 85) u89 89),(R Z7313 u82 82),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,Z3048,Z4686⟩,⟨⟨(R (R Z538 u3 3) u9 9),(R (R (R Z6516 u54 54) u89 89) u118 118),(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u102 Z1751 102),(R (R (R Z7496 u54 54) u82 82) u118 118),(R u102 Z1751 102),(R u102 Z1751 102)⟩,Z3337,Z5117⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z6872,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u48 Z2249 48),(R Z7717 u89 89),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3620,(R Z5368 u109 109)⟩,⟨⟨(R u32 Z1210 32),(R (R Z7059 u71 71) u99 99),(R u32 Z1210 32),(R u32 Z1210 32)⟩,Z2670,Z3873,Z5713⟩⟩,⟨⟨⟨(R Z191 u67 67),(R Z6132 u71 71),(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R u96 Z1546 96),(R (R Z7357 u54 54) u118 118),(R u96 Z1546 96),(R u96 Z1546 96)⟩,Z3113,Z4848⟩,⟨⟨(R (R Z614 u74 74) u108 108),(R Z6590 u99 99),(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨Z1844,(R (R Z7537 u82 82) u99 99),Z1844,Z1844⟩,Z3418,(R Z5173 u109 109)⟩,⟨⟨(R Z985 u67 67),Z6925,(R Z985 u67 67),(R Z985 u67 67)⟩,⟨(R u48 Z2361 48),Z7753,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3699,Z5436⟩,⟨⟨(R u10 Z1315 10),(R (R Z7093 u71 71) u82 82),(R u10 Z1315 10),(R u10 Z1315 10)⟩,(R u119 (R Z2835 u117 117) 119),Z4070,Z5776⟩⟩,⟨⟨⟨(R u102 Z292 102),(R (R Z6276 u54 54) u118 118),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u32 Z1582 32),(R Z7405 u82 82),(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R Z3208 u118 118),Z4953⟩,⟨⟨Z650,(R (R Z6682 u54 54) u118 118),Z650,Z650⟩,⟨(R (R Z2107 u9 9) u57 57),(R Z7581 u89 89),(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,Z3488,(R Z5242 u109 109)⟩,⟨⟨(R Z1037 u82 82),(R Z6957 u82 82),(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨(R u112 Z2479 112),(R Z7784 u99 99),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3764,Z5576⟩,⟨⟨Z1406,(R Z7134 u71 71),Z1406,Z1406⟩,Z2965,(R Z4234 u109 109),(R Z5868 u109 109)⟩⟩,⟨⟨⟨(R Z405 u104 104),(R Z6380 u82 82),(R Z405 u104 104),(R Z405 u104 104)⟩,⟨(R u96 Z1650 96),Z7446,(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R u112 (R u96 Z3309 96) 112),Z5063⟩,⟨⟨Z739,(R Z6747 u71 71),Z739,Z739⟩,⟨(R (R Z2185 u74 74) u108 108),(R (R Z7624 u54 54) u118 118),(R (R Z2185 u74 74) u108 108),(R (R Z2185 u74 74) u108 108)⟩,Z3542,(R Z5304 u109 109)⟩,⟨⟨(R u21 (R Z1068 u17 17) 21),(R (R (R Z7004 u54 54) u99 99) u118 118),(R u21 (R Z1068 u17 17) 21),(R u21 (R Z1068 u17 17) 21)⟩,⟨(R u119 (R u113 Z2602 113) 119),Z7832,(R u119 (R u113 Z2602 113) 119),(R u119 (R u113 Z2602 113) 119)⟩,Z3832,Z5662⟩,⟨⟨(R u96 Z1446 96),(R (R (R Z7164 u54 54) u71 71) u118 118),(R u96 Z1446 96),(R u96 Z1446 96)⟩,Z2997,Z4458,(R Z5994 u99 99)⟩⟩⟩,⟨⟨⟨⟨Z161,Z6074,Z161,Z161⟩,⟨(R (R Z1517 u85 85) u89 89),Z7325,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,Z3052,Z4730⟩,⟨⟨Z544,(R Z6536 u99 99),Z544,Z544⟩,⟨(R Z1762 u97 97),(R (R Z7516 u82 82) u89 89),(R Z1762 u97 97),(R Z1762 u97 97)⟩,Z3352,Z5127⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z6881,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u48 Z2260 48),(R (R (R Z7725 u54 54) u89 89) u118 118),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3639,Z5376⟩,⟨⟨(R u32 Z1219 32),(R (R Z7071 u71 71) u89 89),(R u32 Z1219 32),(R u32 Z1219 32)⟩,Z2674,Z3878,Z5740⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),(R (R (R Z6152 u54 54) u71 71) u118 118),(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,⟨(R u96 Z1556 96),(R Z7369 u99 99),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R Z3153 u117 117),Z4865⟩,⟨⟨Z620,(R Z6600 u99 99),Z620,Z620⟩,⟨(R (R (R Z1869 u99 99) u104 104) u108 108),(R Z7549 u82 82),(R (R (R Z1869 u99 99) u104 104) u108 108),(R (R (R Z1869 u99 99) u104 104) u108 108)⟩,Z3433,(R Z5186 u109 109)⟩,⟨⟨Z990,Z6933,Z990,Z990⟩,⟨(R u112 (R u102 Z2389 102) 112),Z7758,(R u112 (R u102 Z2389 102) 112),(R u112 (R u102 Z2389 102) 112)⟩,Z3706,Z5508⟩,⟨⟨(R (R (R Z1354 u74 74) u82 82) u89 89),(R (R (R Z7102 u54 54) u71 71) u118 118),(R (R (R Z1354 u74 74) u82 82) u89 89),(R (R (R Z1354 u74 74) u82 82) u89 89)⟩,(R Z2866 u54 54),Z4123,Z5786⟩⟩,⟨⟨⟨Z308,(R Z6305 u89 89),Z308,Z308⟩,⟨(R u96 Z1605 96),(R Z7412 u89 89),(R u96 Z1605 96),(R u96 Z1605 96)⟩,Z3234,Z4996⟩,⟨⟨(R (R Z669 u69 69) u109 109),Z6712,(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,⟨(R (R Z2130 u97 97) u109 109),Z7591,(R (R Z2130 u97 97) u109 109),(R (R Z2130 u97 97) u109 109)⟩,Z3496,Z5258⟩,⟨⟨(R u21 Z1045 21),(R Z6985 u89 89),(R u21 Z1045 21),(R u21 Z1045 21)⟩,⟨(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),(R (R (R Z7789 u54 54) u99 99) u118 118),(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57)⟩,Z3771,Z5597⟩,⟨⟨Z1411,(R (R Z7139 u71 71) u99 99),Z1411,Z1411⟩,Z2979,Z4318,Z5872⟩⟩,⟨⟨⟨(R (R Z455 u74 74) u89 89),(R Z6408 u89 89),(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R u96 Z1655 96),(R (R (R Z7456 u54 54) u99 99) u118 118),(R u96 Z1655 96),(R u96 Z1655 96)⟩,Z3319,Z5069⟩,⟨⟨Z746,(R Z6796 u82 82),Z746,Z746⟩,⟨Z2203,(R (R Z7688 u89 89) u99 99),Z2203,Z2203⟩,Z3560,Z5312⟩,⟨⟨(R (R (R Z1143 u82 82) u85 85) u118 118),Z7019,(R (R (R Z1143 u82 82) u85 85) u118 118),(R (R (R Z1143 u82 82) u85 85) u118 118)⟩,⟨(R u119 (R u113 Z2614 113) 119),Z7842,(R u119 (R u113 Z2614 113) 119),(R u119 (R u113 Z2614 113) 119)⟩,Z3852,Z5687⟩,⟨⟨Z1466,(R Z7171 u71 71),Z1466,Z1466⟩,Z3006,(R Z4494 u109 109),Z6006⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z6026,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u21 Z1483 21),(R Z7298 u99 99),(R u21 Z1483 21),(R u21 Z1483 21)⟩,Z3031,(R Z4534 u109 109)⟩,⟨⟨(R u10 (R (R Z483 u2 2) u9 9) 10),(R (R Z6432 u54 54) u118 118),(R u10 (R (R Z483 u2 2) u9 9) 10),(R u10 (R (R Z483 u2 2) u9 9) 10)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z7473,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z3325,Z5078⟩,⟨⟨(R (R Z774 u71 71) u111 111),(R (R (R Z6834 u54 54) u89 89) u118 118),(R (R Z774 u71 71) u111 111),(R (R Z774 u71 71) u111 111)⟩,⟨Z2231,(R Z7696 u89 89),Z2231,Z2231⟩,Z3613,Z5352⟩,⟨⟨(R u21 Z1159 21),(R (R Z7028 u54 54) u118 118),(R u21 Z1159 21),(R u21 Z1159 21)⟩,Z2647,Z3860,(R Z5701 u109 109)⟩⟩,⟨⟨⟨Z182,(R Z6108 u71 71),Z182,Z182⟩,⟨(R u32 Z1523 32),(R Z7347 u89 89),(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R Z3101 u108 108),Z4758⟩,⟨⟨Z557,Z6560,Z557,Z557⟩,⟨Z1818,(R Z7525 u82 82),Z1818,Z1818⟩,Z3393,Z5138⟩,⟨⟨Z936,(R (R Z6892 u71 71) u99 99),Z936,Z936⟩,⟨Z2314,(R (R (R Z7736 u54 54) u99 99) u118 118),Z2314,Z2314⟩,Z3649,(R Z5409 u109 109)⟩,⟨⟨Z1255,(R (R (R Z7077 u54 54) u71 71) u118 118),Z1255,Z1255⟩,(R u49 (R u21 Z2699 21) 49),Z3883,(R Z5745 u109 109)⟩⟩,⟨⟨⟨Z255,(R Z6240 u82 82),Z255,Z255⟩,⟨(R u32 Z1574 32),(R (R Z7389 u54 54) u118 118),(R u32 Z1574 32),(R u32 Z1574 32)⟩,Z3158,Z4910⟩,⟨⟨Z632,Z6646,Z632,Z632⟩,⟨(R u102 Z1968 102),(R (R (R Z7558 u54 54) u82 82) u118 118),(R u102 Z1968 102),(R u102 Z1968 102)⟩,Z3445,Z5211⟩,⟨⟨Z1005,(R (R Z6941 u54 54) u118 118),Z1005,Z1005⟩,⟨(R u48 Z2408 48),Z7768,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3756,(R Z5537 u109 109)⟩,⟨⟨Z1360,(R (R Z7122 u71 71) u89 89),Z1360,Z1360⟩,(R u113 Z2930 113),Z4147,(R Z5855 u109 109)⟩⟩,⟨⟨⟨Z357,(R Z6316 u99 99),Z357,Z357⟩,⟨(R u32 Z1631 32),(R Z7434 u89 89),(R u32 Z1631 32),(R u32 Z1631 32)⟩,Z3264,(R Z5016 u109 109)⟩,⟨⟨Z695,(R Z6733 u71 71),Z695,Z695⟩,⟨Z2144,(R Z7604 u99 99),Z2144,Z2144⟩,Z3515,Z5265⟩,⟨⟨(R u21 Z1056 21),(R Z6991 u89 89),(R u21 Z1056 21),(R u21 Z1056 21)⟩,⟨(R u113 Z2514 113),Z7820,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3799,Z5649⟩,⟨⟨(R u32 Z1425 32),(R (R (R Z7153 u54 54) u71 71) u118 118),(R u32 Z1425 32),(R u32 Z1425 32)⟩,Z2990,Z4362,(R Z5958 u71 71)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z6042,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1489,Z7306,Z1489,Z1489⟩,Z3044,(R Z4654 u109 109)⟩,⟨⟨Z519,(R Z6494 u89 89),Z519,Z519⟩,⟨(R (R Z1736 u2 2) u50 50),(R Z7491 u82 82),(R (R Z1736 u2 2) u50 50),(R (R Z1736 u2 2) u50 50)⟩,Z3331,Z5105⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R (R Z6864 u54 54) u118 118),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R (R Z2240 u99 99) u108 108) u111 111),(R Z7712 u89 89),(R (R (R Z2240 u99 99) u108 108) u111 111),(R (R (R Z2240 u99 99) u108 108) u111 111)⟩,Z3617,Z5360⟩,⟨⟨(R u119 Z1192 119),(R (R Z7054 u71 71) u82 82),(R u119 Z1192 119),(R u119 Z1192 119)⟩,Z2660,Z3864,Z5707⟩⟩,⟨⟨⟨Z186,(R (R Z6126 u71 71) u89 89),Z186,Z186⟩,⟨(R u32 Z1533 32),(R Z7352 u89 89),(R u32 Z1533 32),(R u32 Z1533 32)⟩,Z3107,Z4778⟩,⟨⟨Z565,(R Z6580 u99 99),Z565,Z565⟩,⟨Z1822,(R (R Z7532 u82 82) u99 99),Z1822,Z1822⟩,Z3399,Z5145⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R Z6898 u71 71),(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u48 Z2349 48),Z7748,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3658,Z5415⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z7086 u71 71) u82 82) u99 99),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,(R u119 (R u103 Z2823 103) 119),Z3915,Z5751⟩⟩,⟨⟨⟨Z284,Z6254,Z284,Z284⟩,⟨(R u32 Z1578 32),(R Z7401 u82 82),(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R Z3182 u54 54),Z4927⟩,⟨⟨(R Z644 u9 9),Z6668,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u48 Z2050 48),(R Z7565 u82 82),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3456,Z5236⟩,⟨⟨Z1023,(R (R Z6950 u82 82) u99 99),Z1023,Z1023⟩,⟨(R u48 Z2461 48),(R Z7780 u99 99),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3761,Z5548⟩,⟨⟨Z1376,(R Z7130 u71 71),Z1376,Z1376⟩,Z2958,Z4194,Z5860⟩⟩,⟨⟨⟨Z379,(R Z6362 u82 82),Z379,Z379⟩,⟨(R u96 Z1647 96),(R (R (R Z7439 u54 54) u89 89) u118 118),(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R u48 (R u32 Z3284 32) 48),Z5059⟩,⟨⟨Z735,(R Z6741 u71 71),Z735,Z735⟩,⟨(R u10 Z2156 10),Z7617,(R u10 Z2156 10),(R u10 Z2156 10)⟩,Z3522,(R Z5293 u109 109)⟩,⟨⟨(R u21 (R Z1063 u17 17) 21),Z7000,(R u21 (R Z1063 u17 17) 21),(R u21 (R Z1063 u17 17) 21)⟩,⟨(R u113 Z2551 113),(R (R Z7825 u54 54) u118 118),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3829,(R Z5658 u109 109)⟩,⟨⟨(R u32 Z1432 32),(R (R (R Z7158 u54 54) u71 71) u118 118),(R u32 Z1432 32),(R u32 Z1432 32)⟩,Z2994,Z4442,(R Z5986 u89 89)⟩⟩⟩,⟨⟨⟨⟨Z141,(R Z6058 u89 89),Z141,Z141⟩,⟨(R (R Z1514 u85 85) u89 89),(R (R (R Z7315 u54 54) u82 82) u118 118),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,Z3049,(R Z4702 u109 109)⟩,⟨⟨Z539,(R Z6524 u89 89),Z539,Z539⟩,⟨(R u102 Z1755 102),(R Z7498 u82 82),(R u102 Z1755 102),(R u102 Z1755 102)⟩,Z3339,Z5120⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R (R Z6875 u54 54) u118 118),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u48 Z2254 48),(R (R (R Z7718 u54 54) u89 89) u118 118),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3632,Z5369⟩,⟨⟨(R u32 Z1215 32),(R Z7061 u71 71),(R u32 Z1215 32),(R u32 Z1215 32)⟩,Z2671,Z3874,Z5714⟩⟩,⟨⟨⟨(R Z192 u67 67),(R (R Z6136 u71 71) u99 99),(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u96 Z1547 96),Z7361,(R u96 Z1547 96),(R u96 Z1547 96)⟩,Z3115,(R Z4854 u109 109)⟩,⟨⟨(R Z616 u108 108),(R Z6592 u99 99),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1860,(R (R Z7538 u82 82) u99 99),Z1860,Z1860⟩,Z3420,(R Z5183 u109 109)⟩,⟨⟨(R Z986 u67 67),Z6926,(R Z986 u67 67),(R Z986 u67 67)⟩,⟨(R u48 Z2364 48),(R (R Z7754 u54 54) u118 118),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3701,Z5453⟩,⟨⟨Z1316,(R (R Z7094 u71 71) u82 82),Z1316,Z1316⟩,(R (R Z2862 u54 54) u55 55),Z4078,(R Z5780 u109 109)⟩⟩,⟨⟨⟨(R u102 Z293 102),Z6288,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u96 Z1601 96),(R (R (R Z7406 u54 54) u82 82) u118 118),(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R Z3210 u118 118),Z4956⟩,⟨⟨(R Z665 u69 69),(R (R Z6684 u54 54) u118 118),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R (R Z2108 u9 9) u57 57),(R (R (R Z7583 u54 54) u89 89) u118 118),(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,Z3489,Z5247⟩,⟨⟨Z1040,(R (R Z6966 u54 54) u118 118),Z1040,Z1040⟩,⟨(R u112 Z2480 112),(R Z7785 u99 99),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3765,Z5581⟩,⟨⟨(R Z1407 u89 89),(R Z7135 u71 71),(R Z1407 u89 89),(R Z1407 u89 89)⟩,(R (R Z2970 u50 50) u57 57),Z4246,Z5869⟩⟩,⟨⟨⟨(R u65 Z443 65),(R Z6390 u82 82),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u96 Z1651 96),(R (R Z7448 u54 54) u118 118),(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R u112 (R u96 Z3310 96) 112),Z5066⟩,⟨⟨Z740,(R Z6779 u82 82),Z740,Z740⟩,⟨(R (R Z2188 u74 74) u108 108),(R (R Z7625 u54 54) u118 118),(R (R Z2188 u74 74) u108 108),(R (R Z2188 u74 74) u108 108)⟩,Z3553,(R Z5305 u109 109)⟩,⟨⟨Z1095,(R Z7008 u99 99),Z1095,Z1095⟩,⟨(R u113 Z2603 113),(R (R Z7834 u54 54) u118 118),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3842,Z5668⟩,⟨⟨(R u96 Z1452 96),(R (R (R Z7165 u54 54) u71 71) u118 118),(R u96 Z1452 96),(R u96 Z1452 96)⟩,Z2998,Z4462,(R Z5996 u99 99)⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z6080,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R (R Z1518 u85 85) u89 89),Z7326,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,Z3054,Z4741⟩,⟨⟨Z545,Z6546,Z545,Z545⟩,⟨(R (R Z1786 u39 39) u51 51),(R (R (R (R Z7517 u54 54) u82 82) u89 89) u118 118),(R (R Z1786 u39 39) u51 51),(R (R Z1786 u39 39) u51 51)⟩,Z3375,Z5128⟩,⟨⟨Z894,(R Z6886 u71 71),Z894,Z894⟩,⟨(R u48 Z2261 48),(R (R (R Z7726 u54 54) u89 89) u118 118),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3641,(R Z5377 u109 109)⟩,⟨⟨(R u32 Z1221 32),(R Z7072 u71 71),(R u32 Z1221 32),(R u32 Z1221 32)⟩,Z2675,Z3879,Z5741⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z6158 u71 71),(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u96 Z1557 96),Z7377,(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R Z3154 u109 109),Z4866⟩,⟨⟨Z621,Z6630,Z621,Z621⟩,⟨(R (R Z1870 u104 104) u108 108),(R Z7550 u82 82),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,Z3434,Z5189⟩,⟨⟨Z991,(R Z6935 u89 89),Z991,Z991⟩,⟨(R u48 Z2402 48),(R (R Z7760 u54 54) u118 118),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3716,Z5511⟩,⟨⟨(R (R Z1356 u74 74) u89 89),(R Z7106 u71 71),(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,(R (R Z2892 u104 104) u118 118),Z4126,Z5787⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u39 39),(R Z6307 u89 89),(R (R Z323 u3 3) u39 39),(R (R Z323 u3 3) u39 39)⟩,⟨(R u96 Z1608 96),(R (R Z7418 u54 54) u118 118),(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R Z3235 u55 55),Z5001⟩,⟨⟨(R (R Z670 u69 69) u109 109),(R Z6713 u71 71),(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,⟨(R Z2133 u97 97),(R (R Z7592 u54 54) u118 118),(R Z2133 u97 97),(R Z2133 u97 97)⟩,Z3498,Z5261⟩,⟨⟨(R u21 Z1046 21),(R Z6986 u89 89),(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R u113 Z2506 113),(R (R (R Z7790 u54 54) u99 99) u118 118),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3773,Z5598⟩,⟨⟨Z1413,(R (R (R (R Z7140 u54 54) u71 71) u99 99) u118 118),Z1413,Z1413⟩,Z2984,Z4326,Z5930⟩⟩,⟨⟨⟨(R u10 Z471 10),Z6410,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R u96 Z1656 96),(R Z7458 u99 99),(R u96 Z1656 96),(R u96 Z1656 96)⟩,Z3320,Z5070⟩,⟨⟨Z747,(R Z6799 u82 82),Z747,Z747⟩,⟨Z2204,(R Z7690 u89 89),Z2204,Z2204⟩,Z3561,Z5330⟩,⟨⟨(R (R (R Z1144 u82 82) u85 85) u118 118),Z7020,(R (R (R Z1144 u82 82) u85 85) u118 118),(R (R (R Z1144 u82 82) u85 85) u118 118)⟩,⟨(R u113 Z2616 113),(R (R Z7846 u54 54) u118 118),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3854,Z5692⟩,⟨⟨Z1476,(R Z7293 u82 82),Z1476,Z1476⟩,Z3009,Z4510,Z6008⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z6030 u71 71),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u21 Z1484 21),Z7301,(R u21 Z1484 21),(R u21 Z1484 21)⟩,Z3032,(R Z4535 u109 109)⟩,⟨⟨(R u10 (R (R Z484 u2 2) u9 9) 10),Z6444,(R u10 (R (R Z484 u2 2) u9 9) 10),(R u10 (R (R Z484 u2 2) u9 9) 10)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z7474 u54 54) u118 118),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z3326,Z5089⟩,⟨⟨(R (R Z775 u71 71) u111 111),(R (R Z6843 u54 54) u118 118),(R (R Z775 u71 71) u111 111),(R (R Z775 u71 71) u111 111)⟩,⟨(R (R (R Z2236 u99 99) u108 108) u111 111),(R (R Z7699 u89 89) u99 99),(R (R (R Z2236 u99 99) u108 108) u111 111),(R (R (R Z2236 u99 99) u108 108) u111 111)⟩,Z3614,Z5353⟩,⟨⟨(R u21 Z1160 21),(R (R Z7029 u54 54) u118 118),(R u21 Z1160 21),(R u21 Z1160 21)⟩,Z2648,Z3861,Z5702⟩⟩,⟨⟨⟨Z183,(R (R Z6114 u71 71) u82 82),Z183,Z183⟩,⟨(R u32 Z1530 32),(R (R (R Z7348 u54 54) u89 89) u118 118),(R u32 Z1530 32),(R u32 Z1530 32)⟩,(R Z3103 u108 108),(R Z4763 u109 109)⟩,⟨⟨(R Z559 u67 67),Z6568,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨Z1819,(R (R (R Z7526 u54 54) u82 82) u118 118),Z1819,Z1819⟩,Z3394,Z5141⟩,⟨⟨Z941,(R Z6894 u71 71),Z941,Z941⟩,⟨(R Z2316 u37 37),(R Z7738 u99 99),(R Z2316 u37 37),(R Z2316 u37 37)⟩,Z3651,Z5412⟩,⟨⟨(R (R Z1275 u9 9) u17 17),(R Z7079 u71 71),(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,(R u119 Z2818 119),Z3884,(R Z5746 u109 109)⟩⟩,⟨⟨⟨Z261,Z6244,Z261,Z261⟩,⟨(R u32 Z1575 32),(R (R Z7390 u54 54) u118 118),(R u32 Z1575 32),(R u32 Z1575 32)⟩,Z3165,Z4911⟩,⟨⟨Z633,Z6652,Z633,Z633⟩,⟨(R (R (R u102 Z1976 102) u104 104) u118 118),(R (R (R Z7559 u54 54) u82 82) u118 118),(R (R (R u102 Z1976 102) u104 104) u118 118),(R (R (R u102 Z1976 102) u104 104) u118 118)⟩,Z3451,(R Z5217 u109 109)⟩,⟨⟨Z1008,Z6943,Z1008,Z1008⟩,⟨(R u48 Z2411 48),(R Z7776 u99 99),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3758,Z5540⟩,⟨⟨Z1371,(R (R (R (R Z7123 u54 54) u71 71) u89 89) u118 118),Z1371,Z1371⟩,(R u113 Z2933 113),(R Z4170 u109 109),(R Z5856 u109 109)⟩⟩,⟨⟨⟨Z359,(R (R Z6330 u54 54) u118 118),Z359,Z359⟩,⟨(R u32 Z1642 32),(R (R Z7435 u89 89) u99 99),(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R u48 (R u32 Z3274 32) 48),Z5053⟩,⟨⟨(R Z720 u74 74),(R (R Z6737 u71 71) u89 89),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u10 Z2145 10),(R (R Z7613 u54 54) u118 118),(R u10 Z2145 10),(R u10 Z2145 10)⟩,Z3517,Z5266⟩,⟨⟨(R u21 Z1057 21),Z6995,(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R u113 Z2519 113),Z7821,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3823,Z5652⟩,⟨⟨(R u32 Z1426 32),(R Z7155 u71 71),(R u32 Z1426 32),(R u32 Z1426 32)⟩,Z2991,Z4422,Z5970⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),(R Z6046 u82 82),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1502,(R (R Z7309 u82 82) u89 89),Z1502,Z1502⟩,Z3046,Z4666⟩,⟨⟨Z522,(R Z6506 u89 89),Z522,Z522⟩,⟨(R (R (R Z1737 u2 2) u38 38) u50 50),(R Z7494 u82 82),(R (R (R Z1737 u2 2) u38 38) u50 50),(R (R (R Z1737 u2 2) u38 38) u50 50)⟩,Z3333,(R Z5110 u109 109)⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z6866,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u48 Z2243 48),(R (R (R Z7713 u54 54) u89 89) u118 118),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3618,Z5362⟩,⟨⟨(R (R Z1195 u71 71) u85 85),(R (R Z7057 u71 71) u89 89),(R (R Z1195 u71 71) u85 85),(R (R Z1195 u71 71) u85 85)⟩,Z2664,Z3866,Z5711⟩⟩,⟨⟨⟨Z187,(R (R Z6128 u71 71) u89 89),Z187,Z187⟩,⟨(R u32 Z1534 32),(R Z7353 u99 99),(R u32 Z1534 32),(R u32 Z1534 32)⟩,Z3108,(R Z4779 u109 109)⟩,⟨⟨(R u10 Z567 10),(R (R (R Z6582 u54 54) u99 99) u118 118),(R u10 Z567 10),(R u10 Z567 10)⟩,⟨Z1828,(R (R (R (R Z7534 u54 54) u82 82) u99 99) u118 118),Z1828,Z1828⟩,Z3412,Z5146⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z6917,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u48 Z2351 48),(R (R Z7749 u54 54) u118 118),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3660,Z5416⟩,⟨⟨Z1307,(R (R Z7088 u71 71) u82 82),Z1307,Z1307⟩,(R u119 (R u103 Z2830 103) 119),Z3998,Z5752⟩⟩,⟨⟨⟨(R u102 Z288 102),Z6272,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u32 Z1580 32),(R (R Z7402 u82 82) u99 99),(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R Z3184 u54 54),(R Z4932 u109 109)⟩,⟨⟨Z645,Z6672,Z645,Z645⟩,⟨Z2083,(R Z7566 u82 82),Z2083,Z2083⟩,Z3460,Z5237⟩,⟨⟨Z1025,(R Z6952 u82 82),Z1025,Z1025⟩,⟨(R u48 Z2466 48),(R Z7781 u99 99),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3762,Z5573⟩,⟨⟨Z1380,(R Z7131 u71 71),Z1380,Z1380⟩,Z2959,Z4202,Z5862⟩⟩,⟨⟨⟨(R (R Z403 u71 71) u104 104),(R (R Z6366 u82 82) u99 99),(R (R Z403 u71 71) u104 104),(R (R Z403 u71 71) u104 104)⟩,⟨(R u96 Z1648 96),(R Z7443 u89 89),(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R u112 (R u96 Z3300 96) 112),Z5060⟩,⟨⟨Z736,(R (R (R Z6743 u54 54) u71 71) u118 118),Z736,Z736⟩,⟨Z2170,(R (R Z7618 u54 54) u118 118),Z2170,Z2170⟩,Z3524,(R Z5298 u109 109)⟩,⟨⟨(R u21 (R Z1064 u17 17) 21),(R Z7002 u99 99),(R u21 (R Z1064 u17 17) 21),(R u21 (R Z1064 u17 17) 21)⟩,⟨(R u113 Z2556 113),(R (R Z7826 u54 54) u118 118),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3830,Z5659⟩,⟨⟨(R u96 Z1444 96),(R Z7160 u71 71),(R u96 Z1444 96),(R u96 Z1444 96)⟩,Z2995,Z4446,Z5990⟩⟩⟩,⟨⟨⟨⟨Z158,Z6062,Z158,Z158⟩,⟨(R Z1515 u89 89),(R Z7319 u82 82),(R Z1515 u89 89),(R Z1515 u89 89)⟩,Z3050,(R Z4706 u109 109)⟩,⟨⟨Z541,(R Z6528 u89 89),Z541,Z541⟩,⟨(R u102 Z1756 102),(R (R Z7512 u82 82) u89 89),(R u102 Z1756 102),(R u102 Z1756 102)⟩,Z3341,(R Z5122 u109 109)⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R (R Z6876 u54 54) u118 118),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u48 Z2255 48),(R Z7721 u89 89),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3633,Z5370⟩,⟨⟨(R u32 Z1216 32),(R (R (R Z7063 u54 54) u71 71) u118 118),(R u32 Z1216 32),(R u32 Z1216 32)⟩,Z2672,Z3875,(R Z5733 u109 109)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z6148 u71 71),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u96 Z1548 96),(R Z7363 u99 99),(R u96 Z1548 96),(R u96 Z1548 96)⟩,Z3121,Z4861⟩,⟨⟨(R (R Z617 u74 74) u108 108),(R Z6596 u99 99),(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨(R (R (R Z1865 u99 99) u104 104) u108 108),(R Z7546 u82 82),(R (R (R Z1865 u99 99) u104 104) u108 108),(R (R (R Z1865 u99 99) u104 104) u108 108)⟩,Z3424,(R Z5184 u109 109)⟩,⟨⟨(R Z988 u67 67),(R (R Z6927 u54 54) u118 118),(R Z988 u67 67),(R Z988 u67 67)⟩,⟨(R u112 (R u102 Z2385 102) 112),Z7756,(R u112 (R u102 Z2385 102) 112),(R u112 (R u102 Z2385 102) 112)⟩,Z3703,(R Z5459 u109 109)⟩,⟨⟨(R u10 Z1317 10),(R Z7100 u71 71),(R u10 Z1317 10),(R u10 Z1317 10)⟩,(R (R Z2864 u54 54) u55 55),Z4083,Z5784⟩⟩,⟨⟨⟨(R Z294 u69 69),Z6290,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u96 Z1602 96),(R Z7408 u82 82),(R u96 Z1602 96),(R u96 Z1602 96)⟩,Z3211,Z4981⟩,⟨⟨(R (R Z666 u69 69) u109 109),(R (R Z6686 u54 54) u118 118),(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,⟨(R (R Z2109 u9 9) u57 57),(R Z7588 u99 99),(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,Z3493,(R Z5253 u109 109)⟩,⟨⟨(R Z1041 u82 82),(R Z6982 u89 89),(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨(R u112 (R (R (R Z2487 u104 104) u108 108) u111 111) 112),(R Z7786 u99 99),(R u112 (R (R (R Z2487 u104 104) u108 108) u111 111) 112),(R u112 (R (R (R Z2487 u104 104) u108 108) u111 111) 112)⟩,Z3767,Z5583⟩,⟨⟨(R Z1408 u89 89),(R Z7136 u71 71),(R Z1408 u89 89),(R Z1408 u89 89)⟩,(R (R Z2971 u50 50) u57 57),Z4262,Z5870⟩⟩,⟨⟨⟨(R u65 Z447 65),(R Z6392 u82 82),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u96 Z1653 96),(R Z7454 u99 99),(R u96 Z1653 96),(R u96 Z1653 96)⟩,Z3317,Z5067⟩,⟨⟨Z742,Z6787,Z742,Z742⟩,⟨Z2189,(R (R Z7626 u54 54) u118 118),Z2189,Z2189⟩,Z3555,(R Z5306 u109 109)⟩,⟨⟨(R u21 Z1101 21),Z7016,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u113 Z2605 113),(R (R Z7835 u54 54) u118 118),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3847,Z5669⟩,⟨⟨(R u96 Z1457 96),(R (R (R Z7166 u54 54) u71 71) u118 118),(R u96 Z1457 96),(R u96 Z1457 96)⟩,Z2999,Z4466,Z6002⟩⟩⟩,⟨⟨⟨⟨Z179,(R (R Z6081 u54 54) u118 118),Z179,Z179⟩,⟨(R u32 Z1520 32),Z7331,(R u32 Z1520 32),(R u32 Z1520 32)⟩,Z3075,Z4745⟩,⟨⟨Z548,Z6548,Z548,Z548⟩,⟨(R (R (R Z1788 u3 3) u39 39) u51 51),(R (R Z7519 u82 82) u89 89),(R (R (R Z1788 u3 3) u39 39) u51 51),(R (R (R Z1788 u3 3) u39 39) u51 51)⟩,Z3384,Z5132⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R (R Z6887 u71 71) u82 82),(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z2305,(R Z7732 u89 89),Z2305,Z2305⟩,Z3642,Z5381⟩,⟨⟨(R u96 Z1232 96),(R (R Z7073 u71 71) u99 99),(R u96 Z1232 96),(R u96 Z1232 96)⟩,Z2676,Z3880,Z5742⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),(R Z6164 u71 71),(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,⟨(R u96 Z1561 96),(R (R Z7378 u54 54) u118 118),(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R (R Z3155 u109 109) u117 117),Z4900⟩,⟨⟨Z622,(R (R Z6634 u54 54) u118 118),Z622,Z622⟩,⟨(R u102 (R u101 Z1955 101) 102),(R Z7551 u82 82),(R u102 (R u101 Z1955 101) 102),(R u102 (R u101 Z1955 101) 102)⟩,Z3436,Z5192⟩,⟨⟨Z992,Z6936,Z992,Z992⟩,⟨(R u48 Z2404 48),(R (R Z7762 u54 54) u118 118),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3719,Z5521⟩,⟨⟨(R (R (R Z1357 u74 74) u82 82) u89 89),(R (R Z7118 u71 71) u89 89),(R (R (R Z1357 u74 74) u82 82) u89 89),(R (R (R Z1357 u74 74) u82 82) u89 89)⟩,(R u113 Z2921 113),Z4130,Z5788⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u39 39),(R Z6308 u89 89),(R (R Z326 u3 3) u39 39),(R (R Z326 u3 3) u39 39)⟩,⟨(R u32 Z1627 32),Z7420,(R u32 Z1627 32),(R u32 Z1627 32)⟩,(R Z3236 u55 55),Z5002⟩,⟨⟨Z671,(R Z6720 u89 89),Z671,Z671⟩,⟨(R (R Z2134 u97 97) u109 109),Z7594,(R (R Z2134 u97 97) u109 109),(R (R Z2134 u97 97) u109 109)⟩,Z3500,Z5262⟩,⟨⟨(R u21 Z1050 21),(R (R (R Z6987 u54 54) u89 89) u118 118),(R u21 Z1050 21),(R u21 Z1050 21)⟩,⟨(R u113 Z2508 113),(R Z7795 u99 99),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3774,(R Z5603 u109 109)⟩,⟨⟨(R u32 Z1414 32),(R (R Z7142 u71 71) u99 99),(R u32 Z1414 32),(R u32 Z1414 32)⟩,Z2985,Z4342,Z5951⟩⟩,⟨⟨⟨(R u10 Z472 10),(R Z6416 u99 99),(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R u96 Z1657 96),(R Z7460 u99 99),(R u96 Z1657 96),(R u96 Z1657 96)⟩,Z3321,Z5071⟩,⟨⟨Z748,(R (R (R Z6801 u54 54) u82 82) u118 118),Z748,Z748⟩,⟨Z2205,(R Z7691 u89 89),Z2205,Z2205⟩,Z3572,Z5336⟩,⟨⟨(R (R (R Z1146 u82 82) u85 85) u118 118),(R (R Z7022 u54 54) u118 118),(R (R (R Z1146 u82 82) u85 85) u118 118),(R (R (R Z1146 u82 82) u85 85) u118 118)⟩,⟨Z2628,(R (R Z7847 u54 54) u118 118),Z2628,Z2628⟩,Z3856,Z5694⟩,⟨⟨(R u21 Z1477 21),Z7294,(R u21 Z1477 21),(R u21 Z1477 21)⟩,Z3018,Z4511,(R (R Z6012 u54 54) u118 118)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18260 ok18260)
