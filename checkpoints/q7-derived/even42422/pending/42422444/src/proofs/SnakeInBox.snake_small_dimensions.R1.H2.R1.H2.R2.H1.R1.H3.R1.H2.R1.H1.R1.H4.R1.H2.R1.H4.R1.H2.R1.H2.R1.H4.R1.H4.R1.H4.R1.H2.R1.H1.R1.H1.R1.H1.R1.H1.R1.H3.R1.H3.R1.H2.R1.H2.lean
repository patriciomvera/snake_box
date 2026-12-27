import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s32533 : Store4 := (node (node (node (node (node (node (lf 2113602) (lf 3506545) (lf 1071967769371164694) (lf 2113602)) (node (lf 12416639157) (lf 7822347307946563190800) (lf 12416639157) (lf 12416639157)) (node (lf 5973385241) (lf 9298276000423524368428) (lf 5973385241) (lf 5973385241)) (node (lf 140204310421719) (lf 97867339808806) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 12349341849) (lf 1116976278525206552) (lf 1044942872669356070) (lf 12349341849)) (node (lf 17114325179) (lf 8043492070646436053020) (lf 17114325179) (lf 17114325179)) (node (lf 14832738461) (lf 9298077849736501100602) (lf 14832738461) (lf 14832738461)) (node (lf 69827243728991) (lf 1107996569813041226) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 125905692598437) (lf 1080959575597277230) (lf 9224317903835385970762) (lf 125905692598437)) (node (lf 15638143177) (lf 7600842271570151194654) (lf 15638143177) (lf 15638143177)) (node (lf 1908841) (lf 10805583892) (lf 1908841) (lf 1908841)) (node (lf 3490073) (lf 115454224154632) (lf 3490073) (lf 3490073))) (node (node (lf 7583703081) (lf 6346364587667236257808) (lf 7583703081) (lf 7583703081)) (node (lf 16174948559) (lf 7896026211044618059816) (lf 16174948559) (lf 16174948559)) (node (lf 62129856946257) (lf 141303216979988) (lf 62129856946257) (lf 62129856946257)) (node (lf 3424585) (lf 127550328324116) (lf 3424585) (lf 3424585)))) (node (node (node (lf 1207006484530167821) (lf 3506553) (lf 7453367395972985421850) (lf 1207006484530167821)) (node (lf 4228341787) (lf 6641539518842936737816) (lf 4228341787) (lf 4228341787)) (node (lf 51133398212635) (lf 9150485876150976970798) (lf 51133398212635) (lf 51133398212635)) (node (lf 136905775456473) (lf 141304022384678) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 120409073901723) (lf 1144000075715338268) (lf 1098993765584617510) (lf 120409073901723)) (node (lf 1548473) (lf 6862972507520915324956) (lf 1548473) (lf 1548473)) (node (lf 14967038159) (lf 8855355999663247949896) (lf 14967038159) (lf 14967038159)) (node (lf 2105473) (lf 1099005863232700520) (lf 2105473) (lf 2105473))) (node (node (lf 57727112241161) (lf 1144014369366499382) (lf 9076843034835289964626) (lf 57727112241161)) (node (lf 128657491853515) (lf 6863008537417445982238) (lf 128657491853515) (lf 128657491853515)) (node (lf 132506789159081) (lf 141300800765960) (lf 132506789159081) (lf 132506789159081)) (node (lf 3260709) (lf 1071967769371164680) (lf 3260709) (lf 3260709))) (node (node (lf 102816619602099) (lf 7600761199080276983824) (lf 102816619602099) (lf 102816619602099)) (node (lf 133605361361107) (lf 9298113868637915480104) (lf 133605361361107) (lf 133605361361107)) (node (lf 16846332147) (lf 141302814277654) (lf 16846332147) (lf 16846332147)) (node (lf 3227987) (lf 115454224154644) (lf 3227987) (lf 3227987)))) (node (node (node (lf 1140957193) (lf 3441023) (lf 9076897047244492931098) (lf 1140957193)) (node (lf 1126003273486450842) (lf 7822194189957278826520) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 122610245066907) (lf 9371927869829187059758) (lf 122610245066907) (lf 122610245066907)) (node (lf 139105067163867) (lf 1157562555134066738) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 990895282853224602) (lf 1144001175226966046) (lf 945853785531105330) (lf 990895282853224602)) (node (lf 11953868503918762827842) (lf 7896044218846057807900) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 1826977) (lf 8855419052257054507084) (lf 1826977) (lf 1826977)) (node (lf 3293443) (lf 1108016361022341230) (lf 3293443) (lf 3293443))) (node (node (lf 7315267629) (lf 1080976068271767619) (lf 7315267629) (lf 7315267629)) (node (lf 114912724033677) (lf 7600977379558972555294) (lf 114912724033677) (lf 114912724033677)) (node (lf 1639378441600868428) (lf 738678858970333196) (lf 1639378441600868428) (lf 1639378441600868428)) (node (lf 3309867) (lf 7453178237092054122508) (lf 3309867) (lf 3309867))) (node (node (lf 93091568025198314593222676) (lf 8043492064049366286352) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 102762974726248130400518164) (lf 9297969755648862617644) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1675407239156768820) (lf 1157536165243994138) (lf 1675407239156768820) (lf 1675407239156768820)) (node (lf 3318163) (lf 1107996566926999572) (lf 3318163) (lf 3318163)))) (node (node (node (lf 30238650343447) (lf 963849490866397200) (lf 909817291930681380) (lf 30238650343447)) (node (lf 12685058221) (lf 9371765728147973521432) (lf 12685058221) (lf 12685058221)) (node (lf 8389369947) (lf 8043618185729653817398) (lf 8389369947) (lf 8389369947)) (node (lf 68727732084797) (lf 1157559257807093828) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 122058542678175) (lf 918828887084392492) (lf 9076843027138708570180) (lf 122058542678175)) (node (lf 15503909065) (lf 6346436652957855711262) (lf 15503909065) (lf 15503909065)) (node (lf 1990887) (lf 9372062995410194464846) (lf 1990887) (lf 1990887)) (node (lf 3293455) (lf 135247849226248) (lf 3293455) (lf 3293455))) (node (node (lf 7449468967) (lf 1117010363385823299) (lf 7449468967) (lf 7449468967)) (node (lf 131406606491851) (lf 9150666011339979096094) (lf 131406606491851) (lf 131406606491851)) (node (lf 140203907735759) (lf 88521021014036) (lf 140203907735759) (lf 140203907735759)) (node (lf 3350935) (lf 8560199054298754662412) (lf 3350935) (lf 3350935))) (node (node (lf 93696104730989123407855638) (lf 6715398548333900709904) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12617996333166656897046) (lf 9150503889449974857772) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 9298276040563618382004) (lf 1157532867380150308) (lf 9298276040563618382004) (lf 9298276040563618382004)) (node (lf 3342697) (lf 107756703236118) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 40134926082057) (lf 3342709) (lf 1044950569250865174) (lf 40134926082057)) (node (lf 12416622761) (lf 9298140877041540218896) (lf 12416622761) (lf 12416622761)) (node (lf 14564384981) (lf 7600878309163263246382) (lf 14564384981) (lf 14564384981)) (node (lf 9372063017957968363702) (lf 141300800765990) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 118759605141657) (lf 774704902311346204) (lf 1107993268392067110) (lf 118759605141657)) (node (lf 12819226783) (lf 9371657643955939688476) (lf 12819226783) (lf 12819226783)) (node (lf 6376087631) (lf 9371873833230728282170) (lf 6376087631) (lf 6376087631)) (node (lf 69826975227967) (lf 1157552661676752978) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 125355869667493) (lf 819754092724666420) (lf 9076843030437243453514) (lf 125355869667493)) (node (lf 50033081294923) (lf 9150368773764572102686) (lf 50033081294923) (lf 50033081294923)) (node (lf 66527500509225) (lf 141303216980001) (lf 66527500509225) (lf 66527500509225)) (node (lf 3277083) (lf 909824986230177800) (lf 3277083) (lf 3277083))) (node (node (lf 11879702673) (lf 7822104113566684741648) (lf 11879702673) (lf 11879702673)) (node (lf 14027432081) (lf 9297996775047603634216) (lf 14027432081) (lf 14027432081)) (node (lf 111225898279995991998988336) (lf 141303753916436) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 3195211) (lf 882790193923571732) (lf 3195211) (lf 3195211)))) (node (node (node (lf 94568470151309) (lf 3244411) (lf 9002893898167406329882) (lf 94568470151309)) (node (lf 8254873651) (lf 8043492068447412797464) (lf 8254873651) (lf 8254873651)) (node (lf 67626072694859) (lf 8855364992568851546158) (lf 67626072694859) (lf 67626072694859)) (node (lf 9445854497302006923448) (lf 1157540564901183538) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 119859250954395) (lf 810734798842003486) (lf 7453367409167124955186) (lf 119859250954395)) (node (lf 1515697) (lf 6862999529118679597084) (lf 1515697) (lf 1515697)) (node (lf 14966972575) (lf 8855392028460266979400) (lf 14966972575) (lf 14966972575)) (node (lf 1056881) (lf 1126027460996972648) (lf 1056881) (lf 1056881))) (node (node (lf 101166882300068) (lf 1080966172667043898) (lf 1108000964973789266) (lf 101166882300068)) (node (lf 42336231399437) (lf 9150404802561591132190) (lf 42336231399437) (lf 42336231399437)) (node (lf 8855486620552901755048) (lf 141302814277640) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3211559) (lf 1044950569250865160) (lf 3211559) (lf 3211559))) (node (node (lf 1089973376620331187) (lf 8855139796094808195088) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 133055538430163) (lf 9150666016837537234984) (lf 133055538430163) (lf 133055538430163)) (node (lf 16577880275) (lf 141303216979990) (lf 16577880275) (lf 16577880275)) (node (lf 3391829) (lf 909834881834975252) (lf 3391829) (lf 3391829)))) (node (node (node (lf 96767761850508) (lf 684626312694005776) (lf 945846087204519972) (lf 96767761850508)) (node (lf 4094124077) (lf 7895990173451506008088) (lf 4094124077) (lf 4094124077)) (node (lf 120410684874907) (lf 9372062977818008420398) (lf 120410684874907) (lf 120410684874907)) (node (lf 140204578791611) (lf 1157536168062566468) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 2080595991) (lf 900812289283219496) (lf 909834884116725828) (lf 2080595991)) (node (lf 117111747322053) (lf 9297996768450533867548) (lf 117111747322053) (lf 117111747322053)) (node (lf 1810593) (lf 9298239989218691383372) (lf 1810593) (lf 1810593)) (node (lf 3416479) (lf 1157560360539963508) (lf 3416479) (lf 3416479))) (node (node (lf 7315234829) (lf 954876376337989699) (lf 7315234829) (lf 7315234829)) (node (lf 990906280989769868) (lf 8043708244528061857822) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1957999) (lf 882794047046451212) (lf 1957999) (lf 1957999)) (node (lf 3162419) (lf 7748371178268217606156) (lf 3162419) (lf 3162419))) (node (node (lf 846777897163571364) (lf 6420223621556246741008) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 134705007206611) (lf 7600896322462261133356) (lf 134705007206611) (lf 134705007206611)) (node (lf 139104664576181) (lf 88521021685786) (lf 139104664576181) (lf 139104664576181)) (node (lf 3473761) (lf 1098993765584617492) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1252030385236410391) (lf 1134986279256612880) (lf 9224281854147646013476) (lf 1252030385236410391)) (node (lf 16980091037) (lf 8855401009271242670104) (lf 16980091037) (lf 16980091037)) (node (lf 6241820701) (lf 9371873831031705026614) (lf 6241820701) (lf 6241820701)) (node (lf 114852675792889672658419772) (lf 1126007669787672644) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 270361) (lf 1116987273641484332) (lf 1126007667170312260) (lf 270361)) (node (lf 1761487) (lf 7895963155152276619294) (lf 1761487) (lf 1761487)) (node (lf 15638241477) (lf 9298239993616737894484) (lf 15638241477) (lf 15638241477)) (node (lf 3490065) (lf 135247849242632) (lf 3490065) (lf 3490065))) (node (node (lf 130854635831471) (lf 1117012562409111619) (lf 130854635831471) (lf 130854635831471)) (node (lf 5436465229) (lf 9372080983420424912926) (lf 5436465229) (lf 5436465229)) (node (lf 140203773485231) (lf 17247289364) (lf 140203773485231) (lf 140203773485231)) (node (lf 3473729) (lf 9076707888363561631756) (lf 3473729) (lf 3473729))) (node (node (lf 1107989974287311026) (lf 8855220860888101011472) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 16577667287) (lf 9298086849239174463532) (lf 16577667287) (lf 16577667287)) (node (lf 2023543) (lf 1157540563961659428) (lf 2023543) (lf 2023543)) (node (lf 3309933) (lf 909824986230177814) (lf 3309933) (lf 3309933))))) (node (node (node (node (lf 1155085) (lf 3277175) (lf 1108000964973576214) (lf 1155085)) (node (lf 16711622825) (lf 5829873772398985314328) (lf 16711622825) (lf 16711622825)) (node (lf 14564368585) (lf 9297978763947629002798) (lf 14564368585) (lf 14564368585)) (node (lf 9372058511608756486326) (lf 141302814277670) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 50031738724379) (lf 837755297094647836) (lf 111057922768934) (lf 50031738724379)) (node (lf 516145) (lf 8043537106642709839900) (lf 516145) (lf 516145)) (node (lf 6376054815) (lf 8855419042361449857082) (lf 6376054815) (lf 6376054815)) (node (lf 115457138711701987074490430) (lf 1157555960211685458) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 1324087980348211239) (lf 900819985864613942) (lf 9003083075740035301450) (lf 1324087980348211239)) (node (lf 1486237360290619458) (lf 7527082316872943042590) (lf 1486237360290619458) (lf 1486237360290619458)) (node (lf 1621361843598065704) (lf 88520081375240) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3473693) (lf 107759387836424) (lf 3473693) (lf 3473693))) (node (node (lf 16174686381) (lf 9297843639466133225488) (lf 16174686381) (lf 16174686381)) (node (lf 1728595) (lf 9371846801737359360040) (lf 1728595) (lf 1728595)) (node (lf 132507192074417) (lf 10804838422) (lf 132507192074417) (lf 132507192074417)) (node (lf 3457357) (lf 90162503909396) (lf 3457357) (lf 3457357)))) (node (node (node (lf 918828892453732493) (lf 3391869) (lf 8560199061995336056858) (lf 918828892453732493)) (node (lf 138001394393267) (lf 9371657641756916432920) (lf 138001394393267) (lf 138001394393267)) (node (lf 104576584825608357357961242) (lf 9150539919346505515054) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 69827377979451) (lf 141299190431794) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 33537051025429) (lf 918821190502998046) (lf 9224254840246463135794) (lf 33537051025429)) (node (lf 2105521) (lf 9297969746852769595420) (lf 2105521) (lf 2105521)) (node (lf 778321) (lf 9372026963314640552008) (lf 778321) (lf 778321)) (node (lf 2105585) (lf 134151224066156) (lf 2105585) (lf 2105585))) (node (node (lf 127555698294953) (lf 927851479636181059) (lf 9224444009022999085138) (lf 127555698294953)) (node (lf 100344827939109294114947140) (lf 7600896314765679738910) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16846282987) (lf 134151224066056) (lf 16846282987) (lf 16846282987)) (node (lf 3326247) (lf 1108000964973576200) (lf 3326247) (lf 3326247))) (node (node (lf 1482805) (lf 6198817656675055681552) (lf 1482805) (lf 1482805)) (node (lf 64327672045651) (lf 7527055302971760164908) (lf 64327672045651) (lf 64327672045651)) (node (lf 16309182643) (lf 141304022384662) (lf 16309182643) (lf 16309182643)) (node (lf 3424599) (lf 1071964470836232212) (lf 3424599) (lf 3424599)))) (node (node (node (lf 936845490254913676) (lf 774698305241579536) (lf 7453367401470543560740) (lf 936845490254913676)) (node (lf 8389107765) (lf 7822230218754297856024) (lf 8389107765) (lf 8389107765)) (node (lf 8191345281055680184474) (lf 8043618184630142189620) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 9372081034555501134042) (lf 1157540566109143108) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 4228112407) (lf 1080956277062393896) (lf 9224281871739832057924) (lf 4228112407)) (node (lf 1026937276964864197) (lf 9371864809538799108124) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 2105553) (lf 9372081008709192351820) (lf 2105553) (lf 2105553)) (node (lf 3547567) (lf 909804095508938760) (lf 3547567) (lf 3547567))) (node (node (lf 103365905588388) (lf 1117005965339246659) (lf 103365905588388) (lf 103365905588388)) (node (lf 61028331806795) (lf 8043735266125826129950) (lf 61028331806795) (lf 61028331806795)) (node (lf 69826438094895) (lf 88520082161676) (lf 69826438094895) (lf 69826438094895)) (node (lf 3309875) (lf 7748434228663000907788) (lf 3309875) (lf 3309875))) (node (node (lf 1098981675319574692) (lf 6862963493724590800912) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 9003002018649834406084) (lf 9297996777246626889772) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 136905641205973) (lf 1098966830100152346) (lf 136905641205973) (lf 136905641205973)) (node (lf 3162467) (lf 135247849947156) (lf 3162467) (lf 3162467)))) (node (node (node (lf 13745439023113) (lf 774702703288090648) (lf 9002956954059747770404) (lf 13745439023113)) (node (lf 8523341883) (lf 6198817663272125448220) (lf 8523341883) (lf 8523341883)) (node (lf 14832853205) (lf 9371909859828724056118) (lf 14832853205) (lf 14832853205)) (node (lf 139105067245789) (lf 1157540566511796298) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1319065) (lf 819750794189783086) (lf 9076897070334237114436) (lf 1319065)) (node (lf 1646665) (lf 6420241643651337650206) (lf 1646665) (lf 1646665)) (node (lf 15369543845) (lf 9372062999808240975958) (lf 15369543845) (lf 15369543845)) (node (lf 3277077) (lf 1107970178647539720) (lf 3277077) (lf 3277077))) (node (node (lf 15973466287) (lf 1135039055815114819) (lf 15973466287) (lf 15973466287)) (node (lf 5436448841) (lf 7379481348182792060968) (lf 5436448841) (lf 5436448841)) (node (lf 9372026984762366017742) (lf 111061479538708) (lf 9372026984762366017742) (lf 9372026984762366017742)) (node (lf 3178821) (lf 9002956940865608237068) (lf 3178821) (lf 3178821))) (node (node (lf 3825655849) (lf 9371765723749927010320) (lf 3825655849) (lf 3825655849)) (node (lf 16577716439) (lf 9298113870836938735660) (lf 16577716439) (lf 16577716439)) (node (lf 69826975031351) (lf 141298250907684) (lf 69826975031351) (lf 69826975031351)) (node (lf 3285391) (lf 107759387836438) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 42334217805837) (lf 3408249) (lf 909811792090546202) (lf 42334217805837)) (node (lf 4094124059) (lf 8043483061248158040088) (lf 4094124059) (lf 4094124059)) (node (lf 14564270233) (lf 8855274920576303972398) (lf 14564270233) (lf 14564270233)) (node (lf 113643749955258445950812216) (lf 141303619682342) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1270064576834289691) (lf 981870486714081308) (lf 1126010965704917030) (lf 1270064576834289691)) (node (lf 1564857) (lf 7822194192156302082076) (lf 1564857) (lf 1564857)) (node (lf 14967070935) (lf 9150666026733141884986) (lf 14967070935) (lf 14967070935)) (node (lf 9445881521099734106302) (lf 127554154233960) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 161631833538599) (lf 981884780365242422) (lf 9224480033421971603530) (lf 161631833538599)) (node (lf 129207314800843) (lf 8043591150937750011934) (lf 129207314800843) (lf 129207314800843)) (node (lf 136904835899593) (lf 10804838408) (lf 136904835899593) (lf 136904835899593)) (node (lf 3522847) (lf 1126007667169984520) (lf 3522847) (lf 3522847))) (node (node (lf 1466419) (lf 6420169578360718196752) (lf 1466419) (lf 1466419)) (node (lf 1522266157712302146) (lf 8855364989270316662824) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 1153054011731607728) (lf 111061479538710) (lf 1153054011731607728) (lf 1153054011731607728)) (node (lf 3457359) (lf 1044925280483049492) (lf 3457359) (lf 3457359)))) (node (node (node (lf 5301985311) (lf 3539325) (lf 945840591391571994) (lf 5301985311)) (node (lf 855787295844221082) (lf 7895963151853741735960) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 138003542139083) (lf 9150548926545760272430) (lf 138003542139083) (lf 138003542139083)) (node (lf 1702429936633724986) (lf 1157559256599134258) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 85837127663781805736280076) (lf 981871586225709086) (lf 9002920932959310135346) (lf 85837127663781805736280076)) (node (lf 614467) (lf 7379535384781250838556) (lf 614467) (lf 614467)) (node (lf 1827037) (lf 9298086866831360507980) (lf 1827037) (lf 1827037)) (node (lf 3219847) (lf 137449758998636) (lf 3219847) (lf 3219847))) (node (node (lf 19998818348) (lf 1080973869248479299) (lf 19998818348) (lf 19998818348)) (node (lf 114912724082829) (lf 9150422816960100646942) (lf 114912724082829) (lf 114912724082829)) (node (lf 68727060930637) (lf 88520081440780) (lf 68727060930637) (lf 68727060930637)) (node (lf 3162411) (lf 909804095509020684) (lf 3162411) (lf 3162411))) (node (node (lf 64324987412517) (lf 6715326490739862650896) (lf 64324987412517) (lf 64324987412517)) (node (lf 64327135043605) (lf 9371729710346070769708) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727597867061) (lf 801729254693158938) (lf 68727597867061) (lf 68727597867061)) (node (lf 3391835) (lf 1044946171204288532) (lf 3391835) (lf 3391835)))) (node (node (node (lf 46732801187861) (lf 900799095143686160) (lf 9002893903664964468772) (lf 46732801187861)) (node (lf 12685107381) (lf 9297969744653746339864) (lf 12685107381) (lf 12685107381)) (node (lf 9224371956382669815962) (lf 9371864822732938641460) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9298289549712696230074) (lf 107762944933956) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 104464343359642) (lf 783720897659125804) (lf 9002956971651933814852) (lf 104464343359642)) (node (lf 125358554316997) (lf 9150566931048665137180) (lf 125358554316997) (lf 125358554316997)) (node (lf 1892581) (lf 9371927887421373104206) (lf 1892581) (lf 1892581)) (node (lf 3244301) (lf 2550300680) (lf 3244301) (lf 3244301))) (node (node (lf 846773498580074636) (lf 1117009263874179139) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14027448523) (lf 8855419026968287068190) (lf 14027448523) (lf 14027448523)) (node (lf 1648386740299874350) (lf 1157559254048997388) (lf 1648386740299874350) (lf 1648386740299874350)) (node (lf 3359031) (lf 8781532961585907662860) (lf 3359031) (lf 3359031))) (node (node (lf 65424633258023) (lf 7895981161854204739600) (lf 65424633258023) (lf 65424633258023)) (node (lf 1761367) (lf 9298059827641410191404) (lf 1761367) (lf 1761367)) (node (lf 139104664330421) (lf 1157562553523453978) (lf 139104664330421) (lf 139104664330421)) (node (lf 3309923) (lf 84669643309078) (lf 3309923) (lf 3309923)))) (node (node (node (lf 48929945329673) (lf 900803493190197272) (lf 1044932977064558630) (lf 48929945329673)) (node (lf 8523341855) (lf 6862900449926877265948) (lf 8523341855) (lf 8523341855)) (node (lf 14832804045) (lf 9372080996614564446262) (lf 14832804045) (lf 14832804045)) (node (lf 1153060609606779068) (lf 141300801044554) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 160531650773029) (lf 927837185984978990) (lf 945866979670638666) (lf 160531650773029)) (node (lf 99135754527527676485861384) (lf 9150359766565317345310) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1908967) (lf 9372063002007264231514) (lf 1908967) (lf 1908967)) (node (lf 3326231) (lf 945846087204503560) (lf 3326231) (lf 3326231))) (node (node (lf 3288703017) (lf 1144052852273938499) (lf 3288703017) (lf 3288703017)) (node (lf 5436416017) (lf 9150368779262130241576) (lf 5436416017) (lf 5436416017)) (node (lf 9372026984762097385646) (lf 127554154201108) (lf 9372026984762097385646) (lf 9372026984762097385646)) (node (lf 3293509) (lf 2550317076) (lf 3293509) (lf 3293509))) (node (node (lf 8120639541) (lf 9371783738148436525072) (lf 8120639541) (lf 8120639541)) (node (lf 5973401673) (lf 9298140892434703007788) (lf 5973401673) (lf 5973401673)) (node (lf 1684415537855774774) (lf 1157559255659610148) (lf 1684415537855774774) (lf 1684415537855774774)) (node (lf 3408241) (lf 1126007667169984534) (lf 3408241) (lf 3408241)))))) (node (node (node (node (node (lf 22541666230281) (lf 3539313) (lf 1098989367538040854) (lf 22541666230281)) (node (lf 12416639145) (lf 8043708236831480463376) (lf 12416639145) (lf 12416639145)) (node (lf 8120901705) (lf 7822230230848925761582) (lf 8120901705) (lf 8120901705)) (node (lf 140204310323415) (lf 141299189956646) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 14496825497) (lf 1134990677303123992) (lf 107759387836454) (lf 14496825497)) (node (lf 12819292335) (lf 8855148809891132719132) (lf 12819292335) (lf 12819292335)) (node (lf 16980353181) (lf 9371864826031473524794) (lf 16980353181) (lf 16980353181)) (node (lf 69827243663455) (lf 1157560357721391178) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 125906229502117) (lf 1116988373153112110) (lf 1044946171472969802) (lf 125906229502117)) (node (lf 128107668906181) (lf 7895990176750040891422) (lf 128107668906181) (lf 128107668906181)) (node (lf 66528037642313) (lf 88521021857818) (lf 66528037642313) (lf 66528037642313)) (node (lf 3522841) (lf 130849265991688) (lf 3522841) (lf 3522841))) (node (node (lf 7583703057) (lf 6420151563962208682000) (lf 7583703057) (lf 7583703057)) (node (lf 14027448465) (lf 9150404808059149271080) (lf 14027448465) (lf 14027448465)) (node (lf 62129856946225) (lf 134151224066068) (lf 62129856946225) (lf 62129856946225)) (node (lf 3457353) (lf 7247937556) (lf 3457353) (lf 3457353)))) (node (node (node (lf 95118293082253) (lf 3539321) (lf 7748515301152875118618) (lf 95118293082253)) (node (lf 8254906427) (lf 6862900447727854010392) (lf 8254906427) (lf 8254906427)) (node (lf 67626206978075) (lf 9298077843139431333934) (lf 67626206978075) (lf 67626206978075)) (node (lf 136905641238745) (lf 882803394304573490) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 102265185861787) (lf 756691603313459230) (lf 1108000964973576230) (lf 102265185861787)) (node (lf 1548465) (lf 7527055294175667142684) (lf 1548465) (lf 1548465)) (node (lf 17114587351) (lf 9298077857433082495048) (lf 17114587351) (lf 17114587351)) (node (lf 1056895) (lf 1157559260223012968) (lf 1056895) (lf 1056895))) (node (node (lf 57727112224777) (lf 918836583665786938) (lf 9224416987425234813010) (lf 57727112224777)) (node (lf 128657491869899) (lf 7600878300367170224158) (lf 128657491869899) (lf 128657491869899)) (node (lf 136904835670185) (lf 115459526115336) (lf 136904835670185) (lf 136904835670185)) (node (lf 3309861) (lf 1098989367538040840) (lf 3309861) (lf 3309861))) (node (node (lf 133602945179827) (lf 7822122127965194256400) (lf 133602945179827) (lf 133602945179827)) (node (lf 1089990970954121427) (lf 8855419032465845207080) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 16443662547) (lf 10805411862) (lf 16443662547) (lf 16443662547)) (node (lf 3277139) (lf 127550328455188) (lf 3277139) (lf 3277139)))) (node (node (node (lf 5435957261) (lf 3473791) (lf 801730896981180452) (lf 5435957261)) (node (lf 1126004372998078618) (lf 8043555118842196099096) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 138003676356811) (lf 9150666020136072118318) (lf 138003676356811) (lf 138003676356811)) (node (lf 139105067032763) (lf 909834881834975265) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 8117414157133615939724) (lf 774711499381112872) (lf 9224317890641246437426) (lf 8117414157133615939724)) (node (lf 1459208065542299714) (lf 8043618171436002656284) (lf 1459208065542299714) (lf 1459208065542299714)) (node (lf 1810649) (lf 9298140910026889052236) (lf 1810649) (lf 1810649)) (node (lf 3318163) (lf 1157560360137310318) (lf 3318163) (lf 3318163))) (node (node (lf 3020201997) (lf 1117004865827602499) (lf 3020201997) (lf 3020201997)) (node (lf 121509793800333) (lf 8043699237328807100446) (lf 121509793800333) (lf 121509793800333)) (node (lf 1639378441600868396) (lf 1157515273583230988) (lf 1639378441600868396) (lf 1639378441600868396)) (node (lf 3326251) (lf 7748326142271943819276) (lf 3326251) (lf 3326251))) (node (node (lf 101716973740197) (lf 8855148803294062952464) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311307530437) (lf 9297978762848117375020) (lf 119311307530437) (lf 119311307530437)) (node (lf 1675405039931916340) (lf 945844442769276954) (lf 1675405039931916340) (lf 1675405039931916340)) (node (lf 3375457) (lf 1126010965704917012) (lf 3375457) (lf 3375457)))) (node (node (node (lf 47830836387863) (lf 981863889644314640) (lf 8781559996377811468324) (lf 47830836387863)) (node (lf 16980091061) (lf 8043618169236979400728) (lf 16980091061) (lf 16980091061)) (node (lf 6241869853) (lf 9297996782744185028662) (lf 6241869853) (lf 6241869853)) (node (lf 68727732019261) (lf 1107993271278157892) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1318945) (lf 927836086473351212) (lf 1071964470836559940) (lf 1318945)) (node (lf 1761481) (lf 6420223629252828135454) (lf 1761481) (lf 1761481)) (node (lf 1990891) (lf 9372081009808703979598) (lf 1990891) (lf 1990891)) (node (lf 3408145) (lf 107756703105032) (lf 3408145) (lf 3408145))) (node (node (lf 909359) (lf 1135024762163740739) (lf 909359) (lf 909359)) (node (lf 16040845519) (lf 9298239963929923944478) (lf 16040845519) (lf 16040845519)) (node (lf 140203907735727) (lf 90170758299668) (lf 140203907735727) (lf 140203907735727)) (node (lf 3375425) (lf 909804097791148044) (lf 3375425) (lf 3375425))) (node (node (lf 93696104730989123407757334) (lf 7379481334988652527632) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 103367511432038939215151126) (lf 9298077842039919706156) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9150688575524852891828) (lf 909817295487451172) (lf 9150688575524852891828) (lf 9150688575524852891828)) (node (lf 3178861) (lf 111055640772630) (lf 3178861) (lf 3178861))))) (node (node (node (node (lf 1188989885655154697) (lf 3211639) (lf 115455969345558) (lf 1188989885655154697)) (node (lf 12416622745) (lf 9371927853336512643088) (lf 12416622745) (lf 12416622745)) (node (lf 14564384969) (lf 7896026214343152943150) (lf 14564384969) (lf 14564384969)) (node (lf 9372063017957968232630) (lf 115459526115366) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 1269787) (lf 783712101566103580) (lf 1126007667169984550) (lf 1269787)) (node (lf 17114325167) (lf 6641584557038233780252) (lf 17114325167) (lf 17114325167)) (node (lf 8523604059) (lf 8043735281518988918842) (lf 8523604059) (lf 8523604059)) (node (lf 115457138711704186634747966) (lf 115459526328402) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 125356406538405) (lf 1080962874132160564) (lf 9224416983027188301898) (lf 125356406538405)) (node (lf 12175256455500821782594) (lf 9297942726354516951070) (lf 12175256455500821782594) (lf 12175256455500821782594)) (node (lf 1621361844068098120) (lf 141303619682337) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3293467) (lf 945853783786012680) (lf 3293467) (lf 3293467))) (node (node (lf 16174686383) (lf 7895891089861657165840) (lf 16174686383) (lf 16174686383)) (node (lf 16174948553) (lf 9371783751342576058408) (lf 16174948553) (lf 16174948553)) (node (lf 111225898279995991730552880) (lf 141304022384660) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 3244363) (lf 909811792090447892) (lf 3244363) (lf 3244363)))) (node (node (node (lf 112160656195725) (lf 3277179) (lf 9076680874462378754074) (lf 112160656195725)) (node (lf 67623924949019) (lf 8855148807692109463576) (lf 67623924949019) (lf 67623924949019)) (node (lf 50033349713947) (lf 9150512897748741242926) (lf 50033349713947) (lf 50033349713947)) (node (lf 9445854496202495295672) (lf 1044932980890206258) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 119859250970779) (lf 819741998096760862) (lf 7748515314347014651954) (lf 119859250970779)) (node (lf 1515681) (lf 8043591149838238384156) (lf 1515681) (lf 1515681)) (node (lf 17114587295) (lf 9150539933640156676168) (lf 17114587295) (lf 17114587295)) (node (lf 2105599) (lf 1157562558757945448) (lf 2105599) (lf 2105599))) (node (node (lf 1044936280432255140) (lf 1116994970222878778) (lf 1126015363751706706) (lf 1044936280432255140)) (node (lf 59928551710733) (lf 9297978755151535980574) (lf 59928551710733) (lf 59928551710733)) (node (lf 9150634525732254580904) (lf 10805411848) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3227943) (lf 115455969345544) (lf 3227943) (lf 3227943))) (node (node (lf 133053122248883) (lf 9150287701274697891856) (lf 133053122248883) (lf 133053122248883)) (node (lf 133055538446547) (lf 9298239969427482083368) (lf 133055538446547) (lf 133055538446547)) (node (lf 16577880243) (lf 134151224066070) (lf 16577880243) (lf 16577880243)) (node (lf 3424597) (lf 945863679390810132) (lf 3424597) (lf 3424597)))) (node (node (node (lf 114359947894924) (lf 702640711203520528) (lf 1071946878649942052) (lf 114359947894924)) (node (lf 4094124061) (lf 8043564126041450856472) (lf 4094124061) (lf 4094124061)) (node (lf 138003407855771) (lf 9372080992216517935150) (lf 138003407855771) (lf 138003407855771)) (node (lf 140204578660539) (lf 945863679390810145) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 52228882915351) (lf 918826688061136936) (lf 8781560013969997512772) (lf 52228882915351)) (node (lf 125907840344261) (lf 9371783744745506291740) (lf 125907840344261) (lf 125907840344261)) (node (lf 1777873) (lf 9372026965513663807564) (lf 1777873) (lf 1777873)) (node (lf 3449251) (lf 1157562559563251828) (lf 3449251) (lf 3449251))) (node (node (lf 59926403915789) (lf 963883575726948419) (lf 59926403915789) (lf 59926403915789)) (node (lf 990904631520952460) (lf 8855364983772758523934) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 69826572574799) (lf 909815644810723340) (lf 69826572574799) (lf 69826572574799)) (node (lf 3195187) (lf 882782497342275596) (lf 3195187) (lf 3195187))) (node (node (lf 9002857885867424759972) (lf 9297915697060171284496) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134704470319301) (lf 8043618180232095678508) (lf 134704470319301) (lf 134704470319301)) (node (lf 134706483601589) (lf 141297579819034) (lf 134706483601589) (lf 134706483601589)) (node (lf 3490145) (lf 1108000964973576212) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1252047977422454807) (lf 1143993478645571600) (lf 8560235096289913225252) (lf 1252047977422454807)) (node (lf 4228341815) (lf 9371909843336049639448) (lf 4228341815) (lf 4228341815)) (node (lf 8389369933) (lf 9371900852629469298742) (lf 8389369933) (lf 8389369933)) (node (lf 114852675792889672658288700) (lf 1126007667640188996) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 270353) (lf 1135001672419401772) (lf 9003083072441500418116) (lf 270353)) (node (lf 1892559) (lf 8043537107742221467678) (lf 1892559) (lf 1892559)) (node (lf 15638241445) (lf 9298276022413756923988) (lf 15638241445) (lf 15638241445)) (node (lf 3178773) (lf 882790193923571720) (lf 3178773) (lf 3178773))) (node (node (lf 15973351599) (lf 1135026961187029059) (lf 15973351599) (lf 15973351599)) (node (lf 5436465225) (lf 8855211866882985787432) (lf 5436465225) (lf 5436465225)) (node (lf 140203773452495) (lf 97867339808788) (lf 140203773452495) (lf 140203773452495)) (node (lf 3506497) (lf 8560235083095773691916) (lf 3506497) (lf 3506497))) (node (node (lf 135252279746738) (lf 6862999522521609830416) (lf 135252279746738) (lf 135252279746738)) (node (lf 14967038163) (lf 9371873825534146887724) (lf 14967038163) (lf 14967038163)) (node (lf 69827109511255) (lf 1044925284308811812) (lf 69827109511255) (lf 69827109511255)) (node (lf 3162479) (lf 909834881834975254) (lf 3162479) (lf 3162479))))) (node (node (node (node (lf 24740957921293) (lf 3309943) (lf 1126015363751493654) (lf 24740957921293)) (node (lf 1531963) (lf 6346382606463792283672) (lf 1531963) (lf 1531963)) (node (lf 16711885013) (lf 9371765740242601426990) (lf 16711885013) (lf 16711885013)) (node (lf 2039929) (lf 17247862822) (lf 2039929) (lf 2039929))) (node (node (lf 50031738740763) (lf 900805692213452828) (lf 1071967769371164710) (lf 50031738740763)) (node (lf 1056831) (lf 8855193845887406506012) (lf 1056831) (lf 1056831)) (node (lf 8523604047) (lf 9150566947541339553850) (lf 8523604047) (lf 8523604047)) (node (lf 140204578889967) (lf 1157559258746617938) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 1324087980348211239) (lf 927841584031490102) (lf 9076870052035007725642) (lf 1324087980348211239)) (node (lf 120410416455883) (lf 7600869293167915466782) (lf 120410416455883) (lf 120410416455883)) (node (lf 132506789404873) (lf 10804707336) (lf 132506789404873) (lf 132506789404873)) (node (lf 3490077) (lf 1071964470836232200) (lf 3490077) (lf 3490077))) (node (node (lf 11879653521) (lf 9371630615761105649680) (lf 11879653521) (lf 11879653521)) (node (lf 50033618231379) (lf 8855355982071061905448) (lf 50033618231379) (lf 50033618231379)) (node (lf 132507191877809) (lf 17247289366) (lf 132507191877809) (lf 132507191877809)) (node (lf 3490125) (lf 882795691481792532) (lf 3490125) (lf 3490125)))) (node (node (node (lf 3154370577) (lf 3416479) (lf 9002920919765170602010) (lf 3154370577)) (node (lf 105015911276699) (lf 6420223625954293252120) (lf 105015911276699) (lf 105015911276699)) (node (lf 104576584825608357357895706) (lf 9298113871936450363438) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 68727731871803) (lf 1071954578654478386) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 51129237069845) (lf 927828389891956766) (lf 7748542335944778924082) (lf 51129237069845)) (node (lf 2105505) (lf 6863008536317934354460) (lf 2105505) (lf 2105505)) (node (lf 761945) (lf 9372062992111659581512) (lf 761945) (lf 761945)) (node (lf 3162371) (lf 141303619682412) (lf 3162371) (lf 3162371))) (node (node (lf 1044936280432255140) (lf 954873077803057219) (lf 9224471030620763357266) (lf 1044936280432255140)) (node (lf 100344237589254090412032012) (lf 7896044219945569435678) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040943819) (lf 141303619682312) (lf 16040943819) (lf 16040943819)) (node (lf 3424553) (lf 1126015363751493640) (lf 3424553) (lf 3424553))) (node (node (lf 64325255864371) (lf 6346391609265000529936) (lf 64325255864371) (lf 64325255864371)) (node (lf 64327135158341) (lf 7600842279266732589100) (lf 64327135158341) (lf 64327135158341)) (node (lf 9224480056519836713138) (lf 738678859909857306) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3473751) (lf 1098986069003108372) (lf 3473751) (lf 3473751)))) (node (node (node (lf 29139004497941) (lf 783705504496336912) (lf 7748515306650433257508) (lf 29139004497941)) (node (lf 4094009373) (lf 7896017195049270280216) (lf 4094009373) (lf 4094009373)) (node (lf 9224371956933029675162) (lf 9150422829054728552500) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9372081034555501134010) (lf 1044942876494856260) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 52231030431767) (lf 1116985074618228776) (lf 8560235113882099269700) (lf 52231030431767)) (node (lf 116561924391109) (lf 8043708243428550230044) (lf 116561924391109) (lf 116561924391109)) (node (lf 1712289) (lf 8855392031758801862734) (lf 1712289) (lf 1712289)) (node (lf 3178761) (lf 1107962482066030600) (lf 3178761) (lf 3178761))) (node (node (lf 96768634421388) (lf 1135020364117164099) (lf 96768634421388) (lf 96768634421388)) (node (lf 7449747535) (lf 8043744273325080887326) (lf 7449747535) (lf 7449747535)) (node (lf 1648386740367253582) (lf 141296640294924) (lf 1648386740367253582) (lf 1648386740367253582)) (node (lf 3326259) (lf 7453367388276404027404) (lf 3326259) (lf 3326259))) (node (node (lf 1098981675520925860) (lf 7527046280379342618640) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 990910679573217476) (lf 9371783753541599313964) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 136905641074869) (lf 1157559254988521498) (lf 136905641074869) (lf 136905641074869)) (node (lf 3195235) (lf 1108019656671526932) (lf 3195235) (lf 3195235)))) (node (node (node (lf 31337759301641) (lf 783709902542848024) (lf 9076743930354720194596) (lf 31337759301641)) (node (lf 4228309023) (lf 6346391615862070296604) (lf 4228309023) (lf 4228309023)) (node (lf 14832853197) (lf 9372026953419035902006) (lf 14832853197) (lf 14832853197)) (node (lf 1153060609606975708) (lf 1044946175029739594) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1319057) (lf 837765192699297838) (lf 9224471022924181962820) (lf 1319057)) (node (lf 57729259970569) (lf 6862963501421172195358) (lf 57729259970569) (lf 57729259970569)) (node (lf 1099005867796758692) (lf 9150666044325327929434) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3211543) (lf 90162503909384) (lf 3211543) (lf 3211543))) (node (node (lf 1450033) (lf 1144046255204073539) (lf 1450033) (lf 1450033)) (node (lf 7583965261) (lf 7600842277067709333544) (lf 7583965261) (lf 7583965261)) (node (lf 9372026984762366017710) (lf 141300800765972) (lf 9372026984762366017710) (lf 9372026984762366017710)) (node (lf 3195205) (lf 9076743917160580661260) (lf 3195205) (lf 3195205))) (node (node (lf 3825655833) (lf 7822257235954015617040) (lf 3825655833) (lf 3825655833)) (node (lf 1108007568621101266) (lf 8855401020266358947884) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 1684415537923154006) (lf 1071946882073083940) (lf 1684415537923154006) (lf 1684415537923154006)) (node (lf 3309935) (lf 1071964470836232214) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 1206988891270283277) (lf 3424633) (lf 945840589646381082) (lf 1206988891270283277)) (node (lf 8254890043) (lf 6198817661073102192664) (lf 8254890043) (lf 8254890043)) (node (lf 16711884953) (lf 9297996778346138517550) (lf 16711884953) (lf 16711884953)) (node (lf 113643749955258445145505848) (lf 135250735710246) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 102815008792731) (lf 1080949679992627228) (lf 1044950569250865190) (lf 102815008792731)) (node (lf 1564849) (lf 8043555121041219354652) (lf 1564849) (lf 1564849)) (node (lf 14967070927) (lf 9298239979323086733370) (lf 14967070927) (lf 14967070927)) (node (lf 9445881521099733975230) (lf 141302814310504) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1384489) (lf 1080963973643788342) (lf 1044950569519480914) (lf 1384489)) (node (lf 1053962173398221003) (lf 8855247890182446678046) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 128108474212521) (lf 17247289352) (lf 128108474212521) (lf 128108474212521)) (node (lf 3178789) (lf 945866977925742600) (lf 3178789) (lf 3178789))) (node (node (lf 168228903354419) (lf 6641530507245635469328) (lf 168228903354419) (lf 168228903354419)) (node (lf 1522266157846519874) (lf 9150512894450206359592) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 9445818464106941382832) (lf 141300800765974) (lf 9445818464106941382832) (lf 9445818464106941382832)) (node (lf 3490127) (lf 1098968476816801812) (lf 3490127) (lf 3490127)))) (node (node (node (lf 148439304618000) (lf 3359103) (lf 8781596019677272358938) (lf 148439304618000)) (node (lf 1126004373065261234) (lf 8855193843688383250456) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 121510733373595) (lf 9371909855430677545006) (lf 121510733373595) (lf 121510733373595)) (node (lf 140204713140459) (lf 1107983375673507890) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 85837127663781805736230924) (lf 1080950779504255006) (lf 9076707909254282559538) (lf 85837127663781805736230924)) (node (lf 680003) (lf 7527109337371195686940) (lf 680003) (lf 680003)) (node (lf 1827033) (lf 8855392030659290234956) (lf 1827033) (lf 1827033)) (node (lf 3227907) (lf 141304022384748) (lf 3227907) (lf 3227907))) (node (node (lf 19998916652) (lf 1117002666804314179) (lf 19998916652) (lf 19998916652)) (node (lf 121509793849541) (lf 9297996769550045495326) (lf 121509793849541) (lf 121509793849541)) (node (lf 68727060930605) (lf 141296639574028) (lf 68727060930605) (lf 68727060930605)) (node (lf 3195179) (lf 945832893064855564) (lf 3195179) (lf 3195179))) (node (node (lf 64324987412501) (lf 6862900443329807499280) (lf 64324987412501) (lf 64324987412501)) (node (lf 102762974726248130400632900) (lf 6862999537914772619308) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 66528305913909) (lf 1157522971104264218) (lf 66528305913909) (lf 66528305913909)) (node (lf 3440987) (lf 111057922768916) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1243022086335823893) (lf 918813493921603600) (lf 9224254832549881741348) (lf 1243022086335823893)) (node (lf 12685107373) (lf 7896026202248525037592) (lf 12685107373) (lf 12685107373)) (node (lf 1810525) (lf 8855392017465150701620) (lf 1810525) (lf 1810525)) (node (lf 9372076526007534436538) (lf 141300398391364) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 122056529404058) (lf 819749694678155308) (lf 9076743947946906239044) (lf 122056529404058)) (node (lf 14430101705) (lf 9298140883638609985564) (lf 14430101705) (lf 14430101705)) (node (lf 1925349) (lf 9150666037728258162766) (lf 1925349) (lf 1925349)) (node (lf 3293453) (lf 107756703088648) (lf 3293453) (lf 3293453))) (node (node (lf 1433647) (lf 1144030862041055299) (lf 1433647) (lf 1433647)) (node (lf 16040730831) (lf 9150566932148176764958) (lf 16040730831) (lf 16040730831)) (node (lf 140203907735787) (lf 1157560353560641548) (lf 140203907735787) (lf 140203907735787)) (node (lf 3522871) (lf 9076680866765797359628) (lf 3522871) (lf 3522871))) (node (node (lf 65424633258007) (lf 8043555114444149587984) (lf 65424633258007) (lf 65424633258007)) (node (lf 65426915254355) (lf 7896125292435443646508) (lf 65426915254355) (lf 65426915254355)) (node (lf 134705544077493) (lf 90170758316068) (lf 134705544077493) (lf 134705544077493)) (node (lf 3342691) (lf 909817289648668694) (lf 3342691) (lf 3342691)))) (node (node (node (lf 84628054252200188107210772) (lf 927825091357073432) (lf 1098976173398310950) (lf 84628054252200188107210772)) (node (lf 12819325111) (lf 7526983236581629083676) (lf 12819325111) (lf 12819325111)) (node (lf 16980353237) (lf 8043681238323460374586) (lf 16980353237) (lf 16980353237)) (node (lf 1153060609204125884) (lf 1071967772794011722) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 160532187643941) (lf 954858784151855150) (lf 8781596046065551425610) (lf 160532187643941)) (node (lf 14027399365) (lf 6641611579735509680158) (lf 14027399365) (lf 14027399365)) (node (lf 16577847527) (lf 9298276037806919712880) (lf 16577847527) (lf 16577847527)) (node (lf 3408153) (lf 97859890626568) (lf 3408153) (lf 3408153))) (node (node (lf 3288702993) (lf 5756068777307456864272) (lf 3288702993) (lf 3288702993)) (node (lf 7583965201) (lf 9371729708147047514152) (lf 7583965201) (lf 7583965201)) (node (lf 9372022478413690945710) (lf 141302814277652) (lf 9372022478413690945710) (lf 9372022478413690945710)) (node (lf 3342661) (lf 107756703105044) (lf 3342661) (lf 3342661))) (node (node (lf 3825541145) (lf 7600977371862391160848) (lf 3825541145) (lf 3825541145)) (node (lf 5973401625) (lf 9371927868729675431980) (lf 5973401625) (lf 5973401625)) (node (lf 140204444672215) (lf 1157560355171254308) (lf 140204444672215) (lf 140204444672215)) (node (lf 3441009) (lf 945866977925742614) (lf 3441009) (lf 3441009)))))) (node (node (node (node (node (lf 40133852274697) (lf 3178869) (lf 1107996566926999574) (lf 40133852274697)) (node (lf 12416639129) (lf 9298113855443775946768) (lf 12416639129) (lf 12416639129)) (node (lf 5973286937) (lf 9297969756748374245422) (lf 5973286937) (lf 5973286937)) (node (lf 140204310192311) (lf 141300398063654) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 118759605141657) (lf 1143997876692082712) (lf 1071964470836232230) (lf 118759605141657)) (node (lf 12819292319) (lf 9150296715071022415900) (lf 12819292319) (lf 12819292319)) (node (lf 1826911) (lf 8043708259921224646714) (lf 1826911) (lf 1826911)) (node (lf 69827243663423) (lf 1157562556744679498) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 98967590600869) (lf 1135002771931029550) (lf 8781695125257353756746) (lf 98967590600869)) (node (lf 1044953874766045380) (lf 8043564129339985739806) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 66528037642281) (lf 141302814277665) (lf 66528037642281) (lf 66528037642281)) (node (lf 3195163) (lf 134148203528200) (lf 3195163) (lf 3195163))) (node (node (lf 11879702701) (lf 6862873421732043227152) (lf 11879702701) (lf 11879702701)) (node (lf 14027432137) (lf 9371765736944066543656) (lf 14027432137) (lf 14027432137)) (node (lf 62129722695761) (lf 141303619682324) (lf 62129722695761) (lf 62129722695761)) (node (lf 3490121) (lf 134148203397140) (lf 3490121) (lf 3490121)))) (node (node (node (lf 112711552868493) (lf 3187075) (lf 882790196608270362) (lf 112711552868493)) (node (lf 67624193450011) (lf 7600770210677578252312) (lf 67624193450011) (lf 67624193450011)) (node (lf 52232909905995) (lf 9371864819434403758126) (lf 52232909905995) (lf 52232909905995)) (node (lf 9445854497302812360920) (lf 1157532868319674418) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 119857371906203) (lf 774706001822973982) (lf 1126015363751493670) (lf 119857371906203)) (node (lf 1548449) (lf 7600842270470639566876) (lf 1548449) (lf 1548449)) (node (lf 14967038111) (lf 8855365006862502707272) (lf 14967038111) (lf 14967038111)) (node (lf 1056893) (lf 1108013062487457896) (lf 1056893) (lf 1056893))) (node (node (lf 89464347826477860678565896) (lf 927843783054745658) (lf 1071972167417954386) (lf 89464347826477860678565896)) (node (lf 1679437) (lf 8043600158137004769310) (lf 1679437) (lf 1679437)) (node (lf 9150666052579048063176) (lf 141301337702408) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3326245) (lf 1107996566926999560) (lf 3326245) (lf 3326245))) (node (node (lf 133603213615283) (lf 7895909104260166680592) (lf 133603213615283) (lf 133603213615283)) (node (lf 119861130461395) (lf 9298140890235679752232) (lf 119861130461395) (lf 119861130461395)) (node (lf 16443662515) (lf 17247862806) (lf 16443662515) (lf 16443662515)) (node (lf 3293523) (lf 134148203528212) (lf 3293523) (lf 3293523)))) (node (node (node (lf 44533509398537) (lf 3506559) (lf 882795691481808932) (lf 44533509398537)) (node (lf 1548349) (lf 7379481339386699038744) (lf 1548349) (lf 1548349)) (node (lf 122610245001371) (lf 9298239972726016966702) (lf 122610245001371) (lf 122610245001371)) (node (lf 140204578857179) (lf 909834887673495620) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 990895282853224588) (lf 783718698635870248) (lf 7748542345840383574084) (lf 990895282853224588)) (node (lf 1459212463588810818) (lf 8855274910680699322396) (lf 1459212463588810818) (lf 1459212463588810818)) (node (lf 1810641) (lf 9371927886321861476428) (lf 1810641) (lf 1810641)) (node (lf 3326211) (lf 1126030759531855982) (lf 3326211) (lf 3326211))) (node (node (lf 7315234853) (lf 1135019264605519939) (lf 7315234853) (lf 7315234853)) (node (lf 990906280989769924) (lf 9371864810638310735902) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 1639371844329504812) (lf 88520081588236) (lf 1639371844329504812) (lf 1639371844329504812)) (node (lf 3391789) (lf 7231862344203410636812) (lf 3391789) (lf 3391789))) (node (node (lf 103915996995749) (lf 9150296708473952649232) (lf 103915996995749) (lf 103915996995749)) (node (lf 134704738771155) (lf 9371765739143089799212) (lf 134704738771155) (lf 134704738771155)) (node (lf 1675407238955171892) (lf 1157540563290570778) (lf 1675407238955171892) (lf 1675407238955171892)) (node (lf 3408225) (lf 1044950569250865172) (lf 3408225) (lf 3408225)))) (node (node (node (lf 47832447000599) (lf 1080943082922860560) (lf 9002920925262728740900) (lf 47832447000599)) (node (lf 12684992669) (lf 9371864807339775852568) (lf 12684992669) (lf 12684992669)) (node (lf 6241820749) (lf 9371846809433940754486) (lf 6241820749) (lf 6241820749)) (node (lf 68727329366109) (lf 1157560357318737988) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 270367) (lf 981879282807103532) (lf 1098986069003436100) (lf 270367)) (node (lf 1892553) (lf 6641584558137745408030) (lf 1892553) (lf 1892553)) (node (lf 133056612319460) (lf 9371927890719907987540) (lf 133056612319460) (lf 133056612319460)) (node (lf 3440913) (lf 111055640641544) (lf 3440913) (lf 3440913))) (node (node (lf 7449468967) (lf 1144031961552699459) (lf 7449468967) (lf 7449468967)) (node (lf 1071978771065200842) (lf 9372026940224896368670) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 132507191861423) (lf 141298250317844) (lf 132507191861423) (lf 132507191861423)) (node (lf 3408193) (lf 8781559983183671934988) (lf 3408193) (lf 3408193))) (node (node (lf 104465954169010) (lf 7527055287578597376016) (lf 104465954169010) (lf 104465954169010)) (node (lf 14564384979) (lf 9371864818334892130348) (lf 14564384979) (lf 14564384979)) (node (lf 9298262528114529304756) (lf 1157536165915082788) (lf 9298262528114529304756) (lf 9298262528114529304756)) (node (lf 3195245) (lf 115454224154646) (lf 3195245) (lf 3195245))))) (node (node (node (node (lf 1188989886728896521) (lf 3228023) (lf 1071972167417741334) (lf 1188989886728896521)) (node (lf 16711622837) (lf 9372026932528314974224) (lf 16711622837) (lf 16711622837)) (node (lf 16711885015) (lf 8855256906177794457646) (lf 16711885015) (lf 16711885015)) (node (lf 9150697582724241866934) (lf 141301337702438) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 32437673631771) (lf 810733699330375708) (lf 945866977925742630) (lf 32437673631771)) (node (lf 17114325151) (lf 6715371533333206204444) (lf 17114325151) (lf 17114325151)) (node (lf 6376087583) (lf 9371900854828492554298) (lf 6376087583) (lf 6376087583)) (node (lf 115457138711704186634616894) (lf 141301337915474) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 125356406571173) (lf 1116991671687995444) (lf 1098989367538319434) (lf 125356406571173)) (node (lf 1486230763086635074) (lf 9371729702649489375262) (lf 1486230763086635074) (lf 1486230763086635074)) (node (lf 1621361844068098088) (lf 141303753916449) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3375389) (lf 909834881834975240) (lf 3375389) (lf 3375389))) (node (node (lf 11879686313) (lf 8043465042451602014224) (lf 11879686313) (lf 11879686313)) (node (lf 14027399313) (lf 7600959370658021179432) (lf 14027399313) (lf 14027399313)) (node (lf 111225898279994892218925104) (lf 88521021014038) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (node (lf 3293515) (lf 945840589646282772) (lf 3293515) (lf 3293515)))) (node (node (node (lf 112161729937549) (lf 3309947) (lf 9224254827052323602458) (lf 112161729937549)) (node (lf 8254873627) (lf 9150296712871999160344) (lf 8254873627) (lf 8254873627)) (node (lf 67626072694811) (lf 9298086850338686091310) (lf 67626072694811) (lf 67626072694811)) (node (lf 2056315) (lf 1157552659529269298) (lf 2056315) (lf 2056315))) (node (node (lf 1286173) (lf 837756396606275614) (lf 8781532982476628590642) (lf 1286173)) (node (lf 2105529) (lf 8855247889082935050268) (lf 2105529) (lf 2105529)) (node (lf 9371950412022486253726) (lf 9298113886230101524552) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 2105597) (lf 130852689133676) (lf 2105597) (lf 2105597))) (node (node (lf 127555161366692) (lf 1135009369000796218) (lf 9003083080138081812562) (lf 127555161366692)) (node (lf 59928551661581) (lf 9371765731446508404766) (lf 59928551661581) (lf 59928551661581)) (node (lf 9150666052579047833768) (lf 17247862792) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3260711) (lf 1071972167417741320) (lf 3260711) (lf 3260711))) (node (node (lf 133053390684339) (lf 9297861653864642740240) (lf 133053390684339) (lf 133053390684339)) (node (lf 1744981) (lf 9372026945722454507560) (lf 1744981) (lf 1744981)) (node (lf 16846315731) (lf 135250735710230) (lf 16846315731) (lf 16846315731)) (node (lf 3539285) (lf 1044942872669356052) (lf 3539285) (lf 3539285)))) (node (node (node (lf 936845490254913676) (lf 711647910458277904) (lf 7453286336677250744356) (lf 936845490254913676)) (node (lf 8389107771) (lf 6715425574329711493144) (lf 8389107771) (lf 8389107771)) (node (lf 138003407790235) (lf 7896026217641687826484) (lf 138003407790235) (lf 138003407790235)) (node (lf 138005018534075) (lf 945863684692525124) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 4228112411) (lf 927833887450095656) (lf 9002920942854914785348) (lf 4228112411)) (node (lf 125908377215173) (lf 8043681221830785957916) (lf 125908377215173) (lf 125908377215173)) (node (lf 2105561) (lf 9298276018015710412876) (lf 2105561) (lf 2105561)) (node (lf 3482023) (lf 1126035157578367094) (lf 3482023) (lf 3482023))) (node (node (lf 90673421238059478307602444) (lf 981897974504865859) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 990906280989720716) (lf 9150512888952648220702) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 69826572574767) (lf 945844441829752844) (lf 69826572574767) (lf 69826572574767)) (node (lf 3227955) (lf 909804095509151756) (lf 3227955) (lf 3227955))) (node (node (lf 1098981675520925874) (lf 6420241635954756255760) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 134704738771141) (lf 8855274919476792344620) (lf 134704738771141) (lf 134704738771141)) (node (lf 139104933028053) (lf 1071945232335880218) (lf 139104933028053) (lf 139104933028053)) (node (lf 3514795) (lf 1108013059601661972) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1252047979033067543) (lf 711652308504789016) (lf 945846088949710884) (lf 1252047979033067543)) (node (lf 4228341807) (lf 9372026936926361485336) (lf 4228341807) (lf 4228341807)) (node (lf 6241755165) (lf 8855401025763917086774) (lf 6241755165) (lf 6241755165)) (node (lf 114852675792889672121417788) (lf 1157562556342026308) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1319071) (lf 1144008871808360492) (lf 9076870048736472842308) (lf 1319071)) (node (lf 1892567) (lf 8855193846986918133790) (lf 1892567) (lf 1892567)) (node (lf 16443547845) (lf 9372062998708729348180) (lf 16443547845) (lf 16443547845)) (node (lf 3195157) (lf 909811792090447880) (lf 3195157) (lf 3195157))) (node (node (lf 130854635831471) (lf 1144034160575987779) (lf 130854635831471) (lf 130854635831471)) (node (lf 7583965263) (lf 9150359772062875484200) (lf 7583965263) (lf 7583965263)) (node (lf 140203773452463) (lf 107762944606228) (lf 140203773452463) (lf 140203773452463)) (node (lf 3522881) (lf 945832894810177548) (lf 3522881) (lf 3522881))) (node (node (lf 135252682408119) (lf 7822230214356251344912) (lf 135252682408119) (lf 135252682408119)) (node (lf 135804653068499) (lf 8855392013067104190508) (lf 135804653068499) (lf 135804653068499)) (node (lf 69827109511223) (lf 1157552658589745188) (lf 69827109511223) (lf 69827109511223)) (node (lf 3211631) (lf 945863679390810134) (lf 3211631) (lf 3211631))))) (node (node (node (node (lf 42333143965709) (lf 3342711) (lf 1108013059601661974) (lf 42333143965709)) (node (lf 4094124083) (lf 6420169582758764707864) (lf 4094124083) (lf 4094124083)) (node (lf 14564368537) (lf 7600896323561772761134) (lf 14564368537) (lf 14564368537)) (node (lf 66528440393833) (lf 130852689133606) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1270064574955225115) (lf 918820090991370268) (lf 1098989367538040870) (lf 1270064574955225115)) (node (lf 96718788214909369626001440) (lf 6641602571436743295004) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6375989279) (lf 9298140900131284402234) (lf 6375989279) (lf 6375989279)) (node (lf 140204578824383) (lf 1157560358258262098) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 161631296618535) (lf 954863182198366262) (lf 9076897073632771997770) (lf 161631296618535)) (node (lf 129206509478091) (lf 7822230222052832739358) (lf 129206509478091) (lf 129206509478091)) (node (lf 128108608430249) (lf 88521021014024) (lf 128108608430249) (lf 128108608430249)) (node (lf 3522845) (lf 1098986069003108360) (lf 3522845) (lf 3522845))) (node (node (lf 16174686377) (lf 5829873768000938803216) (lf 16174686377) (lf 16174686377)) (node (lf 12470404365078758056002) (lf 9298077839840896450600) (lf 12470404365078758056002) (lf 12470404365078758056002)) (node (lf 1153054011731804368) (lf 97867339808790) (lf 1153054011731804368) (lf 1153054011731804368)) (node (lf 3539277) (lf 909817289648668692) (lf 3539277) (lf 3539277)))) (node (node (node (lf 5301854225) (lf 3473789) (lf 9076707896060143026202) (lf 5301854225)) (node (lf 138001528610995) (lf 6641584554839210524696) (lf 138001528610995) (lf 138001528610995)) (node (lf 121510733439179) (lf 9371900848231422787630) (lf 121510733439179) (lf 121510733439179)) (node (lf 69827243499579) (lf 1157555958064201778) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 33537051025421) (lf 954849988058832926) (lf 909824988512075826) (lf 33537051025421)) (node (lf 9445588753034933305504) (lf 8043600157037493141532) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1056857) (lf 9372081006510169096264) (lf 1056857) (lf 1056857)) (node (lf 3187075) (lf 135250735710316) (lf 3187075) (lf 3187075))) (node (node (lf 3959808045) (lf 963880277192015939) (lf 9224480037820018114642) (lf 3959808045)) (node (lf 100344827939109294114897932) (lf 8043618172535514284062) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16846250187) (lf 135250735710216) (lf 16846250187) (lf 16846250187)) (node (lf 3457321) (lf 1071984262045827080) (lf 3457321) (lf 3457321))) (node (node (lf 64325524299827) (lf 6420178585559972954128) (lf 64325524299827) (lf 64325524299827)) (node (lf 46734814781461) (lf 8855220876281263800364) (lf 46734814781461) (lf 46734814781461)) (node (lf 2007157) (lf 88521021112346) (lf 2007157) (lf 2007157)) (node (lf 3539287) (lf 1107993268392067092) (lf 3539287) (lf 3539287)))) (node (node (node (lf 46731190542357) (lf 810727102260609040) (lf 8560172045895129923620) (lf 46731190542357)) (node (lf 8389107757) (lf 8855247886883911794712) (lf 8389107757) (lf 8389107757)) (node (lf 9224371956933029609626) (lf 9297996781644673400884) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9372081034555501002938) (lf 1157552660737228868) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 86441664369572614550798358) (lf 1134999473396146216) (lf 945863681135755332) (lf 86441664369572614550798358)) (node (lf 125358017413317) (lf 8043735265026314502172) (lf 125358017413317) (lf 125358017413317)) (node (lf 9445732885817342951584) (lf 9150539936938691559502) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3211529) (lf 1476558856) (lf 3211529) (lf 3211529))) (node (node (lf 103365905588364) (lf 1144027563506122819) (lf 103365905588364) (lf 103365905588364)) (node (lf 7449731147) (lf 8855401012569777553438) (lf 7449731147) (lf 7449731147)) (node (lf 1648386740367253550) (lf 1071945231396356108) (lf 1648386740367253550) (lf 1648386740367253550)) (node (lf 3391797) (lf 7748515293456293724172) (lf 3391797) (lf 3391797))) (node (node (lf 1499191) (lf 7600833256674315042832) (lf 1499191) (lf 1499191)) (node (lf 1098999269854716114) (lf 8855337969871575646252) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 139104664461525) (lf 1107974029354909722) (lf 139104664461525) (lf 139104664461525)) (node (lf 3228003) (lf 882790193923571734) (lf 3228003) (lf 3228003)))) (node (node (node (lf 48929945346057) (lf 810731500307120152) (lf 909824986230177830) (lf 48929945346057)) (node (lf 4228243487) (lf 6420178592157042720796) (lf 4228243487) (lf 4228243487)) (node (lf 16980353243) (lf 9298276005921082507318) (lf 16980353243) (lf 16980353243)) (node (lf 1153060609606975676) (lf 1157552661139882058) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1351717) (lf 900815587818102830) (lf 9224480030123436720196) (lf 1351717)) (node (lf 12101532535098593321028) (lf 7527046288075924013086) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 16040927463) (lf 9298239996915272777818) (lf 16040927463) (lf 16040927463)) (node (lf 3277079) (lf 882795691481792520) (lf 3277079) (lf 3277079))) (node (node (lf 3288719401) (lf 1135043453861691459) (lf 3288719401) (lf 3288719401)) (node (lf 5436448785) (lf 7895990182247599030312) (lf 5436448785) (lf 5436448785)) (node (lf 8855513644349823500462) (lf 115459526115348) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3227973) (lf 9224317869750525509644) (lf 3227973) (lf 3227973))) (node (node (lf 8120639543) (lf 8043618164838932889616) (lf 8120639543) (lf 8120639543)) (node (lf 1777753) (lf 9298122878036193493036) (lf 1777753) (lf 1777753)) (node (lf 1684415537923153974) (lf 1157555957124677668) (lf 1684415537923153974) (lf 1684415537923153974)) (node (lf 3342703) (lf 1098986069003108374) (lf 3342703) (lf 3342703))))) (node (node (node (node (lf 1207006483456327693) (lf 3449251) (lf 7231925402294775332890) (lf 1207006483456327693)) (node (lf 67624059232283) (lf 6346391613663047041048) (lf 67624059232283) (lf 67624059232283)) (node (lf 1794139) (lf 9371783754641110941742) (lf 1794139) (lf 1794139)) (node (lf 113643749955257345633878072) (lf 141303753916454) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 120407194837147) (lf 1116978477548462108) (lf 115455969345574) (lf 120407194837147)) (node (lf 1564833) (lf 9297933718055750565916) (lf 1564833) (lf 1564833)) (node (lf 17114587355) (lf 9298276008120105762874) (lf 17114587355) (lf 17114587355)) (node (lf 9445881521099197104318) (lf 1071984265468428392) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 22542605918217) (lf 1116992771199623222) (lf 8781695129655400267858) (lf 22542605918217)) (node (lf 119860593524939) (lf 9150395795362336374814) (lf 119860593524939) (lf 119860593524939)) (node (lf 136905372803273) (lf 97867339808776) (lf 136905372803273) (lf 136905372803273)) (node (lf 3195173) (lf 1044946171204288520) (lf 3195173) (lf 3195173))) (node (node (lf 168229171789875) (lf 6715317483540607893520) (lf 168229171789875) (lf 168229171789875)) (node (lf 120410953392339) (lf 8855392010868080934952) (lf 120410953392339) (lf 120410953392339)) (node (lf 1153054011328954544) (lf 115459526115350) (lf 1153054011328954544) (lf 1153054011328954544)) (node (lf 3162451) (lf 1107975676205760532) (lf 3162451) (lf 3162451)))) (node (node (node (lf 148439304618014) (lf 3383707) (lf 9076743924857162055706) (lf 148439304618014)) (node (lf 9224227824150620029082) (lf 6641602569237720039448) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 122610245066955) (lf 8855419035764380090414) (lf 122610245066955) (lf 122610245066955)) (node (lf 140204713140443) (lf 1157560356110778418) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 121506572230797) (lf 1116979577060089886) (lf 9224281861844227407922) (lf 121506572230797)) (node (lf 1613893) (lf 7600896313666168111132) (lf 1613893) (lf 1613893)) (node (lf 1827025) (lf 9371900864724097204300) (lf 1827025) (lf 1827025)) (node (lf 3252619) (lf 1099009161767583854) (lf 3252619) (lf 3252619))) (node (node (lf 19998916654) (lf 1135017065582231619) (lf 19998916654) (lf 19998916654)) (node (lf 112713566560397) (lf 9371783745845017919518) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129722466349) (lf 88520081457164) (lf 62129722466349) (lf 62129722466349)) (node (lf 3244331) (lf 76973061881868) (lf 3244331) (lf 3244331))) (node (node (lf 64324987297813) (lf 7526983229984559317008) (lf 64324987297813) (lf 64324987297813)) (node (lf 102762089264516544363790356) (lf 7822230229749414133804) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 68727329169461) (lf 882794047985975322) (lf 68727329169461) (lf 68727329169461)) (node (lf 3490139) (lf 1071967769371164692) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1243039680132481045) (lf 927820693310562320) (lf 7748542328248197529636) (lf 1243039680132481045)) (node (lf 12685107357) (lf 8855256894083166552088) (lf 12685107357) (lf 12685107357)) (node (lf 6241869909) (lf 9298113875234985246772) (lf 6241869909) (lf 6241869909)) (node (lf 2072701) (lf 1071964474259128388) (lf 2072701) (lf 2072701))) (node (node (lf 999903581619609754) (lf 837764093187670060) (lf 9224317900536851087428) (lf 999903581619609754)) (node (lf 15503843529) (lf 9371927859933582409756) (lf 15503843529) (lf 15503843529)) (node (lf 1990885) (lf 9298239990318203011150) (lf 1990885) (lf 1990885)) (node (lf 3211535) (lf 111055640625160) (lf 3211535) (lf 3211535))) (node (node (lf 3288719399) (lf 981902372551442499) (lf 3288719399) (lf 3288719399)) (node (lf 14966972619) (lf 9298140884738121613342) (lf 14966972619) (lf 14966972619)) (node (lf 132507192090799) (lf 1125988426924900364) (lf 132507192090799) (lf 132507192090799)) (node (lf 3359035) (lf 9224254819355742208012) (lf 3359035) (lf 3359035))) (node (node (lf 65425170161703) (lf 9297933711458680799248) (lf 65425170161703) (lf 65425170161703)) (node (lf 65426781003799) (lf 8043699245025388494892) (lf 65426781003799) (lf 65426781003799)) (node (lf 9298276040563618513108) (lf 141298250334244) (lf 9298276040563618513108) (lf 9298276040563618513108)) (node (lf 3178857) (lf 945846087204503574) (lf 3178857) (lf 3178857)))) (node (node (node (lf 84628054252200188107210760) (lf 963853888912908312) (lf 909834881834975270) (lf 84628054252200188107210760)) (node (lf 12819325103) (lf 7600770212876601507868) (lf 12819325103) (lf 12819325103)) (node (lf 14832803997) (lf 8043699252721969889338) (lf 14832803997) (lf 14832803997)) (node (lf 2089087) (lf 1157555959674814538) (lf 2089087) (lf 2089087))) (node (node (lf 160532187676709) (lf 963865983540813870) (lf 9002956974950468698186) (lf 160532187676709)) (node (lf 14564270277) (lf 6715398556030482104350) (lf 14564270277) (lf 14564270277)) (node (lf 1958119) (lf 9372063014101892137072) (lf 1958119) (lf 1958119)) (node (lf 3424537) (lf 107756703236104) (lf 3424537) (lf 3424537))) (node (node (lf 7583703085) (lf 5829855753602429288464) (lf 7583703085) (lf 7583703085)) (node (lf 14027448525) (lf 6715425583125804515368) (lf 14027448525) (lf 14027448525)) (node (lf 1974385) (lf 10805411860) (lf 1974385) (lf 1974385)) (node (lf 3375433) (lf 111055640641556) (lf 3375433) (lf 3375433))) (node (node (lf 8120639529) (lf 9298077826646756917264) (lf 8120639529) (lf 8120639529)) (node (lf 5973385289) (lf 9150666019036560490540) (lf 5973385289) (lf 5973385289)) (node (lf 140204444672183) (lf 1125990077601628196) (lf 140204444672183) (lf 140204444672183)) (node (lf 3457393) (lf 1044946171204288534) (lf 3457393) (lf 3457393)))))) (node (node (node (node (node (lf 40134926016521) (lf 3309941) (lf 1126010965704917014) (lf 40134926016521)) (node (lf 16711622839) (lf 8855419019271705673744) (lf 16711622839) (lf 16711622839)) (node (lf 8120901657) (lf 6863008546213539004462) (lf 8120901657) (lf 8120901657)) (node (lf 9372063017957968363734) (lf 111061479538726) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 118759605141657) (lf 711654507528044572) (lf 1098986069003108390) (lf 118759605141657)) (node (lf 17114325175) (lf 9297870667660967264284) (lf 17114325175) (lf 17114325175)) (node (lf 6376087639) (lf 8855364999165921312826) (lf 6376087639) (lf 6376087639)) (node (lf 69826975227999) (lf 1044950573076250706) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 1026919682631073957) (lf 1144009971319988270) (lf 9003056054142271029322) (lf 1026919682631073957)) (node (lf 1663051) (lf 8855220868584682405918) (lf 1663051) (lf 1663051)) (node (lf 62129453998121) (lf 17247862817) (lf 62129453998121) (lf 62129453998121)) (node (lf 3244315) (lf 882803388063301640) (lf 3244315) (lf 3244315))) (node (node (lf 11879702697) (lf 7600743184681767469072) (lf 11879702697) (lf 11879702697)) (node (lf 16174948557) (lf 8043618178033072422952) (lf 16174948557) (lf 16174948557)) (node (lf 62129722695729) (lf 135250735710228) (lf 62129722695729) (lf 62129722695729)) (node (lf 3539273) (lf 738675003700232212) (lf 3539273) (lf 3539273)))) (node (node (node (lf 112711552966797) (lf 3219847) (lf 8781532969282489057306) (lf 112711552966797)) (node (lf 3959840795) (lf 7895918115857467949080) (lf 3959840795) (lf 3959840795)) (node (lf 67626341195803) (lf 8043708253324154880046) (lf 67626341195803) (lf 67626341195803)) (node (lf 9445854497302812229816) (lf 1157536166854606898) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 981886983952629915) (lf 783713201077731358) (lf 1071984262045827110) (lf 981886983952629915)) (node (lf 2105533) (lf 8043564128240474112028) (lf 2105533) (lf 2105533)) (node (lf 17114587343) (lf 9150512912042392404040) (lf 17114587343) (lf 17114587343)) (node (lf 1056889) (lf 1157560359734657128) (lf 1056889) (lf 1056889))) (node (node (lf 128104984289445) (lf 981886979388497978) (lf 1098993765584830546) (lf 128104984289445)) (node (lf 59928551710789) (lf 8855256897381701435422) (lf 59928551710789) (lf 59928551710789)) (node (lf 9150666052579048063144) (lf 127554154201096) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3162407) (lf 1126010965704917000) (lf 3162407) (lf 3162407))) (node (node (lf 102266796671155) (lf 8043483056850111528976) (lf 102266796671155) (lf 102266796671155)) (node (lf 133055269994707) (lf 9371927866530652176424) (lf 133055269994707) (lf 133055269994707)) (node (lf 16846348531) (lf 130852689133590) (lf 16846348531) (lf 16846348531)) (node (lf 3342675) (lf 909824986230177812) (lf 3342675) (lf 3342675)))) (node (node (node (lf 82209907429036952849055752) (lf 3539327) (lf 909817289648685092) (lf 82209907429036952849055752)) (node (lf 4094124085) (lf 7600842268271616311320) (lf 4094124085) (lf 4094124085)) (node (lf 138003407855819) (lf 9298276001523035996206) (lf 138003407855819) (lf 138003407855819)) (node (lf 140204578791643) (lf 909834885526011972) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 1302559) (lf 819747495654899752) (lf 8560199085085080240196) (lf 1302559)) (node (lf 1459212463857246274) (lf 9150422815860589019164) (lf 1459212463857246274) (lf 1459212463857246274)) (node (lf 2105565) (lf 9150666036628746534988) (lf 2105565) (lf 2105565)) (node (lf 3350935) (lf 1157562559160598638) (lf 3350935) (lf 3350935))) (node (node (lf 7315365933) (lf 1144026463994478659) (lf 7315365933) (lf 7315365933)) (node (lf 936861435992506508) (lf 7896134291938117009438) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1639378441399271468) (lf 801729253753634828) (lf 1639378441399271468) (lf 1639378441399271468)) (node (lf 3506477) (lf 7453223273088327909388) (lf 3506477) (lf 3506477))) (node (node (lf 134702322573477) (lf 9297870661063897497616) (lf 134702322573477) (lf 134702322573477)) (node (lf 121510330785989) (lf 7527109346167288709164) (lf 121510330785989) (lf 121510330785989)) (node (lf 139104664576213) (lf 1044923634571608090) (lf 139104664576213) (lf 139104664576213)) (node (lf 3440993) (lf 115455969345556) (lf 3440993) (lf 3440993)))) (node (node (node (lf 47832447049751) (lf 1116971880478695440) (lf 9076707901557701165092) (lf 47832447049751)) (node (lf 16980091053) (lf 7896134288639582126104) (lf 16980091053) (lf 16980091053)) (node (lf 8389369941) (lf 9371864823832450269238) (lf 8389369941) (lf 8389369941)) (node (lf 68727329366077) (lf 1126007667169984545) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 270365) (lf 1080958476085649452) (lf 1107993268392394820) (lf 270365)) (node (lf 15503909071) (lf 6715371534432717832222) (lf 15503909071) (lf 15503909071)) (node (lf 16443580645) (lf 9150666041026793046100) (lf 16443580645) (lf 16443580645)) (node (lf 3457297) (lf 115454224023560) (lf 3457297) (lf 3457297))) (node (node (lf 12752126127) (lf 1080983764853276739) (lf 12752126127) (lf 12752126127)) (node (lf 1712209) (lf 9298275992726942973982) (lf 1712209) (lf 1712209)) (node (lf 140203773485263) (lf 10804838420) (lf 140203773485263) (lf 140203773485263)) (node (lf 3440961) (lf 9002920912068589207564) (lf 3440961) (lf 3440961))) (node (node (lf 1107989974287311026) (lf 8043564121643404345360) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 135804250415315) (lf 8855364991469339918380) (lf 135804250415315) (lf 135804250415315)) (node (lf 9298276040562678857908) (lf 945846092506480676) (lf 9298276040562678857908) (lf 9298276040562678857908)) (node (lf 3244397) (lf 882803388063301654) (lf 3244397) (lf 3244397))))) (node (node (node (node (lf 1188989886728962057) (lf 3252619) (lf 1098993765584617494) (lf 1188989886728962057)) (node (lf 12416524441) (lf 9372080975723843518480) (lf 12416524441) (lf 12416524441)) (node (lf 14564384921) (lf 9150404811357684154414) (lf 14564384921) (lf 14564384921)) (node (lf 9372063017957162926262) (lf 127554154201126) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 50029859676187) (lf 819740898585133084) (lf 1044946171204288550) (lf 50029859676187)) (node (lf 516153) (lf 6862945485923151052828) (lf 516153) (lf 516153)) (node (lf 8523604055) (lf 8043744288718243676218) (lf 8523604055) (lf 8523604055)) (node (lf 115457138711704186097745982) (lf 1071972170840522834) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 30239724216359) (lf 837769590745808950) (lf 1107996566927278154) (lf 30239724216359)) (node (lf 1486237360156401730) (lf 6715425577628246376478) (lf 1486237360156401730) (lf 1486237360156401730)) (node (lf 1621357445551554600) (lf 137449759055994) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3391773) (lf 945863679390810120) (lf 3391773) (lf 3391773))) (node (node (lf 11879686289) (lf 8855121781696298680336) (lf 11879686289) (lf 11879686289)) (node (lf 16174948497) (lf 7822320299542938452008) (lf 16174948497) (lf 16174948497)) (node (lf 132507192074449) (lf 90170758299670) (lf 132507192074449) (lf 132507192074449)) (node (lf 3342667) (lf 1098962979258581012) (lf 3342667) (lf 3342667)))) (node (node (node (lf 112161730035853) (lf 3342715) (lf 7748542322750639390746) (lf 112161730035853)) (node (lf 94905178124558541550665754) (lf 9297870665461944008728) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 104576584825608357357961290) (lf 9371873826633658515502) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 69827377979483) (lf 97867340283954) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 15944730714125) (lf 900806791725080606) (lf 9076680887656518287410) (lf 15944730714125)) (node (lf 1450145) (lf 9150395794262824747036) (lf 1450145) (lf 1450145)) (node (lf 778329) (lf 8855419050058031251528) (lf 778329) (lf 778329)) (node (lf 2105593) (lf 141303216980076) (lf 2105593) (lf 2105593))) (node (node (lf 127555698237604) (lf 1144016568389754938) (lf 9076870056433054236754) (lf 127555698237604)) (node (lf 59929625468941) (lf 7527109338470707314718) (lf 59929625468941) (lf 59929625468941)) (node (lf 9150666052578913616040) (lf 130852689133576) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3309863) (lf 1098993765584617480) (lf 3309863) (lf 3309863))) (node (node (lf 133053390700723) (lf 9371648630159615164432) (lf 133053390700723) (lf 133053390700723)) (node (lf 64327403610195) (lf 9372062974519473537064) (lf 64327403610195) (lf 64327403610195)) (node (lf 16846315699) (lf 137449758998550) (lf 16846315699) (lf 16846315699)) (node (lf 3359063) (lf 107759387836436) (lf 3359063) (lf 3359063)))) (node (node (node (lf 114361021759633) (lf 756683906732064784) (lf 7748434241857140441124) (lf 114361021759633)) (node (lf 4094074909) (lf 6862999526919656341528) (lf 4094074909) (lf 4094074909)) (node (lf 9224371956933029675210) (lf 9371765743541136310324) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 138004481663163) (lf 945863682545041476) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 6375596059) (lf 954855485616971816) (lf 9076707919149887209540) (lf 6375596059)) (node (lf 125908377247941) (lf 8043699236229295472668) (lf 125908377247941) (lf 125908377247941)) (node (lf 1777825) (lf 9372062994310682837068) (lf 1777825) (lf 1777825)) (node (lf 3514795) (lf 1157562559697469558) (lf 3514795) (lf 3514795))) (node (node (lf 846773498580074636) (lf 1080977167783411779) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1695823) (lf 9298086841542593069086) (lf 1695823) (lf 1695823)) (node (lf 62129856700463) (lf 1157540562351046668) (lf 62129856700463) (lf 62129856700463)) (node (lf 3277107) (lf 945832893064986636) (lf 3277107) (lf 3277107))) (node (node (lf 1098979476296319140) (lf 6641602564839673528336) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 134705007206597) (lf 9150422824656682041388) (lf 134705007206597) (lf 134705007206597)) (node (lf 139104933028021) (lf 1157555956453589018) (lf 139104933028021) (lf 139104933028021)) (node (lf 3539297) (lf 134148204101652) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1252047979033116695) (lf 756688304778575896) (lf 8781596025174830497828) (lf 1252047979033116695)) (node (lf 4228341791) (lf 9372080980121890029592) (lf 4228341791) (lf 4228341791)) (node (lf 8389369885) (lf 9150548930943806783542) (lf 8389369885) (lf 8389369885)) (node (lf 114852675792886373586534460) (lf 945866983227408458) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1319069) (lf 810743594935025710) (lf 9224444001326417690692) (lf 1319069)) (node (lf 126458200178888) (lf 9371702681051725103134) (lf 126458200178888) (lf 126458200178888)) (node (lf 16443547813) (lf 9298276023513268551766) (lf 16443547813) (lf 16443547813)) (node (lf 3227925) (lf 945840589646282760) (lf 3227925) (lf 3227925))) (node (node (lf 130854635831471) (lf 1117024657037197379) (lf 130854635831471) (lf 130854635831471)) (node (lf 5436465169) (lf 9297933724652820332584) (lf 5436465169) (lf 5436465169)) (node (lf 140203773255855) (lf 141300398063636) (lf 140203773255855) (lf 140203773255855)) (node (lf 3547567) (lf 8781596011980690964492) (lf 3547567) (lf 3547567))) (node (node (lf 135252682399922) (lf 7896017190651223769104) (lf 135252682399922) (lf 135252682399922)) (node (lf 16577650899) (lf 9150539918246993887276) (lf 16577650899) (lf 16577650899)) (node (lf 66528440148023) (lf 90170758889508) (lf 66528440148023) (lf 66528440148023)) (node (lf 3244399) (lf 1044942872669356054) (lf 3244399) (lf 3244399))))) (node (node (node (node (lf 42334217707533) (lf 3375481) (lf 134148204101654) (lf 42334217707533)) (node (lf 33539064487963) (lf 6862891440528599253016) (lf 33539064487963) (lf 33539064487963)) (node (lf 16711885001) (lf 8043618181331607306286) (lf 16711885001) (lf 16711885001)) (node (lf 66528306077785) (lf 141303216980006) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1270064576834273307) (lf 963856087936163868) (lf 1107996566926999590) (lf 1270064576834273307)) (node (lf 1564861) (lf 6862963500321660567580) (lf 1564861) (lf 1564861)) (node (lf 8523603999) (lf 9371927876426256826426) (lf 8523603999) (lf 8523603999)) (node (lf 9445881521099734106334) (lf 1157562557281550418) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 161631833489447) (lf 963870381587324982) (lf 9224471026222716846154) (lf 161631833489447)) (node (lf 129207314784459) (lf 7896017198347805163550) (lf 129207314784459) (lf 129207314784459)) (node (lf 136905372803301) (lf 90170758299656) (lf 136905372803301) (lf 136905372803301)) (node (lf 3359007) (lf 1107993268392067080) (lf 3359007) (lf 3359007))) (node (node (lf 16174686353) (lf 6346382602065745772560) (lf 16174686353) (lf 16174686353)) (node (lf 1522263958689046594) (lf 9371864816135868874792) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 1153054011731804336) (lf 107762944606230) (lf 1153054011731804336) (lf 1153054011731804336)) (node (lf 3359055) (lf 945846087204503572) (lf 3359055) (lf 3359055)))) (node (node (node (lf 5301985297) (lf 3506557) (lf 8560235090792355086362) (lf 5301985297)) (node (lf 138001260109979) (lf 6715371531134182948888) (lf 138001260109979) (lf 138001260109979)) (node (lf 138003542139091) (lf 8855401021365870575662) (lf 138003542139091) (lf 138003542139091)) (node (lf 1702428837122097210) (lf 1098976176418750514) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 85837127663781805736280084) (lf 963857187447791646) (lf 8781560004074392862770) (lf 85837127663781805736280084)) (node (lf 565315) (lf 9371765730346996776988) (lf 565315) (lf 565315)) (node (lf 106390194915959185433296928) (lf 8855365009061525962828) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3195139) (lf 141303753916524) (lf 3195139) (lf 3195139))) (node (node (lf 163831125229612) (lf 981894675969933379) (lf 163831125229612) (lf 163831125229612)) (node (lf 114912724082885) (lf 8855274911780210950174) (lf 114912724082885) (lf 114912724082885)) (node (lf 137454927306954) (lf 137449758998536) (lf 137454927306954) (lf 137454927306954)) (node (lf 3522857) (lf 909804095509004300) (lf 3522857) (lf 3522857))) (node (node (lf 29140480991253) (lf 6641539514444890226704) (lf 29140480991253) (lf 29140480991253)) (node (lf 64327135158293) (lf 9297942734051098345516) (lf 64327135158293) (lf 64327135158293)) (node (lf 68727597867093) (lf 141297579245594) (lf 68727597867093) (lf 68727597867093)) (node (lf 3359067) (lf 945866977925742612) (lf 3359067) (lf 3359067)))) (node (node (node (lf 46732801155093) (lf 819734301515366416) (lf 882795694166409252) (lf 46732801155093)) (node (lf 8389107741) (lf 9150395792063801491480) (lf 8389107741) (lf 8389107741)) (node (lf 9224362949183415074970) (lf 9298059832039456702516) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 9372081034554964132026) (lf 107759387836449) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 122608365592731) (lf 1144006672785104936) (lf 8781596042767016542276) (lf 122608365592731)) (node (lf 125358554284229) (lf 8855419025868775440412) (lf 125358554284229) (lf 125358554284229)) (node (lf 2900034) (lf 8855419053356566134862) (lf 2900034) (lf 2900034)) (node (lf 3293449) (lf 90162369560584) (lf 3293449) (lf 3293449))) (node (node (lf 103365704188044) (lf 1080980466318344259) (lf 103365704188044) (lf 103365704188044)) (node (lf 12322920488879407095882) (lf 9371909846634584522782) (lf 12322920488879407095882) (lf 12322920488879407095882)) (node (lf 1648379043718479918) (lf 1157555955514064908) (lf 1648379043718479918) (lf 1648379043718479918)) (node (lf 3424565) (lf 882782500026875916) (lf 3424565) (lf 3424565))) (node (node (lf 30239992635415) (lf 7822194185559232315408) (lf 30239992635415) (lf 30239992635415)) (node (lf 1098999269854716100) (lf 9150485875051465343020) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 139104664461493) (lf 1125988427864424474) (lf 139104664461493) (lf 139104664461493)) (node (lf 3260771) (lf 945840589646282774) (lf 3260771) (lf 3260771)))) (node (node (node (lf 31337759285257) (lf 819738699561877528) (lf 945853783786012710) (lf 31337759285257)) (node (lf 8523341871) (lf 6641539521041959993372) (lf 8523341871) (lf 8523341871)) (node (lf 14832853149) (lf 9372062982216054931510) (lf 14832853149) (lf 14832853149)) (node (lf 9445872513900345000124) (lf 111061479817290) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1315079681447624741) (lf 918829986596020270) (lf 8560235117180634153034) (lf 1315079681447624741)) (node (lf 12101532530700077006856) (lf 8043555122140730982430) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 16577798375) (lf 9298276025712291807322) (lf 16577798375) (lf 16577798375)) (node (lf 3293463) (lf 909817289648668680) (lf 3293463) (lf 3293463))) (node (node (lf 3288719377) (lf 1144050653250650179) (lf 3288719377) (lf 3288719377)) (node (lf 7583965257) (lf 8855220874082240544808) (lf 7583965257) (lf 7583965257)) (node (lf 9372026984762365821102) (lf 141301337702420) (lf 9372026984762365821102) (lf 9372026984762365821102)) (node (lf 3260741) (lf 90162369576980) (lf 3260741) (lf 3260741))) (node (node (lf 3825639449) (lf 9297996761853464100880) (lf 3825639449) (lf 3825639449)) (node (lf 5973401685) (lf 8855419034664868462636) (lf 5973401685) (lf 5973401685)) (node (lf 1684412239320891446) (lf 1098968479837356068) (lf 1684412239320891446) (lf 1684412239320891446)) (node (lf 3375473) (lf 1107993268392067094) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 1207006484530069517) (lf 3473785) (lf 7748434236359582302234) (lf 1207006484530069517)) (node (lf 67624193450035) (lf 6420178589958019465240) (lf 67624193450035) (lf 67624193450035)) (node (lf 67626206978123) (lf 8855337970971087274030) (lf 67626206978123) (lf 67626206978123)) (node (lf 136905775554793) (lf 137449758998566) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 120409073885339) (lf 1134992876326379548) (lf 1071972167417741350) (lf 120409073885339)) (node (lf 2105535) (lf 9371720694350722990108) (lf 2105535) (lf 2105535)) (node (lf 14967070879) (lf 9372062984415078187066) (lf 14967070879) (lf 14967070879)) (node (lf 9445881518900173848766) (lf 1157555961688080488) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 57727112241189) (lf 1135007169977540662) (lf 9003056058540317540434) (lf 57727112241189)) (node (lf 128656686547147) (lf 9297969747952281223198) (lf 128656686547147) (lf 128656686547147)) (node (lf 136905372803241) (lf 111061479538696) (lf 136905372803241) (lf 136905372803241)) (node (lf 3227941) (lf 111057922768904) (lf 3227941) (lf 3227941))) (node (node (lf 168229171806259) (lf 6862891436130552741904) (lf 168229171806259) (lf 168229171806259)) (node (lf 133605092925651) (lf 9150539916047970631720) (lf 133605092925651) (lf 133605092925651)) (node (lf 16577896691) (lf 127554154201110) (lf 16577896691) (lf 16577896691)) (node (lf 3195219) (lf 107756703236116) (lf 3195219) (lf 3195219)))) (node (node (node (lf 1187857) (lf 3408255) (lf 9224317877447106904090) (lf 1187857)) (node (lf 1126004373065261210) (lf 6862963498122637312024) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 138003676356819) (lf 9298140893534214635566) (lf 138003676356819) (lf 138003676356819)) (node (lf 139105067229371) (lf 1125997774183022642) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 990879889489084556) (lf 1134993975838007326) (lf 8560235103986494619698) (lf 990879889489084556)) (node (lf 46734412161093) (lf 7822257242551085383708) (lf 46734412161093) (lf 46734412161093)) (node (lf 2105567) (lf 8855401037858544992332) (lf 2105567) (lf 2105567)) (node (lf 3285391) (lf 1157559260625666158) (lf 3285391) (lf 3285391))) (node (node (lf 1417261) (lf 1144024264971190339) (lf 1417261) (lf 1417261)) (node (lf 121509793849485) (lf 8043681222930297585694) (lf 121509793849485) (lf 121509793849485)) (node (lf 68726792233005) (lf 725164211797442572) (lf 68726792233005) (lf 68726792233005)) (node (lf 3260715) (lf 7231817308207136849932) (lf 3260715) (lf 3260715))) (node (node (lf 93091568025198314593337380) (lf 7822131135164449013776) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 102762974726248130400632852) (lf 9150395803058917769260) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1675407239156768852) (lf 909815645750247450) (lf 1675407239156768852) (lf 1675407239156768852)) (node (lf 3539291) (lf 1098989367538040852) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1243039680132513813) (lf 954842291477438480) (lf 8560199067492894195748) (lf 1243039680132513813)) (node (lf 16980091067) (lf 9150404799263056248856) (lf 16980091067) (lf 16980091067)) (node (lf 6241869901) (lf 9298239976024551850036) (lf 6241869901) (lf 6241869901)) (node (lf 68727732084845) (lf 1157555959272161348) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 999903581619609754) (lf 900814488306475052) (lf 9003056050843736145988) (lf 999903581619609754)) (node (lf 1695945) (lf 9298275991627431346204) (lf 1695945) (lf 1695945)) (node (lf 1925351) (lf 9372026966613175435342) (lf 1925351) (lf 1925351)) (node (lf 3244303) (lf 127550328307720) (lf 3244303) (lf 3244303))) (node (node (lf 385063) (lf 1080981565829988419) (lf 385063) (lf 385063)) (node (lf 16040714443) (lf 9371927861033094037534) (lf 16040714443) (lf 16040714443)) (node (lf 140203907735783) (lf 10804707348) (lf 140203907735783) (lf 140203907735783)) (node (lf 3522875) (lf 7748542315054057996300) (lf 3522875) (lf 3522875))) (node (node (lf 65424633159703) (lf 9371720687753653223440) (lf 65424633159703) (lf 65424633159703)) (node (lf 12618104422856315822162) (lf 8855355984270085161004) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 9298276040563618513076) (lf 801730904430362660) (lf 9298276040563618513076) (lf 9298276040563618513076)) (node (lf 3211625) (lf 90167201529878) (lf 3211625) (lf 3211625)))) (node (node (node (lf 84628054252200188107194376) (lf 1080947480969371672) (lf 945863679390810150) (lf 84628054252200188107194376)) (node (lf 12819325087) (lf 7822131141761518780444) (lf 12819325087) (lf 12819325087)) (node (lf 16980353229) (lf 8855355991966666555450) (lf 16980353229) (lf 16980353229)) (node (lf 69827243729007) (lf 1157559258209747018) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 99517413531813) (lf 981880382318731310) (lf 9076743951245441122378) (lf 99517413531813)) (node (lf 15638012101) (lf 6862972508620426952734) (lf 15638012101) (lf 15638012101)) (node (lf 2023655) (lf 9372081032898448162936) (lf 2023655) (lf 2023655)) (node (lf 3473689) (lf 111055640772616) (lf 3473689) (lf 3473689))) (node (node (lf 3288670225) (lf 6198790635077291409424) (lf 3288670225) (lf 3288670225)) (node (lf 14027448521) (lf 7822230227550390878248) (lf 14027448521) (lf 14027448521)) (node (lf 62129856946281) (lf 17247862804) (lf 62129856946281) (lf 62129856946281)) (node (lf 3408201) (lf 115454224023572) (lf 3408201) (lf 3408201))) (node (node (lf 8120639513) (lf 9371864802941729341456) (lf 8120639513) (lf 8120639513)) (node (lf 8120901717) (lf 9298239971626505338924) (lf 8120901717) (lf 8120901717)) (node (lf 136905775308983) (lf 1157562554194542628) (lf 136905775308983) (lf 136905775308983)) (node (lf 3482023) (lf 111057922768918) (lf 3482023) (lf 3482023)))))))
set_option maxRecDepth 524288 in
private def p32533 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5a2326c6b10d560ac414f864d0a6246640b385728d8f1cc41cd86c70f4d47060af813ca377463c39351b18d8e1d0a8ccc4fd0c9945ce36387308dbb209c36e515fa33204623c5c8270f3d1e26407878a8c9b1ab435582a7053e1e2432686570ca216bc11c514f858e2dae3b886b50d871acc000464d8f121ab4355841d0d862dac32684dd0ca6084c8a78e911cbe3abc8b98ebf09ce13bc74f8df522be047c0a291a78e7a03e435e871ea2e70aec8b7c3b323591c963638724a29f084c8dd8e51056e44ec8ae513da29604da326cb6b227a193426386c3083a1e2435786ab099a0ac4156829f02d213942d085a70b5e0f4471e81e71c5238d471c8e2502c20ecc8d88c350bda30c25b5d13d0c9a1b0c20e878905620a7c5b5914f02d213942d78e3505761abc35582ad053e169c2d78e3d03ce135c0b087d723621afc3d191730735453e3c486c30c9a44f45b586ad0d5613743298213229e084c27882bb2296457a5b5c6b105620ab41538e911c5216bc27284f109d237a409581511d123a3408f81450afe2daa89ec6c30f121ab435582b1053e1384329821302d2469c7488161227a1cf435e87d51d1a13e48b78e88a37b0cf416c51a78f121ab435584e10ca6469c10984d9083a1abc8de85dd0bbe37841d681b1238647028e2c2bb0731470e15d8213227a1cf435e87a1073147066fa8eaf22be051407e91bfa31e1ce28dec2bb083a46ec75f91b7235946ee15d8213229946e68bf879ca29f0aec8a5914ea34f1e248d351658002459407e51a789c2469a375c8250dd5025e0578096a36f0edc6c051b5857616e42db819d23460e628d4c7c10f4931d615d85bd2359301e3f887a28c9b1b0c8d485a10b4e193463a8dc51d2a07647488199053e0ab40f382b102de05941138c069b130fcc1774c7598ea374c76482bb044e467263acd8903320a7c15681e7083a31d435f91b38fae0aec26b4c7585761abc356874f0f46066c63a8398a3630aec35786ab02c2135c6098c0f0fae17ac35f87a3073546be8b081129b13076476482bb083a36248d6c39923571e8c35f91909b130edc6c451a983321e248d3c6ad0d560a9c14f82390ca5469615d839b033e468e3d287c10ea146860b28118a33f3b241d98e648d871e2435686ab0b5a111c3618652a33b07648a9c4d722a6067a8cdc6ab055a0a7c0f2860898eb16ec2de8c74a3331ca435c874b033d017e057805ea32f44fc3a5519583361d2c35c8729022d464e1e585dca3231f5c26b518f904a1c6a8c6d1892317454c26b5189837206728c3d1470f15461626b819d22a71f5c5b6c7f10e9d1aee40786ba8d87084c20e8b6d1cfa0ae48a98eaf0d86460609f878da29604ea361c4c705660a9c8c2813b0e821b0c3c6830f065646028c2c4c705660a9c0a491819aae030401751539cfa0ae4192914296db2db41099152a2e717bc8b8c5f118910c3e15c830ea2a7454c3ea86bd0e7a44f28a9c4ff22a545be2bf9180a2a70a7c158816909ae0ae40b091709bc31abc35681c70bbd37063e98310976f1ac43568dc1176d2db614f82b102d2084c20e84d1098e13945b6915309d613a41a28de122de0a9c15881510d621ab473c91731bc945be89e916f23071d048bec7c10f19378615382b102a21ac43568e5b1bc245ce0b09172a2a70a7c158816922a645f28b7c2b706aa0c428a9c161227a1cf435e87d523021abc8a9850522de39d28c0c6b11202135a8bec161227a45e639d86b90e5204528a9c90309ad2db62728e7d083a45dc5b651438fa60c3a5b6ceaf05721abc15882ad054e3b0c3e9830f064e397c27884ed09d205446fa812b1d7e3a7c0a28615023e2db23e9d1570f151e2635686ab09c614d48a186550fa60ae420e84e322a6372c757816106aa0c443c4878d0d721b0c3948741229e089c71881af03aa04628a9c7d30572107414f82b102d2138c26f91790faa1af439e878b061e46040b0917d22a546066e08138a2ff20943b85179a2de1f4a8bbc6af0d5645da8a9c29f056205a40af915322f145f635786ab03aa182476181d9035e38d28bdc2c9068945e615c873b0f1204e41878dc18d621ab429e853f18891f4e26384bf08a20a7c158816909c6137c26d86af0d56370473e8e7902c21f4c8b8917787de181a8bac11922c345843945171855a0a7c74184d703da45c23e9c7d30faa1ae435e87290e7a04f409c8227027e05147138de5035e04240ea811b022545ce0a28bb1176f2edc29c8bb4a2870a7c15881690a6a138c26f86af0d56084c32791430c1245b473e8e8302c244f439e86bd0faa135c8b8c6af0d5623c448385ed120545be15c84d6a2db0ae48b5c4d70fb245a636186c10001459e00091658e3620943595163815e00828afd13d027645660a28df4a29f44f475751438426138c26f81d52286457c8ac5143855a0a7c0f6914f027a07548a1514f82c239f435786ab0c0e0fbc89d842b229d458635c86b78d6e00028afc1611b9d457626b91490279456e407873ca2b3450c09e51578d7a45563ea84d6a2a71ae43948118a29f0ae435886ad229e3abc26b87d50d7a1cf43c5813b061e454629e853f19e9453e15c914da27a452e26b91498e7a451e40787d4a28b44f48a1c11922831cec89fc8270e5144f60b0813ca2773a4489cc1611c190e5615d8394a26f0ddc0c085070b15) (ReplayFast.packedGroup 6 0x133415982ad0f520044012802713e22adc92c922e8f531aac3588c730d5e31dc06e8c650a061ab463c8e9b0a762f1415882a702a91ae635586b118e61abc63b80dd18ca140c3568c7918d616dc35c877185ae48142768ea28d731ab43558c790d5e31dc63585b70d6231cc06e8c650a06134426382ad054e1ae4633834d00221ea43b88eb30a762f14012802713e22adc93081fd03f2494c5c247a9898e134435586ad18f21ac463980dd18ca1ae4633834d00221abc63b850305620ab474d853b178a009401389f1156e49840fe81f9170a313c07f81328ee31ac435786ad09ce177427085248d7314e415f8e5a8d6b0ed46bf411189da0b6206ec6ab0d6231cc3568c7901ba319c29c84bf05660ac415682a7053e0b8c07091fb1b4a31c4596806314c1037635886af09a21334263811101ba0b2418284f90a4e139c1eb40dd8d561ac46398111170a03743568c79099a0acc15686b50a76496c5e246b58d5a1aac63c86af18ee31ac2db86b118e604445c28505064a3a6c75984e70d69044615882ad0222140409841118f52499475983251d36146c08886b585e21aac49086af0d5a179c2ee81b10b4a38c40cd87490d6a1dc416182ff1cb504463d4811b064a0bc43558921075a0b2472d82c10ee21dcc35a86b90e4e1b5406e82f10d560b7c0068e1318d200dc08852658d561abc63b86ad18f2133426385b50b6e31ac16483d68f531aac3588c730d5a31e426884cd098e14ec9378bc524ae27c43d4834d060a00440138501156e4984635926524d248ba932c6ab0d5e49c463b522f8d5a1aac63c825708de1ac4639837b01d61abc63b86a1056648ba930c6ad0d5631e412b846f0d6231cc1bd80eb0d5e31dc35082b30b6e0ffc917c61d1032206c36486cb0e1e1f1c05c84b70116033c9178b2c8f531aac3588c730d5a31e429d8bc524de1abc63b86a1099a131c15982ad054e0af41648c6b0b6e0ffc2338d330a02187440c86c90f520f040448a6100aa4982699c2b1055a04c206ec6ab0d5e31dc3588c730d5a31e426884cd05620ab493285010a0a2e146968305026614ec29c84f1178a319c07f82c9189e179c2dc8d3281a71ab43558c790d4212fc159829f08de095c25b80b9052a034c04580dd1659499635586af18ee1ac463986ad18f213442638d2d0a7614e45e28c6724de49b4933834d0022009401389f1156e03ac0c1846f04ae498c37186c90e1e02e405d926524e3101c9258a60a4df1aac3578c77099a0acc156925983fe4962936c6ab0d5e31dc63583ff0d5a31e42db86b118e634b429c8c670a762f1435082b1054e187440d86cb0dca34a492b8d3313e2139c0c185e70bba498c270815924d703fc2935263802200944f880eb24c549a62da83d6a4cf1aac3588c730d5a31e41648c670a7234b2932c08b0d561abc63b86b118e61ab463c86a109a2133426382b3054e0f5c06085b5156e187433780af103614ec29c86cb178a319c372834d004a27c40c1926386f6011a930cab7004e0312337c25708de1874337925f903249764198830a4b7495c4f8800324b30224530525789a20acc158802500a1495639187798f821de2929cc4f01fe074a381c6d10e0549461da8d84a49f3b2c1148e38a49b2dac16145799aa6050c6f845778af2137c2bb524b899a0acc1568084a47316b491c52498b5e08dc0d7524789ba06ba922ceaf02c2384a6f0c4ef0b4a3782921d1ab0735490627d8570a47f456c3d046b38002003c36986b2a47b003491dc7270da7209436952398d5a1aac328844b0c9948de158829f02cd48d60eb915ea46706f407e52318d56129c26a4a97952e09341248a9c952f2a5c12a8ac8a45f0a7c25f80dea45b03bc060522b896e1a3441d87c2a44703bc23b9222a453484c2285227806e00d450f5225830a0552911c49b09a9485624d8d6524291676358838b0b394886358859c9acb11c423982d89ac735946b182b4a43f169c304521d944a00cc523521b8eca0a528a4c4d7229204e290cc57f0aad485e0d685b10b4a0f5290ac37f05fa1352909c3a5074e16b422a5209a4120a52307c3dd03b6296a305c60b09c2183a908c5ab0359483e2d38606a41b1b443e7520b8d96206a3e5c4b70e1e20cc3e2479388ba121c1fb8393096e0ef43e2874790661ea2367c6cf0f9612da19ac25508d614fc0a683350e8e1f343c952098ec620ee41e883a8e0b1c14379c8270de5481e20b86288e0f203c383520589d20b5a901c5af035d4806291862a9a83350c6a082b4a3ff14d41a251fd85920f426fecdfd1bfe0ad28fdc0f123ca133415a4757903a1d5a8fcc5a709c947de07f8261039547d62788344810303c40404d699ace35a415a51f381da03c450d478b8f161bca8f8c70923df1fc439f51ed859613928f5c30d2307460c09d51e98b5e13928f3c0f10832021a8f2c0f1010d0366076827f01b1478e27d84e4a3c300f48efc72b101e1b7a8eec69309f618423aec83d0eb9476e29884e486670c2419946918d461a428ecc6a90b16475e14a87fd0ffe1da28eac7a123a7203c41451d185fe0bba8e7c4ef09c947362d584e48fef12dc1ef87c30f5f20f43d747978fee20f43cb51cb8a86472639c87e3904a1f8a8e3d1610229470e39686f58fe21bd2611c6b10d5a1aac671854d19b92ede3568bb718454666158829f0a66)) (q (ReplayFast.packedGroup 6 0x1ff6048808d16bd1fee116813a8ff313f42b847d78fae26bc00c89de8faf005400b8a9e8f97384475381d91c591ea612b846f0cd6497c30c47a3854e0a7c29a823e8f0f0554084478389e20b5a3c0c5ab0c111cd63ff87348ed31abc35683cb0b46177237ec81d0df91d9e1e9814c8ecb1d9c14a475989d21492044c09b01121aac358875914191d6e35886af05620ab427a852509d604a23acc6b10d561abc25f82b305620ab414f80e1026204a45b284f909d6149416f803519bd022635586b1141a492c04486b10d5612fc159829f05be337c070803516c91d56074807f008e1bf440e86e483c7208c0f186d10eb51d160b18e168e7b20f43ac47018f9602e22e5c7cd0e01087e35886ab043e140c2e5421f8d621aac10f8cb08dcf1bf440e87c68d9b1b3437347378da21efa38bc83d0e2d1bee2fc874b0d97209c40546bf8d5e1ab4355859f0c0e18242ef83d903aa06c41cb91a303351af627185dc8d7338c475b82ad053e1afa2e5c509175914b6277810a873339941938e82843f14145c840898d621abc17c86ab19fa29b45d68cb10a120024694405180a21aac3588ccb0d5a3344044853b0a5a2f92068c2b1055a04a204ed25501f5022669680511be21aac15882ad0252384c08e8b9680a31aac3578ccf0d5a33443588ccb00a22e5c282808917ca042429d84eb1d35022604480510d5e1ac408180c1011202746f0810303621abc3558ccf0d62332c0288b970a0a251c3568cd1054e0a7c2e58e2d0bba0eb410f80d109be194c32883990472112c74440d18d5e1aac66786b1199601445cb8505013a3784068821f9c5a1aac153829f1d5608ec1148c8281a31abc3558ccf0d62332c0288b970a0a027404485cb020613942988e9f02c61abc3558ccf0d62332c0288b970a0a027404485cb0206139429882b1053e05a4612409d8112040c09f86af0d56333c3588ccb00a22e5c28289470d5a334415682a7013a034474d865f1d56087c35e8c250d9214c435c46c985620a7c0b446bd8d5e1aac66786b1199601445cb85050d7a14c40b18e9e8d7b022415682a70d7313942f0c5af0399087e35686ab09be138432984d704261f540dfc6bd0e7a04ea068c6af0112040c3588051018313e4293409d8112040c35786ab199e1ac46658051172e1414751852709ea1ae2044c6af0d56333c3588ccb00a22e5c28286ad19a2316408585b909de13ac75140518d561abc66786ad19a21ac466584cd05660ab402885b918b203fc5f2853b1a5a02246bf8a6500e23692028c6ab00a227fc04dc4d105620acc027405180a200fc04d80ff0059026e35584cd05660ab462c85e10d5e1aac66781f90d5a334412886b11996060c07580f50d42131c15982a7080e03440298ad101821cdc3648755106206fc04d82950ece1b2c40d86fa8137066435586ad19a21a843a28b45013602746418cc5043e11843354745855a0a7c13981e501a51cde35786ab199e07e435088190df718742808d3281a31abc3558ccf080e07e43568cd104a21ac4665818301d603d435084bf05660a7c0e087550d921bec3b2807b052a03440708b4480a30ac415381550d561ac4665805113fe1ab466884c705660a9c5f2853b1aa6004c0628ad080a3134415982b100a11afe70981e703b2034a1ccc6ad0d56135c3eb86bf0e9e1e8c0ce8399042618cc387c6531d55172e2d18e890d5635ec2e58111197a0ed472a46e389ae461c18646b99d7e1aac158829f02d238640b08c248bcf1b343fe45e181122992297c2ad054e074a296c2b1054e054217cc52f09b214b20bec7ff0f0505362f384dd0bc103763c0881d0ff5034e35886af0d5a1aac35084cd098e31e46398c7701ba31941bb84030a061ae43d480d3178a05f429d858d0ff61b2c3c0814d0dc60be20a6c14d00221aac9258a6101ba319426882b30562001402889f0829b1aac3588c7301ba31941bb86af18ee140c3568c7901a62f1429d86a102fa16343fc86c90e8a1ea475985b9189e095415682a7029a19be07a81d281a71aac3d486b118e61abc63b80dd18ca140c3568c79055a0a9c33785b9189e034c63385391d36074c35886af020603fc29746e3857a0f5a069c6ab0d5e31dc9258a6103fe03a406e8c6508061ac4639837718d61cdc0088027004a2adc4f8818324c61b8c37286e70d921b2c366870f0dfa1da43e480d300f91cde63586ab0d5e31dc3568c790cde16e4627924b14c207fc3588c7301ba3194281840306ee134426382b1054e0d340ac82bd01ea03fc17c8b850f0e060409286d10e6d19be35586af18ee492c53081ff0f521ac463980dd18ca140c20183770d5a31e435084d1098e3acc30e8539103e319c366878318d60be433782bd069931ae355924b14c20374632800524ae27c23d4c6ab0d6231cc3578c7701ba3194281840306ee1ab463c86a1099a0acc15685b50f522f140be853b0b1a1fec365881b24b218723d4c7a909ce1abc35686b101ba149427085df0a5e0ac41538c6981fe0542337c0110d561ac463986af18ee0374632850308060ddc35081ff0c3a206c365866f01d21b9455b802313e2060c023466f80221aac3588c730d5e31dc06e8c650a06100c3568c790d4219bc917853913e2009463347a98d561ac463986ad18f21abc63b80dd18ca140c74d853918ce14ec5e285b50806) (ReplayFast.packedGroup 6 0x30e07780c281c303b4070459b8d62166a2ccc6b10b31165e35885968b2b1ac42ca4be58d5244da041c0f1010519ee356867a8c571abc315469f8d561a7a314c6af0c51189e35786268c4b1abc31240db81da036a06fc0ed01bd1a76355869c8d371aac34d46998d561a6234bc6ab0d2d19e635686788cef1ab433b46758d5a19d2339c6ad0ce52d160798be4905303c45a24733903a1cca3e8c19f0e9e04ea3b6c295096e48343b6471b89ae1c6c3e847638ec60a523f7c2950ede1db23eac19f027a1d3e8f7874e8d831f0436082b900011e9626b91530fb21f543e0880f0f4a20a4661839a82e3135c8a387ee82d705ac14d8170a2af168c2724cf999f2385a6ecc33d02b132be33f8cae94df1ab43558a6e9aa7197c7514cf99c6a07647614ca78cfe0222652c6ad0d5611342d38650991306ec6c54c298426457a5bad1e102311b863e086e085bb0ac415682dd09f204c2387cc891c410b7616e82b1053e059c38784df0d5613f427c84ff0e8a384474f8ea724722dd475581d50cfe0464483916096e70754532c213035d0b76158829f02ce0b74532874516e50b76158829f02ce13f416e874516ed2e3630a85f696f71ac45c68b7b0a1214146524b7b8d621abc66d8507194d2dd627c84fd18960b845bb8e9f19f23aaa415c4490645204660486af0d5630bc2f68c2a8fb71ab435584470ca11cc63f888108e531fc4415470f85620a7c27e84ff02de2dd41ec87450e1e046c3948c4b1c3a3a5415d91c68e5313fc156829f03d91c3e27e874516ea0a7c158816f09fe13e426f8d530e1e1ca43988ea70fb60d54741832318762dea398c4f909fe0a7c15884fd02de2dd43a28d530e1e1cc4394c6af0d56384470e87db22ae1ca25bdcd5309fa1d1414f82b102de13fc27c8b7b0e623a9c5b9c2e516ed1f6e35886af16e630ac2828c288e631c3c6a984fd0e8a2dd41ec829f056205bc3558c4b03aa468439887610fb637648ab890709ad455e35886af0bd6152c6214dd98d5e1aac61785eb18552dee35786ab1c223874710867f0e530224624850516f51c3e6a984fd0e8a2dd41ec829f056205bc27f84f909c2137c35686ab069e0b745bb8e111d4e312c0ea81190e621ca43b088270fea1cec2ac91c10cfe084c3874d5389fa1d145ba83d9053e0ac40b784ff1d86385c7488c4b057607548ba4b75856213e4156813116e930ee226864c96eb13f43a282ed053e0ac427e816f09fe13e427084df0d5a1aac1568c3b16ea384474f8ea70cfe312c7558d5303cd2dde3578b76971b1ac43578b8c9b7711343284d538ca608dc3264b79a29647025bbcb77183e2de42818b708e8b057c3a24cf98cfe034c10f8e1103be36825d3c6af0d56022467c8505174d33f635886ad011233d43188c90973b16dc5ce47bd885e1a343de87cd108933ce32f8ce389ae18dc8e987d499c3203c3f7471b904a1c6c07c4cd18a720142659c2f102360be2657c63922ae20a25d1c6b10d5e32bc679850917452dde35886af16ed322672081d71b6130e66708c2b0a9a336a61bc34f02b615da10fc6af0d56022410f8cd10a0e32ca610c63923aa0e6a5bac6b10d5e2dd260fc5050a0e30825bbcc4316ee142460f4b7598722dd42828c36990f31cc35886ab190e15346444cdf83aa454a3a1c7430c721d844174b9b983218c46224b8d97322e6c2818b8c99a31abc355821f175d333e33f855898971abc3558c4b199e17b42f58c0a999f1aac3578c4b01a617bc61d47ed904e1fb2665ce0d03b238a23b4cec91d2a1da47324cc58fb6135a661c5f10c7132f631a8633010d32d626c82d49963197c30a8c9c99071aac0438c410c6630725dac08f179527a62a589e9006a2c1a5d9cbb50a962eca63ccd5702923aba63bcbcb0c622fe2639c5510a9e0222635cdcf045a3b1a4fdc2b90fa527964f289fb007226f24f3cc67138200e44f34c67806a00dc5824c659986330429d8bdc8dbf032401e86bb80021aec36f4a658d621aac53245d581ce01540fd807e8b8f171c2ea84e48b1b1aa40c085070b1931660c7804c989f127434f4c4b981e45c461c4c25a28204da5f2c38f032e013a5e2c2690cf12eb61c2847309a9162e354858a972f176423d867697231ab410685cf0c4d031607780c4971716ac1d54b8584ae19b25a2c20501092b7625c84bd06912b4620584a106fe1352565c2a9053213f40b7473781ce092c04880b68e33039c246808f00ce035421887370e310ace15284c90566190c33c446d81d6005423680ba956f039c129801301752a7e013826524491b9e25b86e700f50216207808494df169c32947598d621abc27c82ff0eb1283627f8a0c94db07f40924a0d8b5245da3adc33d0055021e04486ad0d561abc67f8a6d196a140c15984d1099a12fc15882ad053e013c507808701c229bc5b480051a5200cc50686b10d5e1d6c17c4a6d85be1ab43558ce30136283c15984bf053e038401a8b6894cb48dc2bb46e98f9a1ba2506c16f18950cce22f833293ff04fc01749f18b3e139c27b84e493bf05146f6476989da1da2389c7cd0e2526be15b924c928f167c27240c18d621abc060483189da13923fec7fd15ba2b2c0498a888ffb1ff459e808f192d206e40d822d044e3902368c6d10e31206e6ec82291b75206628281fd23ae1632405c0890d5e1aac64f85051715))) (q (q (ReplayFast.packedGroup 6 0x2e9465e862f193632742828b88974b1ab467e8cf70a0a2e943188b8699ef1abc3568cf70c62324a995c2bb22a93296153829f14de329411c53298c2a17ca3edc5ad0fb54c9e064803c99ff0adc35786ad0d56135c3618779231e0b1c07e83b30b7616f49818cfea64b0b7435886ab06be15c23a1c74302794c8e19282c2a6430d3c0b18cce9ba710742248caf045a374a98fc5bd22c94c761d98818a63746947125319899a131c1ce83d098631abc3568c30a62f0ecc1ca40c18182046c710931582c20452989d15b0f1204f46398310a34f469c09d47f18fe204f25cdc6b10d5a2e6a988d25d0ed51c462f387108fe31fc43a0530f8c2a3afa35fc5dd075a1afa61ccbb90d621abc3558c38a61b0aec985c16122e94c262149242a60f152c6224b279c423b3c0ec8e4094bb29740318b26a60b3a241d98ea2a4a330649288e9298330ecc1dc8d76982b305435886ab18323072618cc31186616e460153039d2a19fc74b4c198a963062980ceab0cfe3a9a694c2290fa12fae1da8d8097671ac43558bb2977331cc35886af0d56310c2a58c4897672f9c5d98bb897cf31cc35886ab17ce15345f54b7796ee31cc5bd4d1ba60234a408f8d1aa60304740918e10a5ff16e475f52fd8ade1a7a97dc2070c514be62388454a5ef062c2cc52f5841e4792979c41108120bba978c4ed079a4bbe17e82d6a5db15fc94f8544a5d716b422583a8a56f0ae48aa915b0f12338495b5145835a06ac10981d522894ba625e83f2a5cf08040f4526f821609849124da1844e49ba6cfcda11b3e0ad2972c5a1257d4b8e335925d24354ade95b8138a55b0c9c95652e18db2455296fc1df022d4b7628182c0a5b7112c94b5253827e494a96cc2a30552073296bc1db033d02568c8870901291e163c28294a5ab196c32984752561353e6a78d4d056937166e28dc305694b4e2d085d90cb14b460ec8112a59f07640cd52cd870e48827d2c3b31f494b2e1c392c983221662963c5f7258b1cc439652c38cce11843b6528387ba4a0a904d2090d1d4b06086820902614afe0e381aaa57b13c42ce81950322042295dc41d2389007e0a4801ea5730c9416c527fa4fe1e3a95bc30d0a7a155a3fad1b10fe94ad62d683a9074e0f9421f52b38cb6194412f867aa563098c33d5255840e189a3a7d25501f106fe0df871e83df1d3c0ce41eb83de0a640f552af8236471a956c30f083a0ea41d682c6a5570f2c16b52a98242045a953c4e905fe0b52952c4ed25470f2c16c443f886e10fc26a52a18cb219ec14b869ea53f1f8c361529d89da0b5294dc15f20fd4a661e583a6a52f16b41d549fb93f60c3294ac3870b314a4e1c08598a5230eb440c528f83620532946c53110614a2e2bf850e817b029407780bd09a94a260c28150a50f168427384e4a50b1b843a0528383be01ba940c2f1058149fe8d881388caf07fc3b646558cae138c32a527d823a03e293dc163027149e60b19148a4ef0df416a527582be49ce0ef8118a4e31e7c379806ea4df07643ea526d8b5e497a934c15f02311e663cc87c4a4cf13a490282d5081211e426a52658a5214941089263881a189a930d1bf0271497e27484e4a4b70a840a8525982be04848e3525782be04e2929c11b0211492e30a85c29033206426b523980e248be03686f52321489e8b487510335487632e8546a41b13c4086520782aa0432900c7c90e9147ee27891f786860b628f7c28501c147ae020801ea0b305148e74f9387660edc7c94f9ba0b20ed47cd51d7832a48828eac3b5058d473e09180f8a37346a439151a38db61d028c3c2670cf545de0ad857d0ae9203e1da880e984301048aa86d9003d2e1611387d09063168441849e984b6055241ec6cf108920ce109813c904f13c416c48258576000240ec5af046e06b240cd1a9072d203e1cb8805a3720b1a3ffc5a1239d1fc68be83108fcf0aec8b546c785761b1a3efc2bb184106060c088188fbb15444f447a98d4a1ea238cc4630e311afe15d86be8f9b489c90e45d5880217523e0c2b923d51e6e3528b848edf1abc90042c7856e0b1a30ec6a70c39186e353861a8173039c05c40b781ce02da05dc0e701751a36351868c8d1f1a8c347468b8d461a2a160c2b705810b1615b82c485870adc16146198d4e1862334c6a50cd1011e075804680ff03a403f407b81d201ea03ec0e900f919ae352866a8cdb1a94336430d85720c32185c2b906150c4615c83108b131aa42c4475f8ede1d7a38ac76f0e291e163e6879a8ec31f343c240018ec200023a9c7610ea51be63b086f88e171f0438546f78f821bda36dc7c10db51b5e3e086d68f331ffc3cc47918ffe1e423d8c81d0f611eae40e87aa8f7320cc3dc47b7907a1eda384c7f10e111bc63f886f08fb3203c3f346d9901e1b623e7c8270fbd1b5641386d48f93209440247c7904a1f7226bc7d909ad12de3e784b68f8b1f2425b47c38f8e12da3b5c7c5096d1b163e184b6852b1dac14a40018d8a00028b8c6b105ba1aac2b847bd8d4a122c31784610f790e5e15d839687370aec1cd40d581ca0352652c535194916361bb858c989f1aac6274b978d5a2e5a8a3c6af240d2f163568bc498b303cc62c408581e2021289bc25b24491cde2318736998708248fb4c2398e6308a025c0f3009501260798048809f03cc027404d81e6013205fc0ef017d) (ReplayFast.packedGroup 6 0xd3c20e8557026a18da619cbc90116277c2bf80890cfe1d9c32f8c331d9213bc658c1451bf530ce2bf80890c5e373a4efcbc90ece022c26e82dd0d5e1aac4ef84e909ce30cc29d865f0a7e0224730867f1d92181c1ec8d7698672f24043867f098e277c27384cd0af213a41e882bb0ece022c35886ad18663b2473283b319d21b0c29e8cb098670aec26e82dd0d561abc30481d513be30cc6628cb322e132a604386b10d5a4c1c6164c3382c6131c27384cd0af213a41e885490d5a0ac414f816f195230ca4efcbc90576022c26e82dd0d5e1aac4ef85b51aa619fc753860903aa4c2c7084cb3a2e646824efc76701163a8c27789de8ecf2f240458579196633fc6d88bc90af2022c65980890afe021c32f8d2519fe137416e86ab0d5e1d9c30383d909d2139c7308d77901e3612692ce8909ce3a4a659c57901162f246598767265635dc744857f0a86197c74984ed09de39446f482b70d86463c8e78d249aef15e465984e909ce13ac7288e931bd20adc361918f246635da995c5790fca44fc35782dd0d56137430481d523423832659c7671792022c6598dcf0c5e151c3ec932aa53f1f642a251719c22139c70c4dcf89ba0b7435586af0c0e36ee1ec8c869967136c1928321083a0aec26e82dd0d561abc3b3860707b2490a3b3cbc9011615e43168cb319fe4c0c15d867f0d5a133426382b1054e1d9c764865f1b6e13a42758e6507a20ecc0a88bf09b6f3a9c2bf929f0a851d9e35786ad099a131c27684ef1bf645940d8876699ff022429c808699671ac43578cff0cfe021c32f8db109d2139c2758e611bf20adc361918f22fe03e465982c29b6302242bf86af0d5a354c74484ed09de0aec72a8ded0d86463c8bf80fd058e364e0d883ad029933fe74a82bb19fd354e04480870afe354a67fc6c325da1f8c753854709ce197c7644bc9811615e426e84db0d5a1aac5e486510642364c1928ecf1b6237fc6a18cfe9b27137416e86ab0d5e181c1ec86ad09b62f2432885791d2e022c19083251b26350c6db82bb09d236ea6dbc6ab0d5a137426d8bc90ca215e404582dd0d5e181c1ec8321064a364c6a18e97057636dc2738dbba5da3aaa6dbce6d1d2e0aec76583b3229d364e35586ad09ba136c3288e97057613c42778e6d263a3b2a67fce9705764bb475584e909ce39b467f8eca97932f246c94db19d2e1ac435784cd098e13c427784eb1cda0f447658eab076615fc30a8ce69b2715e426e84db0d5a1aac26384bf08a6194c61d8e0d04260aec8aa8cf1a2b6325e0b1813c97932f2420e8579192e3a5c76782bb2322301c1cd83dd1b612f2620e857909ba0b7435786ab0c0e0f645e48e97190f0aec9214bc98d5e0b7435584dd0c12075430383d9083a136c35686531876325c1098db71b261c1606480990e0a01ba2f9c2bb0d5e1ab433f86b7198a464404386cb0ea6301c2f9839b072e16dc65e83ad1d664a3c0ce408b9b4a15e474682bb09ba1abc35584cd097e2f240458dcb190e0fcc75b8c971d7619fc0438cf12322301c1cb85b71d6613b435a8e5a992f137426d86ad0d5636ea643c4dd0af23a3416e86af0d5618240ea82bb0a92384c35b913f248a04625e4c2dd0d5e1aac1ec83dd0c0e3ada045c5791d1a137426d86ad0d56022c75d86511876384a045c08b05761aac26384bf054e0a7c316842d045a114c11f8c9719fa15348ae45798af2321c26d87db053e0a9c11f8bc90a920ac40b68163027a23cc8a54c8789b61f6c14f82a7047e321a5e6d18f01f915e626d857925fd2f2626d857925fe1f6c1c89171246e0a7c153823f097e037c26d82dd0d621aac2b98da91d8e373c99b80c9179a22b45e4517189b615e497f87db22e14bfe22483208af313742bc8313250b0ba41d55247a50a00f28b8c2dd0d621aac91b857318d52c865998b2100ca288a658d17f058d2f3e3178b3c8af3136c3ed82a7053e20ac11f84db105645c43ed84dd055a0a9c2bc8bcf053e136c41587db190f0ab440d9247141a07b25e7c29f09b645c41588bcf182b05a45dd4bcf89b645c43ed83911cbe3b1c15b933717922f3675786af0d5a13bc2758ebf19623a7a5e4ceaf1bea05143c64bbb990e30522bcc4f109da4cec2bc8bbb03a606b25ddc2a70562054414f823f0d621abc35686ab055a206c0e58bc917a62f345e78bd11776152c97f533b867a0c7a99cc16306194cde7618a0d1d214cd635686ab22aa30dc8ad841d0276084c65e865526594cce8b68e7c971316bc35686ab098e12fc5c4478185ba1abc3558780a66339048c88c07198a1d4c0cd8db103621abc356932f1d9605342ef83ad0b3e0e5c1ee8ecea65f322472051bb89a212fc1b291ba96f714046998b7a9bfb0ab414f8a0d03d1350e15882ad054e0a7c75d81451bf915e62bc81450292350a61bc2b9064e331426b91b122fa04e41888c3718e6397a996ce85064e39b293fc67f1d7d49461798d2ca3771b2461c4bb98d922ee28b3d29f0a8d30de35886ab027230dc18847f18d5a1aac3f84d7b823e04523f8c6510ca6107410987f09adf06f407d4cf7a2ce48cc6bd4caba4a23984654cc191ca20edc6b74b8f8d621abc6558b8f0a0a32a25d2c11f01f246ec08a47e1a2e61f825c4c6530ca208dc228430da4fe0c32405cb89101632f45d34b6f8d621ab45b7850517fd2e2635886af0d5a)) (q (ReplayFast.packedGroup 6 0x87c0458e7909ba1aac26684c7097e18b433f80870a1615e42ed844f174e3a6c27484e707a23acc2db8ce48bb70d4475b808b1cf20ae426e8579195e084c15682a7074e1d9c0d685db03a51d9e1148e308af3107421483ab1d19142e08083511d6e022c73c82b923221cc433f83d90bf236940ef8e1286a3022c73c82b909ba0b7435786ab0c0e182450683d903aa3a341a893091d750d46746808b09ba136c35686ab0ca2194c5c4841d04264694718421f857e37c40458e790572040426e84db05ba1abc35686ab043e13a474d919122aa301c1a8850b1d6e181c50683d91d1a0e6c20e84290ca23aea285c6b50a150d4635786ab175e048c696421f811639e415c810109a213341a884e71d3615e475b91550d6a3aec33f8305043d1ad60458e7909ba136c35686ab0ca2194c20e8213262515e6273808b1cf20ae426e82dd0d5e1aac3038a0d07b23a349488e9b1cb61ad42bc474f96da066a2bcc6b10d5e1aac6738ced173e152c2838cd505b62e3a1a8c2bf1cb61ac435784f31d660be4178808b1cf20ae4361917f0af20b1215fc4f109de0afc72d8eb306a215e61dc8d7e86a313c427784cd098e0f5c1a8450b8cfe3aea1a8c4f109de0afc2758e9b01160d442858e790572396c3578b9f09ae141c3bc82c48a173acc0458e790572396c26e82dd0d5e1aac2854351857e13bc759808b09e213ac74d8e790572396c26e82dd0d5e1aac1a8850b8c2a3adc3038a0d07b24c747464351857e13c472d808b1cf213ac74d82b90d861f1c928850a857f022c27584ef09e204041a88e750afe0afc73a8e7f1c921ac435786ad099a131c67d86151d06283473883d1076633a215fc08b09e2392426884c723ea13bc73f84eb1cea15fc15f82b709ba136c35686ab0a7e197c74286510af21b0c3e3850b05e634822bcc08b09d639d42778e7f09e2137416e86b10d5e1aac30a85b90b6e3a0c303931918b6040c5f642bf856e1ac435782bf198e2e4c2db85090ecd0d46268808b098e47d427584ef09e2040426e84db0d621abc35686ab05720d447518e55064e01443a78ea70cfe3aac328879d1992331c2bc85eb263232fa3cec4dd09b6152c2a687f08e9f137416e86ab0d5e181c1ec84f109d639542778a0d1d124c1440c435189de13c404586b10d5e1ab426384bf0afe0d441938e610f3a33ec30a8399141a1d3c7288e6d089e10a467a479d864e13c42778e610116137426d86ad0d5614fc32f932d0ca2107461b474f8d561ab426d84dd0ca6084c328841d01160b7435786070c1228341ec81d51ca22e2498d43518afe022415c84d10116131c8fa84ef09e2137416e86b10d5e1aac35082bf198e2e4c0fe850919421d3c685879d19760ffc233880f1d921864303882105b632dc24983510d9d203e0fe867f0d124bb412a817925c51e7673083ad0ecf2dac160474f8d621abc66384cd098e18542bc85b707a21b0c506917f058239922bcc6b10d5e331c2db8cba857f1ac435786ad19922e542828ccc82034ccc045c2bf0ece0aec04584dd09b61ab435582b1054e054427884ef020215e4328841d264a397c8b78ebe8203136c0458101264a3aba2bcd3251d8d040626382bf054e0ac40a884f1099a15e427783d1020213ac3b3808b09b64c9438dc6b10d5e1ab472f8ebf1d3e0ecc32f8ce919d614145d042bf8116136c992871b1d861d3c15f84e909da4c3c74f42bf8ece136c992808b179230cc15d86b11cbe203c3ce8bdf17e64644603831f06420b6c20e8bd5057e0e523cec6ad0116136c9928eaf179230cc4078b6f1cbe1d9c18f8321083a0b6c3ce82bb0d5a14e45ec9191057e301c1ca4b6f97ea14e45ed480f89b64c940458e5f0ece2f24192879c8e9f1d9c26d932501162f246198eaf0d621abc3568c0117fa14e4407876709b64c940458eaf05761d3c361918f179230cc35786b117fa1ab4600853917c23a7c27882cb1bea2f5c28380f88e372f24619808b09b64c94757876705761ac435786ad0e3630045fe853917c22dbc27884ed059e37d475f931f17dd2dbe04584db264a3abc38d8767179230cc35786b117fa1ab46008539101f397c3cec80f1b011d3e5e48c3309b64c943b3808b0af21abc26684c709d2139c72f83d11d7e0ecc5f7471b8ece136c992808b179230cc2bc86ad099a131c38d8e9f09d2139c2758e5f07a23afc6fa83b3072e2fc43ce85b917991c6e3b384db264a022c5e48c3305761c6c27884ed1d7e206428082b1055a16dc0958b6e8e371d9c26d93250116397c5f584db264a022c72f8767179230cc60c84ef1bea0aec3a78cb10a121c6a658c4db264a022c72f876709ba0b7435586af0c0e2f246198eaf0d622f5416282db0eea1ddc3ec8c070a8a0e54192841d06351d3e28185050e9e0b1260cce5f05763062619c08b09b64c947578767057605146fa84f109de397c60cd31d1d7d2f2604584db264a1d9c26e82dd0d5e1aac1ec86071d860f746d449df99623ada3b3c57909b6022c9928e90811715e40458bc90ece277c60c865f19663a4a60cc9df0ece022c2bc8c190afe3a242758c329833277c2bc8d251d261d9c04586b10d5a133426381451bd213c41e88e51183233a2692c57913be1d9c0458cb389de30ce0a28de893bf1d9c5e4808b09b60aec4ef857f186645543ec8ce123a615041928321063e) (ReplayFast.packedGroup 6 0x1936720870f09c60b7435786ab141a182474b81d5057619346628ecb0ea64cbc0cd470f96de39045938a0d1d2e0aec3268cc51d961d4c6448e410e1e066a593cb6f1c823aec06993251d8e15fc0448ecf16862c9c2f585ed16f23a5c15d8cc509ae1d4c8d48b7696f3022c16e915696ef1abc35683971b26066a593cb4316de3aec06993251d8e15fc04582dd0d621abc4b784e50b463a5c593933096873b3c153829f16de08ec75d80d3264a3b1c2bf808b05ba1ac43578ecb0c2a25bc64c915509ca206c67085b310560d3c5a14b6f9d76034c9928ec701160b7427285a50b5616c47658ecf1d2e185415d8b6ba2aa33845dc8b4382c64862567c2b722d529be24b82792455204613c868e901f3a441ee8ec28af3152c2bc40698dea01a23f8c64f01451f4e5678b43011a31f23cec44b01491e265398af701222bca3b8c39d08a10c3601a803306191d9e2bf8e9080a333fc028421f8d621ab410f8bdd17f214e45fb421f827e1ac43569151043d1b262bf8ca68d7f048408a464d81160b7435786ad0b3e1afa088c3ad022235641db8d3a8bb708b409e40d3a2da034a2b9cae71702018c51b453783ae066a297ceb70292356a20fc6150afe25ba069ce0905620a9c14f816702be034c742841f0476389c11488f316f1107e0698e851c12057c158829f02ce39e404582dd0d621aac26884bf083e15cc73e83651952197c73f850b8b4a139220fc0d31c12057c158829f02ce1ac435582ad09c614dc2bb841f1ce2283428581190e56456c8e0821303da06ba285ca0d1d06077c6cd441f9d0a022c16e86b10d5e131c25f82bb0722113c20f917503aa1e047418c4b05b6149473a8c1f238d107e35886ad011231143178c3c81a7382435686ab0c9a034c11b85af2492195432981d5089614c4738930d1cf9034e20f8e271c12057c158829f02ce134425f82ad0a6239f41b281e501a5107e7138e0902be0ac414f816705ba1ac435584d1097e0ab42b98e7d06ca034c0ea81e70faa084c53740d385ba1abc35580d3243e3a0a069c6b103b22044069854b1819100e64a808d15b50e6611487d48117136c35886ab05ba022c185d2370ae5087e35886ad18c903460a4830c8117022c10f84eb01a10afe8c780fa843f34cc0454101828a3aca045c21f0bb60c2c29e81010afe0afc04582b9064e0e646f68e5509da33dc751439989d21d9a045c21f0bb60c2c29e81010afe0afc0458de51cea13a42738e491cfe0adc6628725246635ca185c1010732176c10f857f01161ac435786ad09a2131c1858e7509d20be41a28e4905e22514926430b8732142c04586ad09a212fc18587d30116134426382cb06890c2e1cc80870202176c2a686af0d5a0c2c3648c4686171ac435782f9073204042ed821f0afe0afc04586ad09a2131c1858ca3068a0b3c2768771195a14bc2dd8c568617040410f85db0afe341415c8399010e1604285808b0d42100c3f8817d22aa1e743c48eab06161a0c20f87c48fe31ab426884c7097e0bd415e83450fa70d9465c45db89a2022c25f86ad0d620e64285836519b90e66285821f057e040404584dd0d621abc26884c70fa60d142ed839909e60be45b5808916de203c6638cb705b632fc2f58ec90cbe1fc47674b6f85ba1ac435786ab099a131c3038a0d05b60f4466d8cb719a60c9c2db8e6096d714ec29c84d10116131c5b543998202087c1cc850b0bb614ec29c84d10116131c3e98b6b868a01442bcc54d06190e661cc86ab0d5a137426d8651083a176c3e9850b043e15e4407c53f0ecf0ae404593348af30ae43b343998112139c2ed82b909a2022c26387d3068a142c10f81010d621abc40793010af20ae4045867f0c5e0e643b3480f8112139c15c84d10116131c1a286b1097e2834227880f1caa3aac193862f1981203e263808b097e283422784dd05ba1aac3578607011213441a286b1101e18bc2bcce6d265a15e2407c6b119ae0b6c5d145db8fa6176c273808b1cea142c26884bf101e0d945bd480f89a2133418245db81160afc6f287d31c920adc10f86b10d5e13cc73f84d705f21de417885db0a7e0b0a3e9c21f0116040427484ed0fa639d473f865f1d0a203c74186152375203e35586ad09b6137432982130ca2107404582dd0d5e181c3048a0d07b207547388b89234a389a3e9c7d3011213b4080880f16d61fc47654b6b8cfe18bc7648a0d1b9e3a4a407c101057e087c28584e90fa6022c35884d1097e197c3f88dff1a360d945cc47f18d561ab426d84dd0ca6084c328841d05724c4c8aa47d389da13a4285821f0116040426e84db0d5a1aac2bf85391cea3a8c15c865f1d56194420e87678fa60c2a285c10106aa142a35ad20b0f85142e0808c73069e142c3648ca88a17022c15f8de5069e087c08086b10d5e142c27484ed1cea39fc2bf86b5059a34840918b9d17511ad63648b768a17087c080808b09a2131c1a2850b0a963342285c08b057e3794724821f0d621abc2858e7f09e60be417889af0a7e176e15b8cc50d861c948bf80fd0b7a0b12285c08b1c920adc26884c7068a087c35886af09ce39d4285853f0af32e4c66385092499142e0458e49057e379404584e71cea0adc6628725239e34821a8c6b10d5a021c2a58bfe82e305c4667421f8202087c75d808b1cf20ae435a9154843f040415f83511d6e)))) (q (q (q (ReplayFast.packedGroup 6 0x144069808b05ba139418c80c101fa026c8cc9245042618c464140fd81a60c6418a808b05760adc7468e5b07560b6c16a409b80a2452c8e08e1280a30304069808b05ba1abc35681010222139429980510136197c75f85df1bc206c45938df5037e03f204dc10101160b7427282b1054e03fc0a88b2701360c940d9409b81a614cc3568be3098e0a9c04d89dd005a355c00a80c5153903fe028810101a6022c16e811109ca03fc0ae813f036a0c74069808b05ba1394299878d05764a1474841b585620a9c08081110116034c16e84e50a66014407f815d02aa04fc6f08ebf064a0cf42a38e5f0fd21de416383ad07660ea4748415d81a614cc6f08ebf0116057419281b318f20cf40868e5f036236041dc85c5058e1de440341b38d5a23ac8b3415d9bc23afc04586ad02ba355c63c8be302760cb439c8e5f0f920b6408683ad036217120aec4d10562013c01640ff8202034c04582dd022213942998de100a2030420e83170c6e20b441791d3235246c407f87a3013e11240ae813b005e31e20aece9101a6022c15882a702aa47141d691bd195503fe356892d22a9014608080d301160b7408884e50a66030435886af099a131c15882a7042631ac0d6805102ba05440aa80ff1bc2149c74f880b08923a441ea91bd0e35057610980d301160b74272853318d6030465e86ad02ba04d48cc8c3f062e2eda0aec087035a034c04582dd09ca14cc06086ad099a131c63b84491d2205746f08ebf07aa36041db8bf082bb06c4069808b05ba139429982ad054e37d40e9808b0d5e1ab42ee83ad01fa46e48e24051997a034c29986ab05620a9c32f86311d7e02240288de10d91044604582dd09ca030408082a7053e08ec069808b0d621abc35685331c6a08a40ae865f1d7e177c0d8811112524612088c10101a614cc060815d0cbe3afc71a8229054e0a7c11d81110d5614e40d98bd3178e18bc18b8bca83671abc04586ad0bbe06c408080d30a66030411482dd0d620ac4153815101fe149c74f880b033a0c5c5b689232321057608080d30a66030471a8229054e0a7c11d81110d5a0ac44968bd102a2338c35680c104522f443578c9d125a1ac464d808701a614cc684808b0d421074245821f1902117c1b9815d1016161c66280ff2362177c62a81371d7e06cc0da82770c2e1db20aec6ad0d62326c04380d30a66342404582dd0d5e3a7c29380ff2332385c2ef8c551836057475f81b3036a09dc8ec421f8d5a24b419291668223034c08885331c6a08a410f86ad01a614cc8cc87451835087e06986b10a7614fc0448c7f0c5e0c5c67e411181160b74272410181160b7427280c1020232f4088865f0c5e022429d80d300a20c5402885490182034c04582dd0d621abc15882a7053e05a45d98bbb02a2055411d833d1bc239846a98e19056e149c0b092ae822303040808cbd0a92034c35682b1053e058c0b486c7120a0c545db813f227904062a480d301160b7435886af0d5a1aac158829f0222139440d83510c0e18241ec81d502d204046f0821f0d8e0c6461f854d19e91b1e6118ca8843f030432f8e1902c204643638a0c82031524158829f02220d440b486af05ba1aac30481d50c0e0f64060808b09ca206c1538151043e2ecc0a28ddd02c20464654865f0c621b1c08043518182044404582dd09ca206c33f86af0d5a0ac41538b6b1bf605444ef821f17ce0d4432f86311d9204dc2ef873903622f321a8c6ad06a22fa25b5c0c1103619fc2a480d30d621ab4158829f1bc23b2432f8b6b19ea0c64611816919512dae2a480d30d5a0ac414f854d0a9605a46168319187d206e2a480d30d560ac414f8051062a0c5c66c8c7302d23102364c1510a762daa088c0c10d92197c043867f054e0a7c11d80d305ba1abc35686ab16de08a440d8e3d0c0e18241ec81110afe15347168b77057625ac2248e2896ef022c35882dd0d5e149c08d80c10452075466291730226380a088c0c10cbe034c04582dd0d621ab467e89710892455426b84e51c521f648d48317262e150c1ca8e2502920eb48de811096df197c356892d19e52dae18b8bfa8d930a9c14f823b01161abc3568b6b16de17742ef83ad036203045bc86c904521da45bb46c99c7a389436487591c592de6060808b05ba1ac435782b716ee135c11487791c7a1b2433f8e2d19fe4a0429247698d560aec15b892f0cfe1da25bbc0c1195e331471e875303392dbe153829f047603043558ec9249e19fc4978cae941b28347494b6b8d5e0b748cd4b43853e0ab40f2470f97360222080c08b05ba139415382b102a21abc356821f0e1e2c9c5dd81a10bbe04046fc4b2781a614cc8ac470f81a6022c16e84e50a661abc3568bb31d223afc2ee85df073a06845e5421f81a60c5418c821e8c9b034c29993248183034c04582dd0d621abc356864d1d5614943ac82f11cda0adc66284d722e61de416283ad0e1e3b2c2ee84e3264a0304763470f8eb239b41dc8d8a8c9b3aec069870f09c614cc763857f164e19345a18ecb0c2a3b3c50687811d2e38840ea930c9687022c35886af0d5a0ac41538de10bbe37fc6a181510362239c8b2464d964e3aec069870f0a663b1c2bf808909c6022c35886af0d5a39043268ecf0c2a17b476585df0362489c15d891b1bfa3a5a593cebb01a61c3c2998ec70afe1ac4357896f16d5) (ReplayFast.packedGroup 6 0x1f6c04485a11d263a340438ca502261adc3f68e9501823a2430a864d1d222ee489c92188227034c02885350fb6021c6528e950112168474980c11d12185435886af12de19341a840c181a6014429a87db01820adc3ac8e5081831abc35882dd0116149c08d80d300a214d43ed8087194a3a5435b913f1c1a332c08b4089810e034c02885350d5a1aac153829f0ca2194c2268238810f034c028853501160b748f4405180a2138c35886ab05ba0c2c02880c1026e0aec0b8859f0b4a021c7618e350452467470b408782c601440b8859f026e0aec8aa8cc522b61d4c04381811d6d021e0898087011214ec09c4181854e0a7c02881710b4a08ec089813701821abc3558e31045217cc0cf85ef193d05c60898087026e0aec060805109c6034c153829f03460604109823b0b56069432f8eb7248a32bc0b8841d069e0c8a0d2c0d3053e0a9c0c08051047616ac10980c10226021c0d181370576138c7648caf22aa10746709321064506060608113010e068c044813705760604759853b24f106060608113010e068c0c0805105620a7c32f82291c6216ac75b81a502d2030408980870346197c09b83910576014427180d301160b7435886af0d5613342638c490b6e18540b88c351d360d3c1e8852505920c7a0d2c113010e030432f924483471344757418182261aac158829f030205a470c81611839060635786ab0226327c04381370722133426385b707aa3232089c1370182014435786ad054e0a7c089859f0b5608ec0d18e311d6608a40c081a30182014408985ab1c6208a409b859f1d660a9c14f823b0d5e0ab431791b518ea073462941a3826e0aec8d5813700a2044c2d5859f0182068c32f8e390c5e18c415d86af0d560e6c1ec8cdf0c15068e0d283d90346030465e8c87026d069608986ab0d5e182c02885ab1685068e0d282a7053e014408985ab03450696153829f00a2044c2d5823b0b3e04dc06086af0d5a3abc75f8e350cbe08a40c0cc9d05761abc3559153198a07543a9860b033a0f642dd8818822704dc060805109c6034c04582dd0d621abc0898ec30302069c2d286c7034a185420e8e9f0c2e14920d3c1131d8606042f681a7026e0aec0609153043d06060d3811300a21abc35682a7053e06d475f85a50476060464e41b582263abc09b82bb0182197c36187c9236e16fa0d3c0c102263b0c09b8cbd0c62069409b83910d5e1ab40d38cef101e36a20d3c4cd097e0fca0d2c2bb0bd6490a0c0c1131d5e04dc02880c10c5e197c0c085a51d7d044e060867f0226058470e4113826e03040d282a7053e014433f81131d92169411d82bb1d6e087c11481a7056206d20d3c53b0a9a44f20d2c0c100a219fc0898ec90b4a087c11482a7053e068e11d86b10d5a0ac413b4113818219fc75b813705761ac435682b1053e197c0d282130226068c0d38bff026a06d60b4870e834f3adc04582dd0d621abc15882a7027e05449358db68347014409b83910b6a16cc75b80c10cbe133426392170d91044e06081a50436084c0288137072216d42d9867f1d6e1a1434182bb01160b7435886af0a9a16042c186b90d6e1b0c293913f0f92046c0d181a703aa044c70e41a380a20e442da85b31d6e030432f80d31a1a022c35686a105620a9c0d881a30b8a17041d683ff233e0ec43b691bd03ea05542978bc2834b014409b83910b6a16cc060867f1d6e197c35886ad05620a7c0da81a504ed06d609b80c10cfe0e4402882bb1d6e197c2da85b3036a079c35786ad05620a7c364854d02d2301461885bb188d1b2635886af0d5a33ec62f85bb19d1079e04586b105ba1abc29285b51d6e0e4415d805109c6030406984cd098e0f441648321083a33ca0dac0c10cfe3adc028808b0d621ab435c8db7193604fc4ef81a5021904de02880c1026e06d42d185a90d8e079c757867f1d6d1b1e93f8ec883cf04dc02881b50b5203042d8821f0452197c0f346b98afe4c0210fc21f1c69079e153829f00a206d42d8823b0b5204dc35886ad05620ab464d816903ce306c631854d19f106d609b80c100a21ac435682b1054e0a7c7468e91036a167c2d58e93047638a432f822904ef326c2a6816d183504de02880c1010e04dc2cf85a91d26197c7464137810e022406080510d560a9c14f82770d723a3429d865f1d26169411d8e29045224bc66291b1227604da35cc0510b621ae4153829f00a216c411d85a301161ac416e86af0a4a021c27180c101a6197c9278ec91d7e1da46e9861785be0c8a13bc051018209dc30b8e9b1d3e3a242d18d528c2f0a9c14f823b0112014406086af0d560d442d186171c623acc75b82290c2a327a30bc087011215fc268c65f1d7d0d463b38e8c84ef014406085b10b4a3a346a98e90843f19fc71e41b5a6063a420d9c40316b9060615d8ec30f4a38d20aecc5d14b201545584111811e2b2207fc1bb1afd0146069808b05ba014404dc53309c90146028924501fe026c0288eaf0182341c35586a105620a7c08882130446086c0d781d502d2384c61c870f0d8e18c44838c2f06da06048d7411181fe014409e873b227e384c6d2811903aa077c3c08eb68203494c09b40ff8136014475780c105620a9c14f8e31047608a460a40fd983630743178c168137034c04582dd09ca0c6402880c10d5a03f48cc9245187e241465e809a81fb)) (q (ReplayFast.packedGroup 6 0x186432f8588836718b4260829d01fa1a6c2f4869d09920a9433c8501045a06ca5f3c08d08de2d725f1c0ed01de03c4514808d14311a4635381ff080e1ad430d41b38a9203cc07680e301de03c459a89f5192a2b0c5318c930d4a11bc0ff84070c36207c41085e713be32442b08c85092a0dbc36740fd89920a94316867901e603b407784d30ffa06cc5f18b3513ea2f9c348817b030605dc63b8c9101fa4b242b2803519091a460778ac309920a943168679192a11bc12b80ed166a125c13c80f114c603cc4fa86a301c6134c1578be9052a1fbc42386910bd22fac648922117da324c28e8c7b06f210143b64bed81de2b0c26482a50c5a19e464a846f01da2cd424b80f114c603cc4fa86a301c617ac2038c8f0d9e0de41b78c7b05b632125f5c0e30fde200c0788a6301e627d426782ab06f6277c3b68501080e18a46494be981da2cd424b827901e2298c07989f50d46133c15580e303f607cc0ff81f7170e31846498c510a3e32441bd8be90c522eec2f485ff19161a4464783f710792fa628085230b1631ec40084050d9d147e26982af0a3e48825f3c4c9054a18b433c80ed01de1ff40d98be309a60abc2a485991922153407e82af053a05a20d9c0ed01de18d431881b297c703b4077862f0223044459d4be1854a0abc0a84bdf9b7e34fc1958dc88ba317443154bdd82c236825edc33d26760c8407f82d497b308040f64bd7851615b40b74a27944e3dda5eacf931f352f4e15d82b71e1d2f460a180f8979b0aec15b90d29793082c20a91e487ff0ffc2db861897871a6c13b869e977708342e9862a879f0f341e780c0977306140a74bb7a48e04f25d9c32106fa0c8a5d7c47306912eb63e7871c974f0ae41aa8dc08eef1ddc6038b98974712ac34d46b988e61e0c1c286b89743071c2d285e4973f20ac2248b9d89c60eaa296c4e309b6177410685e4876314d4959408b84f60434045852c834b0df42d681a50b5a4a5c1d883a897370f0c9024b99876a47125cbc53306452e56378872097270adc8a74b8f89ee497a5c4cce124312dfe27c82ff09d214a25bdc4d309920d145abc0f301de00aa5aac69324812d1e0e3852c94d303b40788c6d16aa01845344a6b81da03c46388b5700c229aa512c0ed01e228940328b4696f303b407782a5053a13425bbc4cf09920f541684b6f854a0abc0a88b6b81e603bc0144b439a2604746c74b27a3060c3a568c0b701aa1c5c3864ab18dfa1d92545c2b722d11dc623884990ee1299e216839a944f03247c341579c0e077c6cc415382a60a8c0ab4a0d85520a8410081550209277e0c1837b0b15248e1018187026120b60ff8618903712ac07040d98b62206c06c81ae903716c414284d701be127c1d54819867a32d2407c4b9098a0d92405c2870946181434f480784c62e5a358c2db0d620b5423c87828fdb103431247e1831e04223edc38d009d1f2e1c392f68f4b0e042ca47a389e2042a3c0c28d0956037a3b7c4750cf11da627789468ecf1274325869a8eb3105c20987828e8b0a2c2e4471b8caa196c2d0867a8e1f0a1c34d46c98ae215ec363c18b24411ae624c80c1081610243c146b1822612843c18409018114be24c852e8d5f4c4433546ad89fa15d2062c48101891aae23e80c48d43043410481088d0b0bcc16146838716166a326c47901810986084826102150d2e1be8364868f0d2c26283468c2f1824308840d0c5517ce253869c8b93129c97e400f80e2003a2e0c41925e916fe29181328b07126c25083aa8abb111c94b452f881604da289c3550621027e12e809f2459144619d82fd0181022e101808a89af0a1425280e08117063412d808a89ab36d40578d6689a308ec05144cd81e603b40788a67131600d451344c78b620e9a25fc38b0b2910fe25280da876310241a8c4a101810c2e27d86930c0d0b762d781ac814309fc24f80a101bd0ad615c8dc08353071c0d442b18a6a0c82156c5ff24a90a9e2068628853f10241ce83f284ef14c427a9286848708443b741f983f216e430c424184ce19e210fc1210a221f8408b421b8aba16620fad2210b3219e4289853103cf4a1c33d401f8292007c8d1813883a328d45bf80551515073e2e4826309ca14c433c41b5888e0c820d3c5a723c506962398479075100be017802b031e013a0d1c533067e0c7a028c05124cd02f602880bc8303014495a417180a210fa09bc0511759044e0288ad081ff014490a40d380a2488a060c05109a9022e02882b48113090414b8242810f074415081ce80a3014404485a1010e022c71c80d30a6a3294764864d1d7e1ab43558e19187605840ec8c290ca9022e04580871685022e04581370182185407f864d01a6014429a8087194a1ac435792371886044c60740c181820aec04380ff01a6014429a8ca50d6e1fb43268ec324320d3c70e8c3b064504de3268744822715fc67c408b8c9a1d1406082bb01a6014429a8087194a022c16e86b10d5e044c70e8ea7255e149a089c0d300a214d40438ca501820aec8c88b6d09ae46a4356923718960f640898e2d1c221f2c1cb92cf0b7a3042089c0c105761adc89f808b05ba1ac435785270eb2046c98e80871c4a4b4470240ff822603040438e3100a202242d08eb3057646445b680ff0339044e0438e3100a2034c35686ab0426089c32a844d1b95030606980510a6a) (ReplayFast.packedGroup 6 0x1d9437e8be300a602ec03f429180aa11b492683c0849303f4125808d008a03b407782a5055e2f9c5ae879b0cd616e429d8b1918d21e2210cc4d3055e148491041f9800a0de403f81f5815e011a0e0c0ed0d521a9c5ac851f16b502ee07680fd011a03cc4e08be3054a134c26482af000a2cfc05d86a90d4a2d640fa8b5c817703f4076808d11722f8c07989c100021dec0028b3f00a6092c02284cf01c603bc26984c9052a1c4c23687d301762d4416082c91cd20c141a2851b0a2a14d427292870b5a0f4205dc46d08d22adc61080ba81fb2f8c15580f301da038c07782a509920abc54089a704de03f456d867b0b6a07e42e785cd15562b5412381f700ae100468082171522147c56b81830eca1bf43ab807f0382001407a85bf1599085e001817f156201fa0fcc4c9054a03bc07e8adb0cf616d40768a8104de03cc4d38be309a60abc56c81ff080e07e49108ad703060dec10c82910492091c10b8a9b15560a4c54880030a0a1874715881f038e1b340ac8011008d0a4e15282af18d10a4607780f3134e060c20381ff0d4e16d407187ef104620b414e85e901de03cc4d380ed150200cc55385c9006a2b4a10cc0ef01e6269c15784d301fa2b6c5f18ad903fe101c0fc922115ae060c35384c9054a19e433d85a10b6a03b4540826f008a038c32d87fd0a6a125c10c87ef108e208c347861d0afe152c15a8e7683f303bc56c86a709920a9433c867b0b4216d40768a8104de03cc4d380e309a60abc280827709ce18742cc882315ae060c3f78249048e2a6c555817b0cb6137c634852682f7130414e863b13e22f0a07ec0ed01de2a0413780f3134e2f8c269865d049a03f456c81ff080e07e432a82910a020a4c0bd817703062a6c5538ad70ac64b22149c65d0caa101c0ff86a501de130415580e3054a0a743f788230c3618742f485b50b721a7c55585310bc21962148c65d03fe101c0fc86550d4a03bc07989a70982038c26982af053a488456b818306f61fbc41182910c3647642f485490d3d0a4641c80ef055e134c9108ad70cba195402280ed0992140c56682910cd219b430a85b708d63ad456a87d30b4e0b248ff8658852303bc15784d324422b5c2818acd104603cc4d3837b080e1a940768a8101c614e43e98291019e12da148c407098203bc26984c9053a1994233882d15aa17a4164869f068a0d7c5cb41f98d4a03bc07989a701da2a0402284c101c6134c157829d1d7207e434d87fd092e0a44280922115ae060c2bf9208852303b40778a81092e1a9407989a701c60a4456b818306f61fbc3b688230cca1872148c0ed01de2a0424b86a501e6269c07184d3055e16642a4868f10822114423920b0fde18740bb8665154e1b3c2b2836f15a507e635280ef01e6269c02280ed01c6134c2f481f90a02186c40b882310761fbc0bd817703062a6c5538ad72592158c2a4868b0ff907e62f480451d721a9407780f3134e133c07680e309a6132415792211d522b5c2bf81830a06141429c853b0fde2b3454887d31536211c411868b0c320ffc0fc87fd0b6a2b545558cc305920f4410ec5ab03c306bc3028b8a81fb0934352865d01da03bc540826f01e6269c5f18045099e0aac07184d3055e03f432a87fd1d72078491086290c563aa456b85e90b6a15fc0c1868b107e211c92e87ef0cd607dc2338aab0ba62b520f0c04501de03cc4d38d37000a000c5668523152106ce0018d3681fb197426784c105560a7407e869f0d36189c29885a10cb103f612686a501da03bc540826f01e6269c5f1804501c6134c15785e90bfa2ad403081f31b5e1a4c2cc8ad70306089c3b1873d03c10116260829d0c5a03f434d81b30bfa17ec022822d01da03c426482a50c5a19e407980e301de134c1578b3513ea32545618a63191e3184352846f04ae019c1fd849103e609cc6d1865f1b56187c9108c9103060dec3b640458c5a130414e869b0bd21a7426482a50cf203b407180f1084610b4213821d044a04443528045011e0a445908b3307f601f63e187b107c5011635280ed01e6038c0778a79133e2acc560806103e609cc1fd83e31b461ed43d786630e061d8c362804500f9087607680ef052506ce07e84c9054a18b433c80ed01de06cc10e8293812602443198a86843b18b4260829d0d3617a434e80f301de162410e82930522023c4cf837b06de2b142b08abc8527089420381ff09920a94316867902221a94213842301e6038c07784d3055e1a4436785011042488430c86610eda0a4c047899f03062b12149c0f301da26ec0c18b36843b1324152862d0cf2044411284c1053a1a742a4869b0bd20a4c10e458981da03bc59c808f158d044607680ef02210a4e07980ef0522023c13a899f15420dec2b18ac4852303cc07689bb06f60dbc59b85611661089607680ef01e2285c0478a22843b0a441478293084e108c07680e301de134c15784070d221b3c28088211002488430c865f0b122cdc0478ac4836718b4260829d01fa1a742a4869b0bd21324152867901e603b407184d3055e03c40d9922117d6087459a89f5192a298c6498c910d4a095c0ff840703060dec40180cd0fdd087607980ed01c608741128be3011a2d6c5ae89c117d22d625f5c0f301c603bc0788ac315b62b644d38a1915ae08741128be98d4a07fc203818306f61fbc401c8231006))) (q (q (ReplayFast.packedGroup 6 0x101c448804501c61b3c4228cc5019646c42a6813c824b038c739861d08421ad2088c61301e603bc4cf8ac506f6038c26984c90a02149430e88210d9e03f622f845d157645ec55f40bb817603cc0778047011e267c03f8ac506f6060c076807b0ffa1a8c066848d044a011407181110caa118475c8ec50afe3aa407e858903fe101c3b686cf0cce208430e40fd81e603bc4cf8d37000a000c55c8523151d02ee07980ef008e023c4cf807f158a0dec0c180ed00f61ff435180cd091a089402284cf0556038c15284c90a921a3c42188450bce162c28080cf0cf2044423086cf080e162405d862a819f0a9426485310e3502ee2da883f24ba211407180ef08c219ac367825108022aa42e98abe80ff03b4077807b0ffa1a8c06680f3008e023c4cf848d044a011426982af0b3248842a48501016a1a3c08886551082211442384611d72482c03f85890a3e06cc547407f81e603bc4cf80e303fe101c30e86cf0cce0dbc3f78abd02ee1594550407b81e603bc023808f133e01ec562821b00662a8203dc047011e03bc03d8aa101e600cc4cf407b819a011c04784c101de0abc14e807f0d3e1a742f480bb0b12033c2308ac90c762f5c03d40cf808e089420381ff01e603bc047899f06f6060c35480cd091a038c15284c9055e1a443b686cf0a0a208454786190b6a19ec0888a9704a231a455440bb89820a7434f80f301de023c4cf837b03061aa424682250556038c15284c9055e08840e08ab3158201840f98da307f6369c2bf8d9f0c3e19ec6d592c3022101fe07980ef011e267c2b78035157901ee07782a50992118422e8ac9157e171c33d404781da03bc03f8b3500f63244023827904ea1ff410d8c16808f03bc03f8ac301da2cd426982af00f632442cc9221016a100c12b846f0a9203c453180471926101c0ff80bb01e627d402280e3019e1ff424b868f108a211c36787ef06de05dc6428565182d033e26982af0b3203cc4fa80ed166a038c10d8561182e32140bb849506de1db2065c497102102d615284c9016719e4058c2770cf501ee078807f14c6011c649840703fe02ec0778ac301e627d40768b3501c60a94157818306f602cc03d824f04a602c405a8c5117961d540018c69170d02ce07680cd166901ee067837b03061db414a80b30b96032403d4047817601fc0788a6301de2b0c07989f501da2cd402284cf0556038c15284c903ea011c0fd81f303ee2e1c6308c510a3e088464887fd06f6125c065867b0c4e090c20185e918f611bc2028a6e819703c453180ef158603b459a80e30b6a174c2e78c8b080611a420086ae817701fc0768b35008a03bc15284d309920abc35486a30d4a343c64887fd080618ec2cc92210abe079a023c07f03f207d405d80f114c603bc56180f313ea03b459a8045099e0aac07182a509920abc14a921b0eca1ba42e5817f24ba1ccc63d80cb170e000c2ea8c8b01fa19ec31584030a021474237879b024a324407a837b0a76011c5e5801102b1032e03f81f903ea02ec07989f5008a147c065837b192107e60768b3501de09e413987fd044231820fac0ef00fe2b0c0768b35054a1324127825718a20a4c20140cb81e2298c0778ac301e627d40768b35099e038c14a921b0b9649740bf8c7b048603f46458469080201543b680cb00f505fe2e586e9080a07e207ec5b50b9a100c237866a817703cc4fa817f03062e1c28f8c9080ff011407980ed01c603bc5f180fd011a092c4e0807f095e12d4259840107f610142038b5116a62cfc5ad80bb03821ff40fa82170fde05fc0c18aeb04322d6210bc4cf01da07ec0fb8aeb1632174c12141f5899e0aac076884710721a342f486270b6a173414841c1899e1304155829d0bf618a45e18626817703b4077826b04e22c9411087fc80ff03b407e808d01e627041258be3008a0aac07180ef054a02ec575800302fe07ec0e087fd04922d64354837b03ea09ac592822116b6141403f8755008e014c3728b1924161ccc30e8a6d0b6a19ba03fc1fb02fe000c07680ef054a0abc0088013015e1e2403f81590dfe03d439a8a6c83eb07ec0bf8003052a085c37481f4849303cc07689c109a60abc2cc85610436319c5a441c197c607ec07980ed011a27040bf80030496038c26982af0d4609c410b87ef052a02bc42386e9008e12c41bd868f16b215242cc40bb81da03f404680f313822f8c02280e301de0a9426481c101760a3c0f981ff03ee2c945ad8b190a3e2d641bd82210ffa09242f485ff16a6123c34688450d9e2f9c149c5cf0cf5092607680ef011a08843fe80f313820dec12584cf0556038c5c8862924aa2f9c5ae86550a0216d4766866b106a20dc2f386cf0d0e277a110c4cf09820aac14e85fd0c522f0c92a40bb844202ea10dc4d3055e158c2cc40bb81fa02340e080f301da270402280e301de0a9426984c9055e02ec0bb8183160a2d6410d8599043215242b28563167e2d243fe871b06f2124c33c868f17ce20f205dc0fd011a070407980ed1382092c5f18045099e038c3f78765052a20e437e86e903f22cfc05d8b1904922d6c12185b50b9e2f9c148c66b16b9092607e808d01da02ec58c8be301e6270407181c104961d9437e82950dd207e459f821916b21c4c3f787ad107222e415284c9049219ec2da85d916a211a414840bb81c603f404681c10496) (ReplayFast.packedGroup 6 0xa9433d8dc91b9a15fc0bd8dc681fb03b407780a7008a45b46df404781fa032c058809301da03bc05380451b92130414e80471b9a1a7c2d386590a6a36fc08881250a7204d61aa9338824b130407684d306aa0d945a7411181da0abc14e853b026a05b45854047808e03f412580cb0cfa02c404980ed01de029c0228dc91a06133c15580e3054a0abc14e80f10a921a4c2988dd50cb2138426e85af0b5a16846e286271ba20aec0888dc70c2a161c2c28b5b145a118c35b86cb0bea4ca413581f3090e0fec3b641119ba2092c2be80f301da03c42808525024a04445ad8a2d163a2714231805313be1c4405b412585560a940e6411181e603b4078811116ba271c5178b1f13be014c40087130e6d044626780ed099214e42dc85b7162247f458a40fd822202c407e853106be0c8a088c0b1019603f40768b3501de029c0228dc9054a13246df81110cf605dc0928b2e82ef14c40768309064e2cc46de856b1061049629884d309920d1427e88308223011407680ef014e36fc05880fd0a62032c349809301e626ec1bd8047166a118c0788a231b92340c26782ab01c60a9426984c9055e0a7459d865904ae14e42d685a1165e37143138349084a2ce400884070e0103f607680cb0162024c07780a7008a3724260829d1b9a1a7c2bf8dc700fe14d431d8dbf167614e429d83550f8101fe2d382a5099201fa065c0ed01de029c02280930162033c6e682a509921c6c29a82af053a032c0b680ed02c62c32065cdbf1b9237342a6854b256d02c602280ed01de029c260829d1bae02c4065869d01fa18cc3188b5e81fb2f3c59a40cb81da03bc05380451bae3724058865f1ba2024c29d84c1054a0abc14e80fd02222cd45798aff0c5e032c59e4111898203b415282af053a18cc3188af7160a2d7c065c69b0ada15a406540fd81da03bc05380451bae3724058865f1ba2024c29d84c101e60a94157829d022218cc31889c115ee2d7c01b869b01fa2d22088c0ed01de029c0228dd71b9202c432f8dd1012614ec26080f3054a0abc14e8b3513762bcc3178037167a2cc434d80fd8ad6159c065c59f09ca13bc0a840b181da03bc05380451b92375c26482a50cf2024c0238d0316ba2cec231863504962da4058822301da03cc4e38183117e038c14a87130172004c00a9166816303c40768a2f03e607fc595822116cd024e02280ed01de029c07982a509a6132415780930cf2375c058859901962d7459d89c70c6a2da410d812502ed032e15784d301da132415280930cf2011407780a71bae02c491085991b92130414e865f1ba203f459a862f01962cf207ec4c101da0a74319863116be032e34d855b13e102c659b8b590c662d8a049c0b10126011c02280ed01de029c15284c901e203f4065817714562d2c5b1856b022219ea0bbc0ed09a60abc9108561016a2d3a065c5310d2603b407780a7099e0aac152865d0cb216bc2d086271ba2032c2b08b4d0b72073458940fd8162024c023804501da03bc05384c109a60abc14e85990d3e2d2c2d380fd0cba196429a836481fb37246e680ed01e6134c1578599138619f407785530fd61f8c2a08543064a005409f80311a7d02c604980ed09820a9426984c9055e033c38d85990a6a0d945a54093808e011407680ef014e134c157829d012602c406785991b9a2d942a8816d160d02c607980ed09a60abc07e85992442086c05889c7024b00dc58540b1854a132405840fd81e603b44e18b630c7603f401b8b0681fb132415280ed16c619ec07989c316b203c4515867d1b92056c07e8dcd0ada044605d8b1b00a6358207ec34f01e603bc2aa87eb0fc615042a18325002a0c2409f831b00623d02049c04501da03bc05384c1053a197432a80931b9a1a7c2d386590a6a0d546df40938cba195426782ab0d2614c432c85af0b42189c07680ef014e01146e882ab01da0a9404980cb04362c242dc81cd15f5032e15580ed054a2d842dc81cd1635024e15580f301da0a9401b89c50b7207344db4047808a03b407780a701e6134c1578a79150226540238a830b32488405a8a870c66375c32a821b0ac2032a023c0ed01de2a0453c80a7008a130414e80471b9a024c54386331bae195434f85a70cb214d46df8355098203b407784d306ca29f2049c0ed01de029c0228dc9008e37342bf8dc7054a132433c867b02f62a2438d854d0a9614d495b8dbe808f03bc07980ed132a011405382a50992011c5438679019e024c2b6856b019729d401b8a7c8127132415286790a6219ec07780ed01e2284405d85c714ee29fc02b8d60808f15f407680ef150229e405380451b92133c155865d0c6614ec6eb8a730caa1a4c29886591baa138426e85af0b42189c6e88a850b72185453b8dc71986149a022c047008a024c04880ef01da221c8b540bb8bae073a022c0ed008a22b48b5407f93e219ec32c407b89a60abc2b08598808b011c11280f301da038c07782a50992023c246899f00f61ff4351807f158a0dec05d86790cf61c6c2da8535008a16242e685cf157e2aa422e840100ae1dac6b8874708560efa022c4c9054a02ec33c807b0e3614d426d84df0cf616d407980ef008e023c4cf807f158a0dec07687fd0d46123411284d303fe101c08881250a062ae407e80ef008e023c03f8ac5091a03b403d87fd0d4603cc4cf837b044a)) (q (ReplayFast.packedGroup 6 0x5b2259c029005a120491644b189364be2257c2a50556074a246c27901820d6418f41978322065c016446f86460c7c24c847308a511b61ae827888bf0834315445988120f5a22bc65f0c6d10c63ec871e858b137426c82c4884f089c3c64279867209e2212c25d2459108e113819c86a30c8c5d98350884312e425d83d688071a4c32843ff89b6136407081f9051215ea1fdcc4d161e018c52643e3893e036a1edc3db162e018452943db80ce019451043c1805609940164379874e0de41d543bf851203821d7c189009d0de623883d6867f03ec3a7872086670a2c34e430d8b1e0e1417c430b88ea19ca184c0a308a90c0e90085c4858b1a4c30442bf842218aa15ac47108f20c82156c11f053f077c08b92c517190a5622381b5034a0c8a149c1b90a6d0a460cd811d057e1d22147c15b0af509e619f80c084eb114c0214273a5e60f42138d1e523ce09be20782ee84a705848a2404581d2011205dc0bb2561022e277808a84a313c4358424f85f61442126c2b722a909261398718848f168c94c4243840628320d3c531034d09061b48332816313dc058422f89de2e82097c5b1075504b609782a9025908962988b5484470c0c5cd422189320a7a10dc149027106d629a81b48433169c8ee42178b4e0c2a071c28101c508562098bba83f70a345d141f9851a206a0fbc417048507d620682ac83e70a043b341e788fe09020f0c5b1035d073e27882d4838316c40d641b389062f120d4c5a5257d060e17982c482ff09640e9417b85aa0b4c27683d482ef116425c8456826b05948d0855919c21caa088c18502cd03f612f863f0ced038e325849d0d39035615582af0261033e2b28364819734dc69a867f1a5d017e02f86eb0d85029e8aa915b24ad01fe27a925e80f703cc0768b49140600cc61340478b520fbc1d54045880e195a021c0ef01c6010c09f80f30051010e02180e3064a2d5a021c0e316ae0a9415780cb02a2010c02280ed01de029c07984c9008e19e46eb807b00fe033c319862f13f1033e4fb8635141d01fe03d804501da03bc0538dd709920a9433c80431b92130414e869d0d3601fc07985ab0b3e36e46e882290cbe27da03fc4fb0086011407680ef014e372426780f3099203c403f8dd10cbe26b44fb8991045236e40f08d6107aa0154502407f85560a9426984c9055e0a7427784e50a6636fc1a284291b8a0f2c2ee81c1074501ee02280ed01de029c6eb84c9054a19e40218dc901e627d450482290c62197c6dc8a0b1ba2169427781c7035208842ef4047808e033c07e804301e603b407780a7008a3724260829d0a6a0c8c03d8a0706be373434f857f00fe371a067c043008a03b407780a701e60a9426984c9055e033c38d8a0b0b32373429a8135140d011e06580e3054a0abc0a88011008603b407780a7008a011c06a8110826b15e46df411181e603bc4cf862d1b9204ec39c87e30222095c2a3411181e603bc4cf846301e2261424684cf099202e438687b708620e440888db91ac2014c02a89eb13e6071c1ea411182761cfc5b6819d0fa2014c139806115a10356023848d0c5a038c0088043008a03b407780a7099e130415580f3053a03c4137811112f6118c12580b90e1a1c5c3ae87b701aa08bc2198431026a06641c88dcd019e1a4c6ea83f303d2183a088c047091a18b406580e3054a0abc0a880110086011407680ef014e03cc264916d1b7e14d43ad871b064636f403d811108c6092c05c8433024b1edc386411184de123431682ab01e603bc14e81111352049421987bf0ebe1b4411780d50332018c03089a5133a18140f441259b9203cc07782a50992118422e89ad0a8e268c33d87e90b9a05ec3bc89ab25ba371a088c0f301de0a942648215049a091c6dc89ad1336071c33d40cb81c60044021804501da03bc0538047099e130407980f1006226044e889db132e0c94137848d0196118c12580b90c5a1c3438b87b701aa10cc218813500c60e446e689d9019e1a4c1f940e38086011407680ef014e372407982a509a613241578d3f02aa0524071834917be274a071c0ed01de029c0228043055e0a940aa8dc91a7e052407989d113b6032c31689970496118c023848d04de03c44c082ab060e14d421987bf0ebe1c5411780b70332014c02a89cf13ae4b4c0e640cb81e60a9426486791bae18cc4ee4043808a03b407780a70086032c6df8325054a132414e8321063a14d429986791bae17cc5ab8dc901e603bc15282af1a7e055400a81490fae2a6c3178a9c81970c9407980ef060e00ac5ef404381da03bc05380451b9203cc0bb804501da03bc053804700860c346df4043808a03b407780a701e60abc152804302aa1d6c6de8047056e032a021c04716d6038c02188dd0f19038e47280cb8066452205ac4610c6610ca021c04501da03bc0538d3f008e12341838dc90066010c09c87410e7246a43f185470c6602d429a8dd6816b03b407780a71bae340c15580e3054a0abc14e865d08c2196421985a10b5a169c3db8dd11b8a375436283af07b60e5a058c4e70c3e1492049c67f0cbe25e2023c04501da03bc05380930162032c02380fd022218ec26482a50cf6372407980ef016a04940bbc13f029200a469f4125899e1a4c1558629024a1ffc2b58b96824b371c15580ed054a0abc0a88af90a0a04ac57041118992) (ReplayFast.packedGroup 6 0xabc40f47f197c20a9415787f1103f13940aa84f116f51fc626080ed01de0a9426482af02aa207c3f884509073169c27f8be1099e0aac17786110c1a1f7431587ff0c92191c02147dd854a0abc17f851396f605520abc4d30a924b240ab4309898203b407782a509920a7411d8309008510ae0b1842b184a0462215ce071c1610ac6da435583aa058c09f81390e761d0489f917d034246840218e07083a144a0abc29d0982152434f816309a60d94157816917c2133c15580ed01e207b40ab8a47160230bc60480611b5a36442f6867f03b230ac6d78d9525ca189a0abc2ab053a07b407980ed06aa1f747408157182520de06480ed144a2c8a03dc0f301da279c03d48358982132422a8568905f06f409181d0905b0aec15c8e6e90430ae400091690f1e1d0441045ff847217fa412c2a5055e37622e7c2b70b9d100e2d384029037048c0908dda849b09343fd48179a8e34f469f82270c3d15b63d884ff2399040e5f082bd16f6206c09f832501da03bc152829d104a040c19180430ad21e7411c82e9025d15a602184cf098203b415284d3053a205a081c2bd16f604fc26782a5053a1124223823f0ad216c40e08103038e139417683788ad30af45bd844708920adc416914b0ada15a46eb482d9b7238fc8a587fa904b0adc41280a71c15209615b800122aa1dec8ad91d505560a94157829d24ae35a2411ce0b229a3a3a40dc4cf098203b415284d3053a0c5c29a881a90430c3c09d841d0426010a40fc4cf098203b415284d3053a010c05e82389037010c40bc0bd047d186e11c804283c7078c30d445f8b5606aa0fbc75903ee0bfc22f87a290230bfc0984803841e02123fec41501051f86274852a8f3316c413f8798824f13ac09387e08fb319d433d843708f61ed23ebc69f189e128c09747d3881e10541d347c5832601323e1c40908f603023dcc1a125cd1dae1e9929d07a90b7611882dc88671dac3dc84328f8313c4084402380463162241c4830cf50f261e4877483df089c0f7856c8d171a2c09c466ba552048491d866a8b4b16940d643fb89f2139202ec5b1247246440ea86f100ba06aa1edc3db07f51efe238849d01811ed62d883a88ecf0ad43b34107838e13bc08347b183c22f640e047ad8f3641fc84383b71f3d1e6e3cd8fa51f411e6e1dc83b5214105de0e082dd02ed1e6614281ae8f2316c40d5478b88fa48b2045c5a5038e06ac04581ac8ec7168c1d384ed0ec51dd62d183a88edb105c31245e58b4217942ee8417041a18a210cc02b070600ba10bc217034e086410384e90c551d9e2048350880714c4201476588e2102424c80c08ec70b5c16c852f0751193616b82d50812193204ec09d05851d7e19e82d48ebb057c0b1909e8eaf05145d2450b89ce142a37dc4eb09c902c627b80b086ff0dfc37d463789f218da14ac53505291ae635c88268eab0a240b7474f8e9e111430e426f883209ba09bc301026d1d4e10980c701551d3e30e843b09191c4608687110211099e0c6826702a91d2e0ed8b8487170e2c964474983b249a22b8c3230c8a15c2332c5350cc915e629a857882031cf40d8819d0e961d3489f915b0202045239ec10b021a046c09f8c2502291cde204860c8e6b128c19947338a561c860ca85988e3f13ec4a347198a66166238bc6710ca91c4e0c9804e8c73128c34b43978f160e5a2adc55b0c711c460d8811b23290a36146869e8e1b0ed418f8323064a10744028b988e1301c403645ff88a2010a04cc0c9013110c60eb82290bfd09d614e84c9054a08f413a40f9886203e2381c4a30d391c060eb81db21451bd606486f523211bfe0a28b848c6f0c0431185248c3f032431b91908be717cc30340b18c3e02c4295819525251bd637a806e8dfb14d419146fb898a12f41c284530639195e29a91f880bb01c40d8805c845f071c117865702191ba630f86068dcb16bc8ed46df84f2030421d831c8da314d48f446cfa3164b5a366c2810d3d1ad62f285dd041a0a9a330c5350cc11ac61789322849b456c1264183876a060c412877a8d5f075c913425984b20732348c60f02ca2e24395468f82be1b7a346c163176d1a2e8e485448cdf051409c466d80e20172335c2f3001d19a65d6928a8ccf45849344665889a0c822ebc5d70ca50b1e28f82c68cc70adc00046618c3a110c21c848c8caf04fc90e463f8452067a31bc70901311876191846d0641186614181668c1f075c8d046058f320d5a2ffc16122bd17ce30682870be517f60a58c208beb0edc8e245e78322165a2f0c1bb2309177e3c887c48bab175488384e92199175627384ed218d173e1dc914e8b9b173483884f121b1173627784ed20a5172e2e5907109d6447a2e5c4ef09ce41aa2e4d0d509da449a2e3c5c721b213a488f45c789ce13b486945bf876e16fa2e2c143246516fe0de805e8b1f1bac3a4458b876a0ecc7e74589832248822b5d2bb06410a4e14991970ad5161e83f81d71fd9108e0dd84228b0b057c91a4579889a0c8a2b7d02d044e42c22b5c11f0ad515b6113813a8ad7075c08b4569845204ea2b3c4db09b21b22218c4310a89158e0ed86fa8ac31f642a0455f837601722adc753105d154e03881bd076e048c02e8b951add150e3928d6e8a6f103c04145278772449a28fd29f0ee9146e0388a3a8a2b047c0918f008a2348842ba44b5830e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x197c4fe40d19abe03cc0778d8d00be02bc425401b80ee274400d815d0b6a0a9415581cd0992133c1ea83d709e216c407982af053a36440688da702de059442986bb0075034627e84e50a66368c0688d9883eb03b407788410149057603b85b5095d006e03b85b505560a940e9815d1abe04fc4e880f301de07d46c680af10964b8400d41f581da03bc03d80791b3a029415d83b7108905764e880f301de03c46af815d1342261c02a8a0082bb2744079815d13ae078e0a48da282bb01dc2da82ab054a07346af83b7077236746cb84c705b61e0a02fc05f1abd01de03b8d9702ba173c6af415d80ee365c0ae81d1865a368a0cec23f0381057669e80770206365a02fc05f1b19055e077804303822aa42238d95045636ba03cc449133101de6af8077037606f46ca8d8f02ba055a03bc0771b2a01e40abcd3d133e36740e082131abe0a9415781571b1e13c490341578b8a050c0df407982ba363c07780f30eb6366415c9165027e00a203bcd131abe267c6ce80f300ee34f4020884310aa36348b48751033a084c021844b045236ba03bcd5f02ae0eb44cf8d9d01e603bc3ad8d9905721b0c91391690dd6463c3e487510abe067403b8079042609ac021839d02ba363c6b785c31686048c00181e30bde27ba0aec0ef01e61d6c278807b0219055e6af899f1b3a07440ab85b501de07043c884c70f6a07d42f0815d0b7601642de8ade82bb03bc078815d0b6e20f22f0c2a50992190c33b415783a2267c6ce8d5f01e236540dd888d0bc2262402a8157149d26260778aa902af36540ab82271b19223607780f1111a015443a4923814636320e8cd5f133e36740e881bb037a36546c784c705c61e0a0e8cd5f13a603c4689899f1b3a366415c89d5083a2e9c6d384fd0d861f242da84cf05562624423862b055e0a741528d9f01da03bc58a8a51249600cc0018dad180607442d483ef124618324eac0430f6a178610985e11b29274e07980ef0eb634f46af898913a30104689499f9abe16d426784c907220edc1ea8989133e344a4d1c2f10f05267e07980ef0082267c69e498981e603bc07889ed1346014c4c449cf8eb601ea41bca5f00c631ba215c6e5106e10ac4dcc1651b9920de07980ed0dca20dc064842b006e26e230fcdbd0c3e365a4e6c3ef0bd20aac07682af057627346918e871b8613c406481331bce048c45149cd85760adc72683ef1cc5272643b922e938f0aac07682a501e2074c0d58d951c6e377c6b581bd07b527160ed8e1a938736b46c881d91b29045e91e811693770ed48a749ab81e6377c68e8e0102be26aa3c3c4f10f0d26b626984c902060d3240dc9ad1036383a4dbcb711392001451946fb89f21bea4d6c11d024237aa4d5c04102862732215c0f301da10aa213c0f301da03bc21389e513562ec40098aa2935700cc01b8b40935310741878311069e109a2b4c56923812106224844d1081269e54a8a1300ae2a624d2cd6b0e0f025c383915482072dac0818b56933f1d6c4cec07b16d52616152829d088e26124cdc1670af5266607680ef0149265e0dc8d82930b010c0ab8238928f00ec8ef81149123089c6e1427584ea195c182483f907e09d2423c2ff2409211620e91ac908703cc0778041015e266a420cb7904e920fe4188535060909d62608274907b2abc02a8a5690770adc15c8e4490730cac8a140d18656057c068481f82be471a213c0f301da109c40f8839003226cc01c89cc907303cc07680ef133200e44ca481f81da03bc00b8035002a29ca213c81f002a109a40fc0f301de275400c89a08fe3130407680ef0992035422780a48fbb347c0388d708f3b297c52d85eb14c11b960eb81df1c75087e30a821e8c9308dc22580428bff495c2b4d14124d1144e0048007130513460328067143d109e07680ef154a00cc53e407b8a260ae45f08427054a0abc0aa84d101aa01ec09f8b7b09e2148c0538e148a4713f4372451389a2035421385af00f6144c73d442789a2035418285ad084e144e27e8531103d109e268807b027e39ec7198dcd0572109a06ac4c1054a132414e80d489a304fc26784c101e603b407782a509a60abc2688e0702aa00ac2ff80bc89a304fc28984d11b31144e14e811100f604fc2918513027e133c26080f301da03bc15284d3055e055401580bd01460c9420e821324ae2c9c39d8e81227e49d2289c51317c204fc078815f0ad2347c6b8807110e6029a289c2a5055e144a2b4c13f01e603b407782a5055e13c40d38155005615a42ffc0a3064a10741098b268a4739ec268c2b9014d10ae60489e1006a2bf2184c1db1a510c1626082a509920a742ff415781da03bc152829d0f3a134206ac23f08aa010a03dc2af053a15240b48be1027e133c26082a509a613241b2815709fe0c242d5852301aa0c14021807b042608dc21581d5103e136c324815516f618241aa82d7257e0f521aac2ab055e20445a381f6860b13042648451103a0d5492440d58b5613fc5f084cf09a60fbc177812f0fba207c06a83050c8e2d1c0fb86068a47055c18485ab09fe1304269854906ca2f8407680ef09920a7434e87f107de0bbc3088607025e115440f80a309b60684085852301a91fc62608163027e1324416844f0086084c89e430986121304269854906ca055c27f85a705560a740f2883907de1fc240fcbe1054a) (ReplayFast.packedGroup 6 0x3c451a833f00c22b9206ac2ab055e04cc2699221003603c468e8ddf1c5638bc7198d6b024615fc28d4073855e134c00e84e924420a9426484ed0cf6133c155862b09e2006c07780f11bee3ac475e8ea11a6215fc0918a3b15262eac5d4807300ea1ea204dc2af053a0a9411c804301aa05a420e801d013613c40a884d909d2133c15584ed0c5613740f2860d07b2006c26080f301de132413a84510eb609344e689ab190e22444114275853a007404d84e9099e0aac276862b09ba13640f283ef0c19035604d84d9003a13a426782ab09da18ac26e829d03ca183426084c9058a0fbc229409b81aa09d42d4832709f6026a193c27501aa0aac14e81e50b52130414e84ff07de18444c2869c860b0abc14e8169003603cc07680ef0192057c4da8a7500262bc213ac4ff04e90936152829d0472010c20e82ab055e205c15d8d4e81ab0c1414e84c1054a132411c804301aa0fbc91440d5854a0a7411c804301aa16a415581e50ee213fc308864709c907466bc8d830c2a361a0abc5332399007600e89ad02ad016e03891910de2016a0abc157083a03b407780a5003a134c264834503a20d3c0ab841d00860a9414e86fd047d074626484d3003a0d340e88e45049a007472c8157083a010c00d80ed09a60abc15d8e4d00f236f406488b3062a0d7c72e8599117615fc7298b6f054a0a7437d85ad047d09368aa915b02ae1074021821316d604fc09d41d1803a0c944fd41578fce393400d81d100f236f4064815683a30074192883b228639120abc1d10c3e084c0ab8447008507463f38e4d00f203b4152829d1172111c0ab823f1159040e0af917924ad034658180611491007656780d1003a0a94157801102a90076567801d020619946de801b01920932081c103083a2b3c07980ef00f600c46a48e45107600043c781d082072b3c07980ef00f600c46a4883b0086084c081424d959e03cc07780311a92093407980ed01de0c9c53d801313790c9e07980ed01de006400b8994856318ac303426b854a0a740aec23f0041007600e815d01a108be1ee8c8682bb057441d822e849b03cc07680ef15ea29cc00a89b2847b00e48ae415d803a057400d80ed054a0a7411782bb1c9a01e411f8dbd019222b2117c01d02ba040e8aa915b0276052472c401d845e01ec00e82b702ba040c0ad815f084e0d3c70383290dc506fe0a181bf17a108be0ae810302b6007415b815d045e4604213422f86be058c0af8e1482070adc8ae401d856e00040ae801d02060adc8b48741027a058c6aa81f58a660d7c18f401d8f1e007407980ef00f600c46ae8d4b03ea0c3c1938d5083eb352c3bd878f085235342d892ad1aa10746187832b1cb1057610980ed01de028c56781579b7a08b47344095819219fc46040778192025202fcdb5045a387a010c043098203b407784c90146114a00ec2a5053a08ec07680ef0146008402f80f301de007403b8d3f1b7a00c415b918080ef01dc068cb571a9101de07980ef00ee00ac6ae4077803603cc077824d027e00c454587510c7e075c6a2405f81e603bc7118e3f1a8e36e4018813f04990086152829d0476010c20e80211c4638fc6dc82b7045a2692010c01d004236f400882a5055e055402f8dc880430074021841d00ee39a4010813f0ff61d046b6870b012d01de00e8043083a0adc00882a5055e055402f87071af9017e1968149178d008600d80ed01e239640a487d115e6018451f401d844e08a46eb401b80ee006c6d582a5055e00740ae84ed02ae00840e392068043363c0688021064a19946c68157003636ac0ae801d03ea357c1d681d11b3a0aec69e82b1083a1c1c02f821303621692068c15d03a2130415284c9053a36bc0688453045708fc02140d1803a05740e88d9d03ea0eb469e80ed01de029420e91c5028648fc06841d1803636ac2768021064a4a8a0abc15d003a34f40108325003636ac15582a5053a36540e883cb00f206d46af88271b1a08f46c781c9015e06dc0ab41d1803636ac0ae8d9d0576464460381d100420c9426f81f5075a15aa0fac01b1b5613b495c802083a307d441f415d803a34f401081d11b2d034607680ef02761fec1098922804305746cc80211b46007469e8149054a0abc0aa8535053a03b407780d1062e010c052823e81a323848b54021803a34f40108d97056e08bc00e80d08043007469e822b028608ac07a801d1a7a05746cc80ef04d636346af80af00421b648aa8889104a2252135c15d1b3201e400e8d3d1b3a0aec117cc211a2508ae00d8dab09da08ac6d38d8f0e3e08bc09f801b1b5604340e38d951b22270c388422f803636ac276822b1b4e363c38f8d1305560a740f6801b1b5613b400e8d3d01e6010461091eb0576215c36d8d9d13861fa41e5822f1b4508ae0b1801d1a7a368c1158741043508ae2a4801d1a7a45a407982af053a344c0b781e38082214a0aec15d060e26720aec82101a3078c69e401b8036007469e4077a2da366200ec0f301de040c5b589cf1b2d006e4e880770b6a0aac07980ef054a074c6af801b075a0edc1dc8d9d1b2e05744138d8d064a02bc42592e10039006e2da8077003627440d884cf01e603b426480d102ba36741ea82bb137e00e48b487410436368a0aec5b5054a01dc15581cd13a2004407984d3099201e43248d991b5e19dc6d183490656)) (q (ReplayFast.packedGroup 6 0x8840a186d51bc6268c00540cb80be133c26080f301da03bc26980f1017a28644c68a430026352a02ec01b00be1fc426784c101da0a94269829d057200043c780d1008602f411d87b5075a017468880cb061d034600d82b900021e3c03d80d100e248e43f882b900021e3c157829d061e0c44192834f02ce13341f780d5174e09d206ac4fd003a130426982af053a0fbc110869b0aee15ec91084db05fe0b42068c0f301de0c3c19280311a22032e1958d2a8137266402f40738b5a0e8a02fc10f054a0a7430d829d01360aac08781e901e2007426784c101de0a9426482af01aa017c22a84510b5a032c314807309fa20c427281cd09e204cc0bb80d1044209340bd8a8d170628dc5be805303a105ee00d86e51389034616283068197057400e40738982132402f845508a216b400e80d50136032c1ec822100e6136417082d680e70a74260809b0d3e18b4155810f03d203c400e801b1062139406884f100e6194c126821303b6067c4e487510d821f72068c01d054a1324418867a81970abc04d82ab02f5017e06a809b099e130415582af00be111c1f980cb01a213e40bdc1310339034606a805f0982133c04d844707e6032c00e817b09ba168406882ff16ee0c4c17740d18982133c04d844707e6007407780f30eb60a74155810f03d20a9426982af0b3608ac0b6815502620ac4068830482f7035402f84c1099e026c22383f3003a06dc189801d099e132416f817a836f0bbc8f6831e8197007426982af09fa0d7c17782ff063e4884165857109c9017e06a829d01361304157869b00be13f41af899a80bf107400e810f09820a7404d869b01de03cc3ad82ab03d2006c157816d00be057c37288f113c2304c40b80410195035614e809b0556043c0f4801d01e6006c07784db01aa1d6c18c85350a660c5c0b582d9044210ac02f40d589c6136c14e809b0556043c0f4801d0036130407682a509a61324078845508a214c403d899d175e0b6416a92a504420bfc0e6810d07b6271c06a81b7132d043e04d801d021e09ac155829d09e20cfc0f6832684d7007408784f1067e09ac272809b099e0aac26984c9055e0ca40868109038e189c196426b8b5e16c4135433f803a043c27882ab055e13e4098810900f6007407780f30eb6043c27882ab055e13e40988109054a0552196c8110262073c29287190692166429188348653137c152829d047e1b4403d43278982132402181e108a21b4401042c5858a006a0bbc81b1a4e345c08f8d18821f1304267809b02ee0fcc00e801b0556134c157829d04d616bc0f68129033a14c427e807f02ce48842ba834f06be20b40878307103634543478d18860f006c07680f10ae5043e15782ab0252006c068810f058b0b14033806523e5043e087881b1a310b1600d80ed01e228e40308ae8833b0aac14e81ed003a1304157869f02d206745bf822b060a0b1413a854d01a10c1626782ab0c520a74260869f00360c145358c0b18de2e042a685051d390c1626782ab0c520a74260869f01da0c1457e8b2d165215342f58ec0860b133c1558629003603c403188370f3a28dc2828ea48457006c07680f104562974534419d89a60abc2cc40d1803603b4078819d01a109d600d82751c290b1600d80ed01e229ac033806514610ac60b18d551b9a0c1470a427583be3b02115c01b01da03c4534806700ca28aa0cec01b01da03c4268417781360a9414e8177047e1ec20bbc01d01360aac152829d02ee1ed41e5822a82ef16c400e809b099e0aac1528447033a136c327864102ee074c1e585dd108e18a20cec01d01360aac152829d033a20c4115c1d3042f07b43c8419d899e0aac00e85b102ba18a4152829d09b215b40f686430f22464c0e9415d89f2497a04dc01d099e0aac152809b0b5605740ce84ff07de04bc123821703a60704327864b171e0ac210bc4cf003a0fbc1238217025e13fc11585ab0982134c27891cd0c8e181c1aa836505dd08ae1f7855c833b057404d85ab003a03cc077822b1b860aec0ce875b0a6a34fc5c78dc709fe345436884f122d236cc6e487230296473a0cec22b02ba13042648451033a010c1098dc3057645744dc8db48457057426084c90fce08ac416845100860674109882284571f9c0ae809b0b56007400d82ab01e603b415783070a6a08ac5c78e8709fe348c36884f1019201046f38133024626c20cec01d054a13240d3840309da19ea0aec2a5053a06740ae422b803a0aac07980ef054a0abc14e8e6f0eb6353a0cec2a5053a08ac14e84c101360674264845502ae1a74152823f038216ac00e829d0ada13fc1f78319098e181c17782ff0429017e14e82a5047e006c15580ef055e03c46a28d691a32135402f8071142d055e27d8156833b0a9414e822b003a13c4276809b09820aac15284c9053a114c0e9819c849b0aac1578133054a072c07780f11a3a377c7158e37105e35aa06ac2af09a6488415580ef054a0a746f78db31bd637cc6fb8d631a8215fc0dd80af155901ce15784d3003a13a491082a5099213b433d82ab09e2072c00d829d01e204cc03980d5049a37bc6f58df31a2e358c2bf81bb00e22952126c2af09a6488400d80f10372093413a8e991a4e35e40388a5914aa21d429d916484eb06e407680ef024634546958d2f0afe242c58d8aad011a4632126c01b01da) (ReplayFast.packedGroup 6 0x193620988468c93058c93d87f52431191e08e81231f450ee61dc8f851fea0ed480743b98c8e3dfc1dc8fec8c8f0edc1d98f7a86c30d8436446439dea4154090904486233b7c1888ed6865b190c1968f028c87047408f8f348c833d8c0a28f468c5311fc33c461f8c861dba2a1c1bd2496047c2a188088c3b0cdc02f461b8eda18941e182d68c1b104c10a92fb0355038e0f0860d0c1613ec07145e187961dd2014c3590051175e154926309be136c1aa81950a5517461d583a90b8b0fac2e1c3c700bd169629984fd05de109c18f458f89da4aaa2c5d1bd067a136c18f430f86c60c3a1cbc3dd072e4a0a2b9c383075d01ae35b86f300d515c60d581ad042607542b4456d8df22052210c1df00dd0f5e96d92eb0896102421083d708fa134a27ac5ad09ea476a1bcc5a907de0de22b5c4a10499159e17f84f909d20fbc2d482ef108e0a741d5456388261cda2afc4f70dd1066e0cd858f0cd914be14b82a302cd0f9e2d483a9074e10d41f3805e84bb02ac052825d0189149e0c381290532059a28dc18702ce0a64098451982c204e2024c193009114463498531044a1b242c992cc89ab010400f44d3814a09fc05444d18aea12343fc424b83b2087a04ec2f30246027205bc24b016d133e1f79004899b111c1d441a189ba136c0d085d6899304bc11d87b4898306243ed406980d24642162c535058902de04680b6896303a423480550dcd05b614b82a302d901360c4804c851715240b2867f11e224841458698895f126c1b2448d85161a6a236c3c705b20f1c26e83a888ab13f42724451832a1484341442b873a1daa029c053147a01545de405380b2014c520442989b61af213fc27f01c1109e23c838500bd00761c4801c8807100c2138a3900ce28da213c06100c62e02201cae91436019457343ed8bf6498a1e7c5a907da0eaa1a5c4a906950e8e2b382d887270f0c02f435589b6137c9324351824619a482c407b863e01ec19042058796081219fc56325ad0cb6853812320950cae77d8f0503723bca194d0031fb606e47f443279f2204847cc4311823e3b62187c35b00bd0c1e1c98e4f0f250c165ea905320e20ee47cb42c588720c82159c2c50566162c29342c5a1aa43941db8fae85673ebc2c58fc6856300ac0a942af811e4092155d273054b03248f0429d893611c41e1805f00f649da03bc0af00ed0a5624f84a5025d01be08c91c300dd09e633f822d02c21d0a13ac22d0e8509ae1d384b10755014627482d506820142128d03f0452407a127c15f176d022e21c805e8017002c045424d8016193211ec00b0f8508ee00587668457002c1a8420580161d8a0e8c00b0f7d06de0058764826f002c09b41a580161d3a0cfc00b0dbd067600586608303002c30e417b80160a520bbc00b04f105c6005846c829f002c246411380160f3a087c00b17b503fe005852e81e7002c35c40f180160942077c00b034903b6005824e80a3002c02840d180160602060c00b02e1026e005811280f7002c07f4079801648c202fc00b01810176005847109b203043df849b0c22032c17782070a321742021c00b00520c7c19182c90eca0bba010c00b0052008406a4029866e0c7a010c765064500760128c58803708148f2400b81361074005801b00ba018c021801d01e60aac07680ef055e0a7403d8167021e04c43e0802902ee26c457188a314e22b8400080130f1e00dc010404387b201e400e80ef0036018c1ec805f01da0abc14e816f01a2010c05240d1855e0aac098801d01de03cc3ad805f01da0a9405280a301c61e1c26982af0b360aac09880f301da03bc1528177029e26c45718aef14e22bb40688ae080bb017403d810f00f60abc14e816701e1043e00e80f301de134c26484e905fe00a41a482d481e303c400e80f305560abc09887c102ee25fc519803323e5035627c91d0819713fc303405d87b2017c07680ef00f201740514079803a134c157829d09fa0d7c29982ef05fe059c288405d81de03cc07880ed055e0a740b6805d00f228444bd8033142901e607182af053a05b4109801d01de03cc3ad80ed054a134c07882b302aa166406580791456287450f8a3101a3004c2a68d548197134c157859901e603c44c789811326260c4c8854d0a763ab203cc2a5003a03bc079875b055e05540788079002621c43c6407980be01e400e80ef01e61d6c15582a5055e0a746a780330576457202ec0f301da03c44c68a290066292a021c4e909f20bfc177831305a900861888d4a8017017c00580790036010c02e802100e20342021c05f00f2007407780f30eb60aac15282af053a321c6a74021808203cc078805f131a1134643805f00f2008410980f101e621248c0898102923a2a005c00b0196010c068cc871ae9010e02f801b25b6112c3248d7107de010c6b582b91b0e084c36740cb80f6002c02f80d1057220b422580ca81a3002c03d80d504262dac06840d580021e3c02f80f301da043c22580cb01aa0c448ae80371381032e00d87dd0195043e00d86b70de60174038806b01aa321c73740d580021e3c11e831081a300043c7807b00be0abc14e80430896321c7378d4d02ce26a202ecc871a45002e005807b16d634e46b882b9107235f2005c07b0fe2006c02e87dd0196002c5b58d4a801703c400e80f31a3e006c3ee80411092262c4c086b707de))) (q (q (ReplayFast.packedGroup 6 0x321c8118f0f03e70324182806a81f705ec1af85790a660adc38680fb1e02077c1cb40fb856e03ec035901a81f7077c1d9866b023a172a026c09d09fa0d7c37e8439088605ec299831f044a017c13783250af20f8c026870d056e07cc0ef80fb072f1bd477741f38b9e428207dc07109fa077c258815b0aea2d14360404d813a13f41af86fd0872110c0bd8533063e089402f826f083a15e41f1804d0f9203ec0ef81f320463c3c06486f5060b01c443641f383be0e6c3cf86f30e123c5477583b70e9d03ee643907e809b02742f4835f02f614cc18f86fd0886089420e857909fa1b2433e864503e6139407d84f1009a0e6c3cf86cb0bf207540ed81df035e410c83c907b0aa63bea026c4fd0a660d7c37e817b063e110c11286c90c8a13942bc841d013a19f407d84f126760f8c026411183be0e5c939404d82a601340ef85f9102a45cc93a404da092406c7a78145009a01da07dc5e9190e1fc204ec35f0dfa110c20e8533063e05ec27e809d02220bbc09b80ed09f63dec7d58fb501f60f74182411186be1bf421c844302f614cc18f822500be10741e8857909fa0f6417183e902221f247cf8f7b1f563e247da839b0192077c9384111883a03ec08843b383be4b7c1cbd2c50bf10c167cf8f7b1db63eb47da8fb30313048414f411182221e0c6438faa82230c440888c871efd04466438fc51f423f2414f8fca81f71d347bd8fab045e3ed204ec35f0dfa10e4221817b0a660c7c112805f064a10741e8857909fa04440c482ef07b20fa420680fb04ee168404e84e481f703ec18283971f0a0ecc7bf4397856e08bc7d081df0de90c167c683b31f1d03ee7e583b31fa5027607a82bd0d920c44279863d029a06c407d809d0d7a1c74391913f0ef24b7c1618ed905e63e8a0c4c0f5057a0c9427e82f1026e105c16186c906221dec322863d0e4a139407d928f09e5044615e835f0dfa10e4299831f02f6110c112834d0af213f40c48137022213045a2857482231b2434a83970aea044429784b283130af41af86fd087214cc18f817b088608941a6857909fa06245a28397250e0d7c2bc8533063e05ec37e8443044a0af421c834d09fa0bbc0c48b45072e15f402f83e9064a0c1427584550c8a15ec0ad852f096604fc3454397a59a162415184b283130d7c299857909fa15d43fc86950a5e06240b343059eee289c7ce8f971f220c141cb422589fa132c1c38385044a36223c4c05f069a126418d408d8f1202345da47f19fda436c811907f2536183a333c1df0ccd03de7738fe520163f740af80f687670ecc40293168a1f047432142718242143a105c20b04e11f7683f8f0f20a6435407bc11d01ed0f4627e835f25e614cc0bd86fd00860c7c15a844307a214441f9827709f51f460a481451e8903de0a2926101ed1f361af849d172d1f2617f84e905ae1f0e299835f00411efe0af86be8f73061c095406f8192057c03741a189b616bc11a81e103820a1c0d092d48f5f0aec15c90c48b0713742c147a9856a104402f479d9e9a3d0479c8f690e0b077c38240f7828a03da3c9c145234d1c3e38787f88f1f13740d681af0f62080414b81d28f1b16bc0d786590caa14c440542dd8fb2098c16e4787a3822dcc934477183b208a42b4460f81921082152c165054a183a38ac195259912de1a082d288d30bbc27c8acb026102de23480e707fa016425b8715016d1dae1c486ce8ecf082c8f24765840608243c847638712012a30bc4dd09b2186430b81668eb7137426d92b28ea33be42bf8f4900960104432916a8e930adc35b913f0e911d3e06483968e9b14d4418406b819201c40354743867a0b4a2dcc7430b722fbc2de8c008b7316ec2dc8bf08e872f045df85b717790cae20183db0246047c195473386860b4a241c2690905185e14c861687bf1ebc1ef44238846089c3994737845a2eda277d05109de4332324c1450c911bae0eb86ea852306e4148473399e21d3238fc12126291c6639985248a2726dc28989e300062912383c15f02c6421237dc43500bd1be61f482ee8b4b10440e84189830a062425944b180da470c08c4401880212c202ec4dd00b914461af85a4865b03d419644fb89f61442029c053134d02c627380b088ab14d422a455f8b3e157a266c5ad09991bc613d87b88c6f139c31b461f84be187a213c411084d0a36255828c871b0e34389404d91c6229401a803910a2013446c46eb83b64222374c4a504991b9e1c6804a8b1b301c8d940dd86ee141c2c680dd05e91b9625084a30af51b8e1f4805e8dbf17ec34f42b1828a3d22132c26505611b660af8163214d1b5615d82b921fd1b360609296847309f429782388c8f3e040908f78864f128c36643118622191c193459b8322166a367c4730932017a360c7cd130e25f401c8982813b3ddc7c08f7b013a3b5235ecee11f6a3f3404e8f9c83931e0c0e4449b893610e41ac805e8d7713fc1f782ee8d7317442ecc44100bd038e3c885b1025e131c071861109ee085210ec44b25d6207411b92490bb24b4c32a82870a6208743eb468f82ca0aaa2adc55b25ad1a0e47f886307120132181c1b90606462233bc35d06b2017c20983e68cd316a41d54361897a14cc1b04169830e0a0c0b4466188924bfc18e84e306ba0d641d483ab09a6102423e805e8a334c548a085188c9f13e417f84e90a4a) (ReplayFast.packedGroup 6 0xbbc24c83f3081a01ac14c8129056614ac2738183028a4124827874920e505361af8533063e010c19280b385e226ba053c04d008602b407d835f0a660c7c19284fd09d613940538271014615f415980b308de0bbc1788521021204fc10540b380860134056853306be029c18f82bd08e603ec27e84eb09ca09c40518387069a16442d9841d056e11140d2813700d6188c14b852b0166046c0a681b104ee056c2bd867d02be42947f29077214608a42ad42b3a01644ac84e8077218109de13b90c320261abc8524277a38e3f9483b8701073109c61af8533063e11cc05682bd09fa08942228157026e0d3417783870c021fe2112c35f0a660c7c239804d09fa11bc22982ef093a15ec3fc85910a3a1864305415786be13f42998445034a04dc37c40a789fa14cc07d84eb008602b41af831f08e60c94285815701460e1c053813700be0bbc206852b02360adc5c9881f0f35060e15b8183044a0b1c80586672251089615e82b302be1a2a053c0fb09d6055c051857d0a6613f4285835f063e0c9402180ad09320bbc2908109027e060c15b80a68417147c1614183857a42743d682c681f70d7c299831f064a010c056804d09fa03ec0c191232136446c105872f0e820892137c49d06c1089603b927502be19bc85f9121239a172c2e78fc484172a2c021405b809a0d7c27e853301460e1c02d41838a6613f41af8043015a0c7c19280fb083a0adc02681831e663cac780815f22c235ec93981191df23cc40ea81d70ed23c2c79785ab14ca33ca0c1c0430a660d7c18f83250d0a1dec331804281f73f94773900905e61a143b9913f0f9e1afc8bb8270814701341af84fd0a6615d43fc87cd091901ae34d899a80870d7c299804300d603ec051802903060bf40f98b9681f70d7c27e92f3172e10f41ce8510814701341af84fd0a6603ec25e820b0d76028c18f420b86be14cc1c2831e81f7060c10580fb03e60c047f7420b86be14cc4158fd5009a3fe41d2831b0f6a1dd41f583e5087e022404e8ff500be3fc432f848108fe2cec564808f192907ce21e86fa83070d7c27e853305de0f945cb86cf063d03ee178843d086a0f9c02f8ff707ca131c1d38ee31fc23f9c2d1824b1fe901ae1af853300d60c7a04bc7410e16025c7d5406b80860d7c27e853300d60bbc1c28fed172e1f24076849d0d9101ae021804d06be13f429990131fda402c01487c9267601ac80486c91e76128c1268fe509e213b45cb87631dce04b4807830b0082048432f89ca8087010c056c35f0a660c7c026835f09fa14cc05682ef070a2e5c21e8137084e0f9c02dc05b0d9102b6026835f09fa14cc1f783eb07ca2e5c36780a3870e134204ec56f045a08a480e404386be010c5cb406b89fa1f2407684a306c1010e0fa804d06be13f4299847300d6111402180290f9203b402f86c905de0fa402dc48d0d3615d414d92cc808701ac222835f03ea11cc20e83250086013429990dd20fe3c3c03b90ab013a084c02d90db03be49d42ff8727227e05143f1905300164364339865f0d6e150448f857d0e1d016e83f807721564a6c78784fd239a48441ff81b10176082c05187dd015a03d42e68fab0cbe01c4441805a813b470439d873f227e1ca493a87bf08ae436c86989f121b101de114858480d70d7c0fa8473009a13f4299846f07c6114c25d849d0af61fe41b085910f92408c86e80c902ce186414c827d045a479459040698246469a021c35f0a660c7c86a833b0f92446c1af8533005213f43648b9700864274795849d024203b402f82ef05ae0f641f485c9053e44a2026c35f09fa14cc2bc817b0dfa0c7c1f184430872089402f826f009a01ac80590391f8e3cac064807110da03ec81c91291f8e427406481df00e201a2035c35f0a660c7c192818300ee0274026835f0dfa10e4221817b0a660c7c112805f083a03ec035822f21cd01ae1af8533063e1bf421c844302f6089402f80fb0306027427e841d07a24bbc16582ef07b208bc0354183813a01341af86fd0872110c0bd8533063e089402f841d045e03ec7e8409d809a3e0c1af8579009a3f641af817b0576013437e8439088614cc18f822500be0c941e884fd00ee3fc4946933b25de13c479e90170b7e3f7a03bc3b51725013627e835f0dfa10e4221817b0a660c7c112805f04de0c942bc83e3013a03ec02683d905de0bc409b80ed00ee1f9c0c189af1fd9060e0c1901b1dde40dc81181df0cd5060e06489af1e1e41fc8698071024221b4359407780ee26bc86d407780ee060c4d78f1683070aec03889af21c2422409086b280ef3ba480a81831fed01361af8533063e1bf421c844302f6089402f80fb013a13f4137841d0af20f8c0268c8703e501ae15d83250af201ac77880771da60cf44dd8f1680d70aec03582770b1a0e5213bc3b5076e40ac946904083e73cc481e81f3202103ee27e84fb0d260fa4310920e809b02741af8533063e0c940bd804d01f60af43868ee7135e2e4c17983b904ee402207dc04d013a0d7c37e8439088605ec299831f044a017c19283d10af213f407d8fd71fda3b9c3e4928d26764bbc16584f12012403c05f8f3b05de3f7430a85fd015e103444e40fb86be1bf420e8c86809b027427e835f0dfa10e4221817b0a660c7c112805f04de10742bc83e3009a16d43a682770b421b24272867d01f6)) (q (ReplayFast.packedGroup 6 0x15fc49c896f0a1204c4468409782f6003c25185a105720aec87c809721f6202c080860309f21a7c19390ff211a43dc14d857f0b2e246c0ec81af21650406007817b012e0aec15c90fb056e1ebc27684a30b42139431d81c7022609dc08041c7894610a420685fb07e505ee2da82b7057614d40bd8579089a0d3c11d92eb00d60b9c0e3874d0b92171c2e6864921ad05ee0bd821c815b01ac056421d838e139c276800f0b6a0adc15d85c90b8e01ac86b880b0f0215fc10e819d0996103c2ca887f1fda246c03088ba843b0aec2da82b7038e171c2e484ed00d6435c2bf800f0f02408c2e684e71eaa052c7f680c91176179c45241c78a6a168417684e4801f003c0bd81c7056e0ae400783ef219e3fac1f28fa90586087485481db010607ac78682c780e221da161c1c705830ae415b90211f523fac7868537087e0a0e03880c910d9071e102800f801e000404bc2b70f5e13f4946408b893208aa007c2b7001e022c97887ae8117003c1f4840d0816132c15b82bb0a6a071c2ca92f121aa435c86d90d30afe25cc49c896f0bda142448d88d10406022c4a781ed0aa20a0c480408b84060adc15d8535038e434c86a857f05ce1ffc3dc81631201003e04584990972025c109800f0a6a08aa15ec0710d810ace88d8f6b1e521b6426a400f87e20ae415d800f1ff6423407cc1df0ad1025e04584a509320fc42d082b905760f6432d8535001e3fec15c82bb0156423481781df00dd022e2d082b90576025c07c808b21f6040413b805f0d9e1c5a13bc2bb057243ec1a08389211a05ac059816110a5040615c82bb21f213b4080811304eb0bec16a410185760ae478d82d1104e0bc417f905d06a243da045c5350cb600a404540f98b420ae415b82bb21aa431486b8535033a071c3298f5521a619742bf8149239649ea04bc2b70576025c1928101033a04f486b8f5520fe0adc15d90d50a6a071c869857f01f2414c3ff82e70af2408c0a485450fd21b6c8b18faa81f3052c08f80f8838f13e4943413d86761872080c32504260ae415b82bb21f21ebc87d908d020241740b08145234e1a2c5d2811b0afa2dfc87b410184260adc3d784ed05720aec0b081010e7a071c859409784260ae415d809721f63c6c84682b70f5e0ae415d8161027a1cec89f93150d7e047487b905d05fe073a04bc5a10a6a025c18d865106b219c402f40978a6a06743328213056e0aec20e843900be00a486b90231eaa025c64b427182c60262137c0c90e6d026611685db23e20262119d0b10cfe42b204ac2b7205243ac04a90f2845f022447942258cfe2212105c5df066107d63848fa883a721ac33f90ca835b02cc00a41a58e123eda0d1c2b91dee3c947918f1d037a18544ac8881121a0154043889d08ee1ed20c1cfb9015e40c20abcf371e8e3d847a68f690a863d9a0a6ced11eca3d340b2851281f7221c019888a802b01c4424401381f6004c00a88e081f7225400b888881670ae415d8f5f00823c6a056c3ef064d029e15b87b5099a022404e88ac814711b402f405b80da15b42fb404d856e0aec15c90c50642435c0b18682801f0fac87f400180d601341af84fd0a66029c99d8b97063e028c0d2844501f602cc056805b07d20bbc17882bb22d21b0c39787410da600042da876902ae060c007814c8307190c28781232101055e78c8efd1e2a01dc2cf87871e0d053676d8fad24b23e7a056c06b09fa0d7c2998b97088a1074056831e816701ac27e835f0a6606945cb8445063e1074056832506be13f402d83e901660bba07dc0a3014e13f41af8533034a0c7c1928b97083a4cec03582bb01f60fa40ab82ef05e205340c18ed51ef2191c40f4183876a1ddc160414d85763f840c1881e81f7028c27e835f0a662e5c222841d063e01ac02d80ad826e02b2051c35f0a66029c18f8325172e107499d81a300d60e4402684fd07c611bc22982ef093a09bc178857b0ff208942c8815b0c32059c14c827d23ce26bc07d814d1faa3fdc0518fe1045a09d42f88568829b0534117902a829b08b40648b2081f743d48168ff921160f7430740a786be029c5cb40a39ff2028c7ea40a786be14cc07d81ad005213b40538499049a03b418f40a79aca0d7c27e853305de029c03d8445029906b61af84fd03ea11cc0d682ef070a0d320d6c3d9083a321c03540fb81f606b4053c35f09fa14cc05387c9063e09bc19d814c835b03ec0358391009a14cc1af846e81f703ec035835f09fa14cc222843b063e053400041839fc23b8c0908fee829b0d7c27e853300521f24076805f05de0fa402d4001883a0e4415d800122d2321c3d3872f07b2471417787ad026e05342fa8edb0f7e3eb20a6d0df0f7e3c5207dc35f172e1074299831f00d60aec27e80010ef61ac4056cdbb05dd028e21680a2814f01ac1c8804d06be13f429982ef06fe2e5c18f84730699028e1168a670fbe1e8433e915b0af6056c2ed406b86be2e5c02180ad057a0d7c27e8533063e11cc03592f307a501ae1af8533063e0c9402180ad01f6029c0c1814d016614cc27e850b014616441af804d05de126423783f3081a01ac14b82990466074c09481ad09ba14aa0c1c35f0a660c7c23980ad057a13f4112844502ae04dc1a682ef070e15d43fc85270bf60c320a6c0a701f60d7c299831f064a010c056804d09fa028c2be8591029a) (ReplayFast.packedGroup 6 0xae415b90c91ea605241a380af012e1ed43a590a8812f131423d847d1112227c44a92c90a72226a042c5ad00a610dc26283e50ba101be45e85b7117d014e02984db00de0f941f5805f05f602141ce83ef0116003c15c82e905aa05ac29b8389070e0d041aa80b7087e030c7ff90011dca3ce47fe80971fc5030e15c80c301bf0324459884d006e229a061cf8b057a3bb205bc4d304ba120c13f81f90ca901be042839d07de022c15c82b707b2433c7f5907d0e0e077c2b4842100de084c06380ab2041021602984db07ca0fac02f8085015b0bec16b40a1841a498a042c08b25d60b02029c3eb07de16b4045800f05720adc056839d010a202c193869f0c7a480c14b829907da014c0e580f3219a433c7f590a903b604d2029c08507d60fbc00785ad015a18f41ce808b05720adc029850102ba0fec2ea80b72195014e04283eb07de1a7c007829907da0a6c14b85ad015a18f41ce844b07ca017c04582b90b2e040417d80f3096e04ac8f280c302b2085c029910d20ca3d9c0a58234810b003c2d683eb07de02b41ce844b07ca017c04582b907b2021432980df02ba0bec07987ed096e06240bf80a104b608c410b90b9221a40cc8329003222a076c37f40a187ca0f64007808b07de0e7407987ed07d6017c17d84b703124794225817f0142084c20e82b901860b4c3ce81e90712085c089817b029a44dc0c180fa83d340cc80191150e0a42520a6c0c30572085c089817b226e05640c6861501f6053481a80af1f81062615c82a90542165c0ac821d042e080410481891ffa44240f4908f03be236a0c4c2b9046a094c83390471fb6062477b425384a6052c8879091055a3ffa129cf391ed20ab47a6423591ce23a428288c2843b0a8415481590b2e0ae48869107222241947b3857f0296239a10bc2b90b72044c0f48615221e419c0a58f6883d3440c82f814b1ec1044e4ac890d0b7a25d206fc5ad0ca60ae415b90cb219a40848678feb0226037c0f480b7856e0ae47f590cf0b5a41f40ef80b704a607aa0f4c2b9056e083410081e881bf0adc15c8feb219e43342d686530c4e037c37881e9a0fa077c09ac91d123e16dc48a411385720adc11a90a917ba41f206fc217056e0ae47f590cf215207a40ed80b7923e24542de8908810b003c2d683eb07de02b422583e500be022c15c82b72562461c33d82dd052e0a8c15080df03d202140ae83fb219a433c7f590a909d6076c82881b91211021600783ef07ca189c30f8483073a0d9c04582b90b2e040417d80f3096e021408986a700a604d4281895712e622ec494890b016e226a09ac6a7127e21e449988af1126244424b81ff00c21002029d10320be3d847dc814b00a5044e4b788bd125625dc4ac890d113a24ec35480b7892e02da080c2b9056e431c86590cd219e107c86440ad82024aca045c00f057614d403580ad011616b41f583ef088e0ec4080c3272541022e0568535020200a404580ad0202044c29a8029037a0aec035800f026a062c2058409081e1d0c2ca82bb009608740f0893910fe21940028f310c2a3cba10ec2bb223e3dac794804102f507860ce81c7039315fc30a9126838f44b430a911c822714d40568101026a0aec0358029031616544b7811300be128425184a50af225444bb88bd0a964034064903a82270aec03581010a6a00a400780ad026a062c2ca896f037a06741ec840b0812103c3c1893b1102071c089810f0096219c0028f2b0afe3ca20e3c2bb225a4474806906f055a427a089c2b70576071c804906b21363ca408e8112838f15fc28385c920160a7c84e41bd87e21b8a0ced129225e15fc890418b89f20bfc2748718826b00a4206808b8116017a080c0ad057601ac00782b721ae436408085792046067486d84ff0cae09cc7f6843f019204d445e88b30bf623042a585511176229c0c585170b2d06760de85e905760adc0808579204602b429a8fed087e032445e840d033a4ba43c441bd85760adc08085792046003c86c80ad0c2a434c27c82731fda04d6064843f116a16ec2db88a9256222fa080c2bb001e0adc86c806b21ae02b41a784a106b20b9c16d805f081a0fa47f690db02021c6483f81df0d1e04d4811867d089a1d6a0bdc85f0b7616dc42a92b110d1044e98a81df258d040615d82b721ae43543d2841f21a502b615d800f056e02b42d685af020200ee85584c3033a0adc15d8f5521b201ac86b803b069e15e481184231f5500ee15b82bb21aa052493d873b0dba058c01d804117a502b629a8439047602b207bd00f01ee3dfc0de8fdc815b14d421c81130ca20aec035865909720a0436f80ad001e0adc162833b21b20aec15b90d702d6058c47d89030b6e2412089c47f0589040619d82c4812f05240908518801f025c0bd800f0cfa0ae415b83d907de040427384f5038e0bfc2c741018b42003c0bd809702020fbc2da82b9056e044c86385d5079620c431d85e50b1d044e2d0800f02f6025c08083ef094619f41ec81c90d3e14c408984e483931684007817b012e04041f7867d05720adc1ec82990d2a0a9c08984e50c7610a41e581c7a19e3fac83e90cb02c20442089c5b505720adc27684ef219e3fac83e811f076504061f784a305720adc26c82e109f213f4405869f064e0a5c14c829b03c20a9c2cb81132192431c08090ca82270f2c0e485e28203)))) (q (q (q (ReplayFast.packedGroup 6 0x200c00783cb078e19cc1cf805100620ae4024815d02b205ec0c481a102ea01c40c187ed0256220430a91190cbe443a0c1c2fb0305068644180051279062617d817f030713a41fd8355070e0b520bfc2b9001e3c9c78f865f1e4a1fb407c8f1c82f70ae4434884902ea01c4793865f1e3d05d67ff865f200d057615c8f231ece04d4020884882b30ae47dd8fc31e6e3b7403fc65f00fd039e17180e6829b13b42d186b508ea1782099c2b9020204ac099888110f2140c43f4133857204d4099893b10ce250c4b780050a723c7a099c5b7026504d68018f2300e23efa099c9570a0624ca095d10b2206197c88341018572220c4ba8869127a25c400285031e39039e3c19205025901fe020886880a30fbc00a4031802a0fbc03f801505720adc78683e507d600c408080e700be0d040e7403187d601441c6803081cf0fac028812c80ff005403f83e507d60b8c073810100be0d04089c1cf025904061e3873281cf0ae403f82b7218e003c8688feb219e046c1ec812d20fa0a7c0ef92df219a1cb40058b6d0c7e42a2018c3eb07ca0bec02f85c50686039c8fd84dd075211dc018818d24b604ca07cc61512e9039e1e391f680ff0adc15c801507d601447f590cf02360f6483e81df25be1cbc37b81f480d30ecc83e4061800a21aa028c2ff00a1005615d82b9056e1ebc0308f1b05fe01a41f880510166012400a406985720aec78d811b07b243fc7fd908d03be4b7c39786f70349018617182bb0572018487f90f7056e1ebc87c800f220201fc87e87ed0cbe18544ba867308f601a203fc06110060aec15c8fb71e363fec03890ff211a04b400581df03d621da030c3f107d201fc030401585720aec7fd8fb710060052042d0fb0afe219203fc2b70f5e13b415c82bb1ff60b8c97a824d05aa3c6c1c48341035a3eda030c2b905760fc487c800f220243f432f806105d204c41518187032619d44828869006e254a034c47f05a5018615c82bb21f2440487e865f1ff60a641508203041e19d448f888300c2038445f400f856e022c02987af0572003c15d90fd211a01fc29884fd01ce43fc042926d1e3642cc0ec806905224172034c2bb0572022c02980e721fe423415b87af00fe13f4298808524da42cc0ec82ff09d201a40078847039e1c44126822108f20d240139187094612943728655014a08e2042c2bb0572022c02980e721fe01fc27e853100d2423415b87af21f2003c87e90f7010a03c427886c90a46128c859824d05e2092c78d408585720aec87b80852119039e03f853100a60aec15c808b211a0adc3d790f90b4e069c5c784f121ee021682e815f0ead01fe034805305760ae4045908d056e1ebc87c90fb00fe0fc41718f1b049a13a427890f70b2a04b42bf812111a101fe15b808b00a61ebc007807f09f213a40c582ff24c60aa410885990a5101fe15d82b90116014c87f90fb21f2003c87e90f70fda165420f406d82921462034c05305760ae4045908d001e01a403f90fb02ca01b203fc5a709fe0adc3d786930a62069c03f835b0ff215ec2c9861680db0ae415d8053011601a47fd85a709fe43e41ec90fb1e3601b487b857f0e3e048439787270e561bdc3e38ce10a1a1554309867d0c1207540d2406d856e022c02987af05f613a413b82d480d3132c25e83f300a7022c15c82b70b5a0f941f583ef00a614c427e84e5010a017c1ad806925d60ea403680f91fd642a483e86eb01ce084c325828f22bd03e61ec800f01160fbc02983e507d6021402f806906b614c42d684fd09ca0ae417d815d09e21fb409682d3070e1fe4356867d02b603ec07c8ffc81f703ec4b7893b0a0e234a07dc0fb1192140c46840fb8a12141449c40f985724424088908e81cf07ac15c82b71fd642a43759021044e243a04bc0c9115501b60d087b106b613f4298864b0ff215ec2c9816680d3003c1ce806d05ba01a43c6406d87de07ac04b80530a6216b427e84e5001e02141ce875b0cfa0f941f5805f06b60fbc04582b9056e0f6403687ed0a2e057435690cf20fa056c088406d812e0e741f283eb010a017c029853107de16b4045800f07b201a432c84830a6213f4272875b0cfa18b432c806d048a19ea04bc3ad00a614c42d684fd09ca022c15c82b71fd6057427880f880db13f427282b9056e01b4867911521760574278910920ce0a4c84b406d86b60d9c2a4809701ce076c036833e81cf0ae483a406d857217e448c891d1226223c40984890d4e039c23180910dee10cc203806c812f0ae40ef811107662464487891d1226223c136817509121a9c0fe835701ce1e12034c0530a6216b427e84e5001e0eb41f7808b07b2025c0ae84f100d203e6045800f0572133c8018ffd1efa3f6c2a18fe280d3084c15c810101f603e4884906700d23c9207cc21301f10406887906122064434156909081f70ae484790471dfe01a60a28068812f003c22c808580a614c42d683ef07ca022c15c82b707b2131421b80d10ba211ec8678feb0ca2196433e8213067e03ec854405380a61314068809700a611f423c89ff0572022c15b80851f52003c8668101215206ec0f783d720410406029847b011610dc042878d01f708dc16040978572022c0298437056e02147d48feb07de433c00790cd012e408497583ad08f603ec85482370f1903ee15c82b703b606ec0cd8f0c812f) (ReplayFast.packedGroup 6 0x41a47ed8ef720ca3e5403888830cbe41820d6c3a909ba09320d3c4090b85067e26d82d4830725e42a58952830318bc2a5894c818b218c002893680c3018449f40958a960252000c001018a050400a41478a72239a0a0c3e507d604f40a3811509b605020a3c3eb07ca04f41ac82db0b8a0b4a0a0c3eb07ca04f413a83eb07ca04f40f9831c822b00a40f9831a818b000400a80c501e70ba4171933b09b61d7a062c0c502a60aec0788015057601ac15d816b0eba2362078c0f11eda050c83640f182920ac2062c115002a0aec035811b01e203147b781490206427a078c0150002045c07984f10426003c15d912b045a40e405584a505c60932062c001002a045c07880f3022a084c00782bb028204fc0a4920d1eea08a41168f511e86071405480c5063905060008015022e0aec035872101e613c408a8213001e050411681470afe06047b58f4305fe1ba40554181822e0aec035811b0a321f140b5875d03c63c020a3c8e712ce099c31989708283046c15d8140822b005415d806b0236003c08a913122563dd40a481418a32429209dc00f0a96153c476873511b1045e17d8337039d0456000801502360aec09d811501e6045c3c9814102923d22079c49901e610240db813d05f6073a0a0c11b0f2604ec08a8499000200540a0840908e206dc09e82fb0855050600082bb01e6054c7ee8ef910063e5c03888708277005415d806b0002046c1ac80f102a6045c3c9906f1e9205240b188dd11b209f425a41179eda06fc8364115802a0c7400a82bb00d6000408d800f07b20c9419d8337037a1c8431c8117022a04ec0a081491e763dcc7b7867f07663d3a0a0d1252252402c05e83b3213904ee09d91c90576239c47688e511c618bc2a585472249045e15d892712522494497854b0c5e44947b7892d0292079c46e4115831a27a2074c0411e59037e0208864817b44a433f912a80030adc15d80011fda00040378015057601ac036800f056e0fbc31c8ff70cfe058c0b5890680df003c15b8ff880db0adc7f9404580de0452000c001002a046c00782b705760fbc1f4806b07e2435c86e804500da41fc05e819f20464c540b0806e817b017c15d806b056e435c1a78165262a1cbc3709327007a408c063843b017901b600a82bb00020adc1f7811b20fe0adc15d8f5500d6435c03690d4808b005415d806b056e00041f790d721aa046c0228f550292146483f404580020fbc15b82bb002a131400790dd00d6435c1f883e902ee41fc21890ab05760adc83f90d721aa046c0b1816b0a3223dc0a2853f20a6241400586728003005408d800f056e0aec00090f521b6439c03583e507d643b4022835901be0c7420e844904e240aa06fc2b7057601ac876817701be3d6a022c00f002a0aec15b800121b60fac1f290e721ea0aec15b90db03e601ac876804501d23d6c0bb831d069e1984137902a81d30adc08d80df82921464844404582c24222000c015001e0adc15d83d9000243a486e806b07ca0fac06f80e9056e003c1ec811b002a43a415d90dd07ca0fac03580df03e6017c22d908b056e0aec03590ef1cce39ac96f83b303be0584395872d0d0e1a24258915b19c21cc409c821b0bee051c0a08f5d03fe01143f781770b021e544a085570482259a074c2b7057601ac877908b01d2077c0b0829b0552061c0f688f081d3131408d908b25be077c0b0872b0e5a456c3988139043617dc09f81451eba184c82d8177029e00b426f84db071a149496040df856e06543909293071e05ac383908b11f2214c03ac035084100060008195002a0adc15d806b0e424a4c94a84bd09960e3c1f9816b0cc2060a000c11b056e0aec1ec800100ea435c33f83b320fd029e25c84bd0976126425081810f1102562a7890680eb003c0008639002a0adc1f28075012a112418c839d062e07cc1b3843f02d6037c1c692f50e0e240448388f511f221cc47d88f70d521a0433f840501d211940c4409589c60fac0078095056e134c0b587070366241c47f862f1209025600a809506b210fc0b580df07120c7204ac3eb07ca005402f843f001e0adc1e483a9012a08f423e80a70cfe23044b689791142197c157407580020fac1f2800f0c72005408b835900be07cc03a816b034d01d603a92fe834f00540f9805f0792003c31c82b7087e0254053867f034b1c1c48340a7887e0adc87190270cbe0324053823d117d045e00a83e5105610fc0b580df06461dac18f40df822e037c33f89730a9e255206fc2b701be409a0c1c43f0e0e045e47c8853006a229a03ac48109a50006000801480df1cac8ad85da80d301bc45a4051857204d415c9115001e445c31c822522210126024865f22320a7c84c4049a21e0a7c848403182ea400a00ac01507ca4bd401880490f8a0ba402882b7057200541f780311ea601a40c180411e1901a600a805107d60f94024805f08b60adc15c83ef219e3fac0188f53068e003c8688e431c8e046c1ec854900d21a0483e8f0d03be010408b884910b621742028371031101a615b82b9219e046c034404980a20adc15c801507de433c7f580311ea60d1c00790d12192390c72383671e1a0124020884910b601d419781830a920d6c42e81890d02125443581fb1099062615c860483070adc15c90cf001e434431c81d281cf19fc4354051802a0f9407385c505f6)) (q (ReplayFast.packedGroup 6 0x408a034c08f00220c4c18a8069056e0aec86e920f011a436c037806d014d01be0378886811f0c4c1ae808e814f225c45085eb1139023e26980da811b25b44ae82b7057625a490785eb21b501be15b82bb0086435c01d83f5069e41fc23182b70576393c72582b902ca00f437087f30ab2155c245842f0f6e1b142c090d480d30adc15d90dd0086435c1ae834f09c213fc83f90db02ca01a432d8213011a023c03780c7049d01be0b2806f118222dc2f88b74811f0adc15d90d720fe05940b5888a811b0adc15d90d720fe05940b588fe80df0adc15d806d811e0294811406985760a3434f8745050e229c47f888b11fa0924478403b856e05c415d801106260c541ae837d00be120423c83a51eaa437423f845b007601a40fc806d09a6408a036c2b9056e0aec06488b9116e221c45a8487015e0fdc21783bd0f561eea034c2b705763fb201dc2b7057619442d785a10075004615b82bb001e052c008804301fe02e41ae8313062a08ec036806f21ba0fbc1f284c921ea017c119847f0902076c1e484d321e640b406d80c900d24954455406d8296044415d82b7008603fc05c835d062601b416d8011014e19fc09d90db07d206f4046817108fe050c317865f12ce43642bf80b121a5050e475897112d6153431a8905226e24b209dc2b707de0f9402f8ff708fe12041e484d321e204ec815406d801e0adc15d806d21de435c1f2805f08fe12041e484d321d6409c09dc0db0cbe049606488be817303fc15d82b700860044053814b001e02e403690ef21ae0fac1f783e500be43b436784790f6a0c2411940b981fe0aec15b8043002219f4053814b001e04942be80b90276437433f90db07d2079c36780b5030504ee00881250a96153447c80a705760adc021857d017203fc0a5800f07d60f940bb805f0d9e44dc2408479124a1ed4054809c824b0aec15b80430022029c092855111c64b2c4a74125814e0444192868a81ff0aec15b804300220444053814b0002003c192836706fa0e141c38389024a079c07f806f21de437484583ef21ea04ec2a2894f0fca154489f927282770adc2a5885d119a24c40038f18824b000415c88c311ce238c46f80b9092604ea07fc339070e0df415d82b70086004433e80a701fe049405c80910a9615343188925226e23e209dc3570f2e2f92092c14b05760adc021806d210a435c1f790ed03be029c2ff40ff86720e241c3838506fa0aec15b80430022029c0a5800112e2239c4688939129e21943188007125244dc48085511e2502e6473813b11c502d6317818112cd02460c18970811b0e1c96586cf00be239423f862f11d500763f680fa80230044251800f014e052c15b82bb00861c0c1998639052e0a6c1f483ef02ee435c83f815502c22362008c0a7056e0aec476801112e6010c9654011814e23b400088d7056e0aec0218011062603fc4aa893f0a0e0db415b801d10d6001c17b876110022f9401a8095118206143aa40118022003c05388ed03ce25e400088d70222052c15b82bb12da0074230886b06f60c8c16d893f0476001c283895b05ee0ff43bf87470776197c78c401185760adc0218001001e029c476814b09b60c5418b895512da12240d2896d03ce25e415c8a9f030a22840468011012224bc13e816e8123095c2308091016a049405c4111814e0aec15b814b0086003c86a83ef0c7243a487190e70cfe23b41f583e502ee3d5c788801d008221aa053c2bb056e04fc0a58001014e136c088814502860424829414382960adc053811109b604fc00083eb07ca05dc08487d08223029c26d82bb056e04fc0a5800121aa0fac1f281771eae050c0849056814f029c1748322814f052c05382bb056e010c00783d908e606ac86b90dd20fe43540b081491eaa0ce47f681bd0222436a0d5c0ff0626107415d82b70086052c00786bb07ca11240bb81ab0292439c874908321c609e481241ab856e3d6c79f8f5d1eb209e47a541118cfe04420a5c33700b5042e15c810b02fe048484b81eb1fc641d430a81db1239042e15c8f2302424252078c2b9119e2354469886f0b6e04d2062c12121190236937815280d703940c440618f8203c202dc2e30043000415c82bb0296102423c802100b60cf42e281bd21ee423487f8ffb03be018407d92fb1236244428388c680c30ae415d8ffb21fe42340ef92cd0d8e0a6c15481ed02be23c202dc14b08f20d240108325057601ac2ca84090b8a0aec0358001056603ec10a87a302a603c446188df0a0e239a010c14b08f2102402f84a509460b3c2b581b7064a000400782bb07b2171427c8b7f037a1f842be8b450c26016c19e87c30042042c0a9859909c60a6c15182a90bae07b42e9825d0d5606ac11f80f111122374046825080b70ae415d910121f2423478d90ff1ff6077c02d85f7018a0184406862f0ac1042e00082610212042c0aa82a9032214a417c84f70ba6498a0a5d20503961e0c00081e9175e2b740d682b90576417487c90f7211a3d7c08f814b02a6230a0f4c1cb0f06003c15c82bb07b20d0c16b81bd09ba13b40f483a920ba43dc84690ff21fa3fec28a829e83d3126422783e50d9d072e0a081ca83a7138c1d441cba40a0cec3c181cb0d9e08ac26d82d683971034000800f057601ac0de86390b2a03ec8918f2920d64474890909b0cfe047446b41bf8572) (ReplayFast.packedGroup 6 0x59486a801f00823c3a046c71f024248f2036c2b70576002c02190d70076004483f8bd302ca01b400582b7057600ec0088bd305de13e45e6804321ae0e1c1c4833921aa02347aa403d856e0aec005804321ae00ec008803d070a0e1c1c4833905de43547aa84f9179a2f4c046c57f01bd00f623c82b70576002c02190d70076004483f816517a600f4036c2b70576435486b907f05de13e45e685950afe048448088d100d7061c234403d88220f4a005c03b00220c9415b82bb067a0cdc02180d50b2a002c16482ef09be13fc191804b00d201ac09e81d1093e110c222803d00da024c15d819d011a255433f80bd0afe448a046c54b006a2302036c85d10ca152c435403d85763dbc81d900d01d200f2035c2ef09be0c8c034804b09fe0aec15b804301aa165425d83cd082601b415d816b056602e4035808d03c2253c01b890080d30f0c0f9400b80760044057800b087a0e92005c01100760cf405780d505760adc0218337064a002c242859505760acc025816b00d602a424f84ab00d102a615d80930afe3cac84e8f6d02c2078a049c94f117600d4432406b857644947b78f2d213e0524090810280d325b44ad896512aa25cc435845d07ee0dbc354809501d60622005c011007602bc035849f06460cdc008803b019a0cf415d82b7008603542ca80af00d6127c19282b30152012c33e82cb0676137c2718535012601a43088607050a090c0f2800b03ed01a6271806903ee14b48a340698cfa03fc2ee8069016a02da035c011007602bc33e84ad08860c5c25d8485066e0aec15b804301aa165419d833d064a0acc02580a900d6039c07f809383ce19e4131920c80d719f42f484ff0ed20c2c07f86a301da024c42f885d10ca213423383f706da152c03540938d460aec0758093129e25241bd846707ee1fda07fc2bb012221a40748f6e81cf03b407389490126217a073c0ed08ce0fdc073409381d600d445a88bb08ce0fdc04940ed90c2252c01a88b681cf03b44a7885d01d6039a076c0ed10ca2134072809281db03ac01a88bb01cf0aec0ce8093129617c42f5891325f62542049c6a306da024a066c2ef09b20b5a057c13d01da0bbc26c92ee8127124c2a58188809b02bc15c82bb110e228444c889f019a1ef201ec0c9109900ee189801106ba013401d803d027900ee189804d002204bc01d862d06ba0aec15b804301ce130c05f869701263fcc7f38ff70cfe07ac7f081d9124102fe27f85a90cee17ca049c12f056e0e942098415012642b405f8f1281cf0c4c026835d06fa004402f80c788f20e9205fc2b7075a0f148758fb1210a06ec0eb819a812718b415b869703d6023c8448f171f6a42bc0eb82c6811f19fc05389650bde248203fc0430e0d013601d862d06ba0aec15b8043062a0c4c1be807f027a05c402f90d720fe3d5423f816517a6012c020804d10a621a4199862f10d501fe01d835d05760adc0218313002201fc86b907f02ca0adc15d90d706fa0c9486a808f21a60c045e980930e421f2c5a2885311ea001c4624093856e0aec869830121aa435c1fa84c30c5a18dc86c86730cbe25ac4828963127a25c4199848706ee25e417a867f07be1df2047c62d069e140490c857f0f4a1fac4b389010fc60ccc2a0862f12e501fe261803b0c5a0d7415d82b700860c541be834f067a03b404787a5009602c427887830eb210541e68673016e024c27f91cd00fe02e415d80bf008206847b6865f1ee102fe7958f011dce1a4478540b990ca2164281886680ff0aec88d8f6b1e5201fc88f4093816e18b415d869701263dac79491210082039a049c0fb0236024a05bc2bb224a3cb4896807f1edd024e31682bb016e428c8508093213902de15d8165262a1cac6708559243202f2047c64d031500ee1ae82bb056e010c189837d002200ec19e80ed027a00f40478783240a02c61a782bb0f4a02a47b5911d21363ca48358165008204744a340a9825a012c05b82bb009604b40548f2b213a02c47b640b785763cb484f8f6f01630104090884e81530aec3a8857f0a2a2342047c011062600ec1ae813d007a0aec15b8043062a0df41a78413059e0f340c582eb0f4a023c809912b2262429489180690d224734861408f85760adc021803b06fa0d7409e841303161e9417583cd059e004418980ed007a0cec19e834f064a02dc368865701b602fc0f5806d011e067405381c7039242fc8049037054a426a053c97712c217c448e408f8576259c45d895f1236092444d408d92ee240c2a6896e80df4834350825880db0aec34f8299053604c407d82b280d30aec8959131224644d420f9132807b0f0c1d2403b85760adc0218313069e004401d812f007a157487790b11ff2422c15b82a503ae40b45ba875322bd00f62ae816321dd00ee01d82bb056e010c86b90dd00d2058c261806d0cfa0adc15d804321ae0d3c2ac87f30dc200f481193271fd900f61a782b70576010c86b806d0cfa15643f986e1007a031c189808d015501b615b82bb0086435c18a831300de01b4046c2b70576084c11b90ab02c61f5415b82bb0b0d01be18a8313084a01b632a82690e3501a60348313056e0aec02190d7069e01b405480a50426031c346406d856e0aec811878100da03247f6406d862601bc45c4069862600ec15b82bb06ba023c034841b1fda134c5e98fab0506))) (q (q (ReplayFast.packedGroup 6 0x1403a837d06820e141c3838901aa0bbc87c90f709fa02cc042401f80160ae415d800500ea00040108341070e0e245bf90f71e3602cc00ac0c5109d001603a8005002a0e1402d8096802b005403a800b0572007c00083ef00420d041c3838916fe009c7b387ed0071009e27683cb0159007e00a800500ea002c15c92db048e01fc01f9117059e0f0c00f80270b6204bc008829d06820e1c1c480d51ece183401cd1071e46010405c40278572445484a87712171007e2d486bb06fa1ae200ac00500ea007c04b8014803f000400f4015802a06642da800500ea002c15c92db00fe00fc1d682cf078600e405786b908820f3c27082ef03d61ff425480ab014a097410980fd004e01bc0df808703720c0c1ed8174807301d40058005007e0b3c03f92db002a06642da82b906fa0d041c3838901aa1aec17786730c3613f40ac87fd02f604040f58175025603ec08d806b009200e443d803710e500e615c807100ca3bfc7928f2105163c9a00ac5b5000a01d400582b9009a005496d807f012e00fc1e180a9097a0df41c3838901aa1aec33982bf25ea04040ba80b50eca04c414d80e1007a00e205ad0bd0cbe42d2054c0750016001401f807f0572004483a8fa7015e11041e790bb03d63c243fe8fe900e2077c43b409780fe0e1416482fd0bb20e92026c0750572002c0268005003e01fc2da8097002242d204bc07500160ae4265837d070a0e1c06a86bb0c4a03ec881401f8b6a01d400582b9001e0fbc010801f070a0e1c5bf87ed01f604aa026c5b500ea002c15c804d0152003c1f78021070a0e1c5bf87ed012d02a6002807500160ae496d807f007e42f416782c9025e004414e838701aa1aec30d809781f6442a026c5b5000a01d4005862d0cbe007c03f8673007e0b3c164804d06fa0e1c1c480d50d76186c3fe8100809b01d40058005007e01fc15c80af002211041e79075217607ac7f481df123d00fe03f83a5074e110426e80ad25de017a00fc5b500ea002c1f78021098a0e141c383890ce624f45bf8869003e05fa010c05b00e9001603a800500420e1402d4021801601d4002843f07de000400782b9004213141c38b7f0b1e1fb433980fb20623ff40958124800b01d4005803f06fa001402380b5095d00160058075007e0df400284e905fe13e412380b500fe12bc1a59205044601e409780ef0ffa025c31382a90542084402786290f1614a496584b30099025e0c58074809b0ae404b90351f8201347b44005801601d401f837d000a02d41b284bb0105029e15c90050012029a002c03f05be001201ec2b9016e02a430a803c815302a44b040b79e3a01c47dc4009a00a3ff430a9002800b00fc1be800b00ea0ae412380b506ca12bc1a584bb094e04bc31281eb000a221443b886d10fa17c40339004800b01d4123800b057204d40048004816b0df41b180af00fe484a002c00b057240147fe8fe31dca048430a893b11a600143898866807f002c03a82b901aa02d412386bb05de033426c84e109fa0f0c30d83ab01060f8c01c8135001240147fe8fe31dca4004090861502ca240c03588d280130ae4004803d9e4a01c47e04009801222dc45e80b70bd607ac46082870fad002615c80c900c63bb480c9031126a002414f403990f621b401f8039109200f443940b580ea0354178838505960b2417e80730169025e0f580c7012e077c455891700c621da04bc2b920ea40640ed8096818f07ac15c8fe9200e40047f180bd83b20a2a05bc06500c622aa05ac4c700ea002c123807f074e0e9490984e109c616a424e81eb0c36023e15c86730d921654047911522264464887865f0121023e15c80930122023c09590bd2132445c1258f268127441479090b72222092c849407581260df403a4093812601d600582b705720aec862807500fe0d12049c2b9056e002c03a907d0576431425e83850d760bbc86784fd1fd6077c8658165012647bc1df88f081270adc00582b900ea0e1417784f9218e13f48658389070e024c2bf90c880eb002c15c82b7057643147f583ef219e0f647d480b506fa0e2483e807509ae20a47868071007e212203ac1df1226215c01b8074816b002c15c82b7057643141f283450d9e116c23c82e905c60ae415b82bb218a0fbc8678feb0f6a42a40ed800f21a2390c723907d03d62444489891512320a2c1b583fd09120622057c479072502a603188bc80e70304039407f88e6031a01dc0fb007501b6038886e807704ac080401f800e2352008c12f098e11041c9400b80160adc15d807f00da004401d801f173e0364097843d098e109c2d88025056e0aec47c88fd114e23d424883f906d600d4429838903e61f4c20988731206018c1f087b302fa0bd42818b451201023633f890680db009401d8011003e15745cf800b056e027404482b7057601fc479403f90da00d443d403d87120eba012c2bb056e010c0b5401f85760adc021816b00da00f415b82bb0016010c86b803b0022392c00f870711f623e447e88ff06a60c1c7f68bd300e221cc20c8082803f007c15b800b057600ec86a806d070a010c86b907f02ca23e44298035114e127c09b8bcd0b2a15fc480401f856e002c15d801f21aa01b41c282f10086435c83f802502c223640a29053007e2f4c15b82bb009e023409390d2803f0adc00582bb1eaa010c86b907f064a) (ReplayFast.packedGroup 6 0xcc06e4035801a0aec03088d8804f007415b82bb004a437402190d7001a00147f6907f02d601dc855802721b600d433f835d120e127418e402797a60adc15d8fed001a16ac2b88045118a0824013404597a60adc15d8fed001a047482981c3004f3eac0408026806b0adc15d90dd21ae003486d8697011900960028535063e0094002866501160aec15b8043003a0d3c1ae82df05a6435c15b82bb2046393c725800d000a0ae406d8fed01924c9c45888b7116a1b74370846507ee1cec3f981390aae15641b9853d091e082a012c2bb056e010c0b58535000a0c8418f849b082a0034439808b11fa0d741ac87a90cca007415b82bb05d6036c45380631fda073c3a680f6803b00140da803505760adc021802508f600740b68678803b00d440380050cc2007403481c10f22097c13d823e804b0014330801d004a01a4006802505760adc02180050cc200d4482804506b20d7417488fd11ee11ac352812f01b210d418c81f3114e02fc3d483f50826105407284910d2e23d44818873009a241a034c00d056e02741174045806a0014022839d06390116002800d004a2414330801d05760adc0218045087a0c72022c005001a23dc47c836908d61a9415c82b700e2240403688d90a7e095472b90e9204a0cc48418795045a15a402288f303aa07c40bc808900d2038c3f781dd21cd01c6002800d11ee0adc29c90e9204a438c04a822d00d223ca036c38b03220bbc27c8596806b0aec15b804302d60aec15b8043000a007433081b500da10f4038807f083a0c6403a80db001a23dc47c88a7120a14fc29c88d912024b241c7803510a501fe00682b70c3e1dbc0b6826311e6070404e4071800a01c418f407d8a7a240203ac00d056e43a481280991fe101c6002806d0cc206d400e82b706b207cc1f284c7013a00140da806d05760adc021835903e619841f284c7001a02240b588f280db00140e9832080d30a0434e404d8bd6018c1b8807c807f13b41e5824701360b42019c005006600fc29d853f128100fe00289450a7a25c2019c00511d6051c47040218572423c7dc905f1e3a3ff408e806c80330b6426e83a68027004c42d884b00322142006c1630019007601b8020801b0ae415b800d003a057c83e401d801a007415b8706803b0aec15b8042802b13842718574801b003415c82bb002a0aec15b80430eba0036006815b0016001415c80370042007417d803309b2136c26e84f109da0b341d383a901a200041f583ef05b60c2c02f86250aea016c8824033803a0bec1788005006e0084006815b00160ae4019824700de013441383c700be01a40e8829d074215dc06591052222444c7909093007e4002034c2b90cd201a2026c00502b6002c00e82fb006601bc01b8021001a0ae4035804c80df091c17d80370eda18ac27f85a9040e0b6430881d10cd101ae002800b05e20bec0198247006e008415c806b078e017c03784ff0b52181c24e866880df0f1c02f83ad00d2074414e857720c644448898fbd0a86424a034c12f00d20d8c5ce86ac80d7001416c40698126444a02dc083037e03c41888123034500ce00283eb034e0b6200ec00505aa00140e78037004200340ad800b0572136426d84dd09da0b4c096805b006615d417786bb003a4412019c2b907060d6c019911080b70f1c2e286cd0d7209ac177403787860bf41694021804200a408a81f306ba028a010c14109c60e9c0cf82fb00d20eaa006c00b056e0aec00680210086050401b87a5097e0bba01bc4df00521652010c00d00160ae4010815f212500ce15c91051e42424c090900120c604b4149884f216e00cc01b88a3119a12a43cc80e0807f077c10f4021857200fc0ca8021009b057c847403f968a13f40ad80050572167491082d5039e12f41c083ff025a0bbc29b80211ffa02dc3604039832216740e7826502a100865a2815b000a0ae400f8191032e1f04010803902460484823403982be3bfa010c0050572232c42788c3002e190200fcb45040a13f400282b90b3a488416982d5039e131425e84cb0702136c1ff80830af60bbc35d800f04421894339869b05021e3c055810b018600c446a400d85720aec006801582be4232006c2bb056e010c3ae400ba54e001615c82bb00160014846815f00160ae415d8005001a01d400f884708f23fec78d80d50042005487d836300be10543278fb7019e009e0388872802b002c002800d00ea007c4238479004203542a483650976129c00a86d50abe0f5200ac01f00ea002c15c82bb000a003406a80210a920d2c2578ffb211a0d3c93982ab0e5640bc8ad883301550036002800b05720aec87b8075001a0d0c87c8015004e046c846812d007213f428d815f0206240409f853b241a02ec4824039800a002c15c82bb21ee005487c908d21f605942bf816b1201009e002800b05720aec846800b05720aec00290f91e36031415c800b0576001403a815f02061d5c09f87c120b9005615c800b0576001478d90f7004248843638195211a03140af88c4801b0ae400582bb000a3c6c87b87630166005438a800c802b002c15c82bb000a0052006c0270236001400582b9057643dc1788f1b0166003436b872f0f7e4232013c763000a002c059886505720aec87b807510b202e4283884f025a08442788783026208540c6810c8043007c00582b90576)) (q (ReplayFast.packedGroup 6 0x3400282b9006e0044003856707de091c0418009097a0bec35d81cf05a60d6c005862b042a081c14c82a908be03840b78013065223ba004c01b000e16a41f78005006e0024023805d074d002600d800707de159c00282d905aa01bc0114007800a006c01b8009002a171416c8005003600dc00480150b8a209c1f5805f000e003c31c80170006004404182b909ba13b427485d100a218942ca847502fe03c40df8123220a04ac04840158012003c1ec8005003600dc00180110106001c15c84c505f6073c00c84ed09d2005200cc2fb000a0b5200ac0510ce61894010817f037e0054091804911a9002600b800500120bec65a82ee8013001400d8011006e020c95382470c4a001c2ca816b0006003415c88c51206240443980090a0a02da00bc0070006203c002801b006e000c0088083057200fc00b800f07d60b6c339805f07060e045bf86250075005e002801b007e00dc0018007254e1894005805f00f212bc2c184a9025e001400d8037254e189400180110106001c00681eb014e004c3d1826125b2073414c816f11fa21cc03188a68027100c00182b9010e0084188832b07b641940dd904c80170014953801b006e000c008808305f60e040e780fb0041001e002801b006e002c187801d00320074002801b006e13f417782fb0d9a4a9c123862500160044001800d057219cc0098007002e23144828903120214140954017803a004427e82ef059a004c13087c1000a006c01b82fb0016017c2608185244a00ac0b3878b04fa035c22080aa8027001400e92a70036091c01b862509fa0bbc17d82cd075a000c00880830a92008400b806b0a5e007427e82ef000a000c00d80110a9200dc95382470c4a020c01082cd075a0bec00b806b0982004c35592890059005e001800d000a0ae45a2859d0d8e16240cb88f710a6236400b8156803b001400d803700060044041800b07d6017c17d835b039e081495382d308560b543128021075a0ffc07d8b450b26007c0b3829704fa004c055878a8027000c00282b900562ee400981568017001400d83c7104e13140018011006e007423680c108ea034c00585730aca2dfc0418021004a091c312805a804b00445bf8005003611b423a84c5006e03041e3800305b60534312813280170014413801b002200dc006800b118a23ec445831100b20154477876710e50076002801b078e209c0088037001a020c00e800b118a21cc47d831100aa015c44588ef08ee1ed42f08086803b006c1e384c50972001401b801d254e01cc24683a2803b006c1e384c509720014007848d254e0e8a008c005254e04b400d8005006e00049538247057e073c41382fb004600441c685c10006003415c815d0a3623f448188730012019400e81eb11e1008e27f85a90c0e1694334401d800a073c17d801b006e209c1e3805f0b8200049538247057e000c0068765052a204401e818710e5005600182b9001200c44ba4011800a00049538827003600dc12381cf05f60f1c1c6805f05e20afc001802d078200ac0c6878b00724b6c00884410d720b7c1e782e509c604c428d81eb0532005434c808e8037000c15c82bb056e1ebc002801b1e3643e400e92a721ed007600182b905760adc3d7800d018a008c82e87c1027e040c846401b80060adc3d7800500364a9c17d91d700060ae415d801d21f1008e33791bf20b10076002800305720aec15b87af254e046c006908d0a36040c03e88f68037001400182b70f5e4a9c0894013800a004a003d2bd039d000e00280270036000c025804f0326008c26c84df00f62062001c007000a009c00d82bb056e010c00680250006000406a816b025a23c40e7882705fa003415d82b700861144480800111fa23e400e800525ea0c7443985a500ca02548064003804a009c15d82b700860034034816b10a62314001801d02a600d2001c00d05760adc021816b004e0074079858b01aa01b43fe800310e500960148007000a009c00d802505760adc021801d06ba0b7c17592a70b2a073c0cf82d505a604b4058832109ba0ad4017814f013e158c20981af01f642fc88e909b017a4482014c01d05760094002802700360adc021800d1e6600a47ba804b008205ac429402985760adc021801d004a44c40038005004e006c00680f3005e4a9c89581b322461654019857f1202246c4af8185202605bc03382891175006e17d8044800f009c002801b039e13c400384df021e1b9c030806880370aec15b804302d6009c00e800d0576001c26c84df09f2043c014812d00962314429806d00823d3c0908f6a800f0aec15b804302d60134006885300c2231403480270576007400292a700da001c00188f510e60bf400d406d9e023ca408f8ef880d3009c15d82b7008600740068005104e1f0408b87a3254e05ac2cd8215179223144298901120621cc28280031e510186013802505760adc021800d000a05a410188f710a60dd49538131025a05cc0c680f5104e483446c8807002e0cd4482404d804e00140118203071a064c0e781288047009c15d82b7008600140b5802300961b9c022c19f0051008e01380f3168a001495382bb056e010c00e800d118a240401188f9063a162c177841105f61f6c0e8818f012a1f04196906e80472d140068901004e03cc47e8025000a0adc1ac82df043223d401181b307f2) (q (ReplayFast.packedGroup 3 0xfbc86490d1219e05148288107219a0414084865f038a028427587d901f2431a005c01b056e0ae40028003000e42a42d884c720fa0eb4786857103623fac7d4866d0dda1bbc89f915b0f0d001e15b8003000a0ae483e800d056e000c00282b90016001c3ea400b856e000c00282b90036089c114902121a2014c96d4009801a04e439c918f05720adc00180050012414415c82b70006001483e927d1e19002600681390e7644fc15c82b70006001400d800920fa04640ea8feb24e6075c86790a909fe16a426381a90ac60de2004d13f05720adc0018005003600341f790cf1fd649cc83e400783ae3faa002c01b0006) (ReplayFast.packedGroup 0 0x22d60adc00180050572002409f801b000e42a4005800f0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32533 : (runProg 6 (evenMask 217) (s32533,get4 s32533 0) p32533).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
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
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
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
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4283 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4287 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 44] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 44] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 44] [32] 0 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [28, 37] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [28, 38] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 44] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 44] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 44] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4695 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4699 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [44, 61] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [44, 62] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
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
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [15] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [63] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 53] [15] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 60] [15] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 60] [63] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [15] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [15] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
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
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h7 h9 h21 h35 h50 h51 h53 h57 h67 h74 h85 h99 h118
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u68 := (R u99 (R u67 (R u65 Z118 65) 67) 99)
  have u71 := (R u99 (R u67 (R u65 Z127 65) 67) 99)
  have u75 := (R u99 (R u67 (R u65 Z129 65) 67) 99)
  have u83 := (R u99 (R u67 (R u65 Z130 65) 67) 99)
  have u5 := (R u21 (R u7 (R u1 Z206 1) 7) 21)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have good : Claims4 f s32533 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u17 17),Z3831,(R Z7373 u75 75),(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u17 17)⟩,⟨(R u96 Z1440 96),Z4876,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2255 48),Z5506,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3037,(R Z6406 u83 83),Z3037,Z3037⟩⟩,⟨⟨(R (R (R Z612 u68 68) u74 74) u75 75),Z4111,(R Z7591 u83 83),(R (R (R Z612 u68 68) u74 74) u75 75)⟩,⟨(R u96 Z1602 96),Z5068,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2389 112),Z5723,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3223,Z6622,Z3223,Z3223⟩⟩,⟨⟨Z922,Z4407,Z7802,Z922⟩,⟨(R u99 Z1852 99),Z5227,(R u99 Z1852 99),(R u99 Z1852 99)⟩,⟨Z2628,(R Z5887 u74 74),Z2628,Z2628⟩,⟨Z3437,(R (R Z6811 u68 68) u83 83),Z3437,Z3437⟩⟩,⟨⟨(R u32 Z1219 32),Z4736,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2064 112),Z5357,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2843,(R Z6220 u74 74),Z2843,Z2843⟩,⟨Z3654,(R (R Z7182 u74 74) u75 75),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z3863,Z7445,(R (R Z272 u2 2) u5 5)⟩,⟨(R u21 Z1480 21),Z4924,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨Z2304,Z5548,Z2304,Z2304⟩,⟨Z3086,(R Z6448 u83 83),Z3086,Z3086⟩⟩,⟨⟨Z660,Z4187,(R Z7615 u83 83),Z660⟩,⟨(R u96 Z1648 96),Z5104,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2432 112),Z5757,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3264,Z6662,Z3264,Z3264⟩⟩,⟨⟨Z999,Z4511,Z7821,Z999⟩,⟨(R (R Z1922 u69 69) u97 97),Z5247,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨Z2673,(R Z6000 u68 68),Z2673,Z2673⟩,⟨Z3493,(R Z6859 u68 68),Z3493,Z3493⟩⟩,⟨⟨Z1281,Z4760,Z1281,Z1281⟩,⟨Z2115,Z5401,Z2115,Z2115⟩,⟨(R u113 Z2924 113),(R Z6272 u75 75),(R u113 Z2924 113),(R u113 Z2924 113)⟩,⟨Z3701,(R (R Z7220 u74 74) u83 83),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u7 Z354 7),Z3883,Z7486,(R u7 Z354 7)⟩,⟨(R Z1517 u85 85),Z4959,(R Z1517 u85 85),(R Z1517 u85 85)⟩,⟨Z2334,Z5580,Z2334,Z2334⟩,⟨Z3139,Z6532,Z3139,Z3139⟩⟩,⟨⟨(R Z720 u74 74),Z4251,(R Z7713 u118 118),(R Z720 u74 74)⟩,⟨(R Z1734 u2 2),Z5142,(R Z1734 u2 2),(R Z1734 u2 2)⟩,⟨(R u112 Z2476 112),Z5807,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3325,Z6694,Z3325,Z3325⟩⟩,⟨⟨(R u21 Z1099 21),Z4607,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨Z1963,Z5277,Z1963,Z1963⟩,⟨(R (R Z2755 u50 50) u53 53),Z6046,(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩,⟨Z3524,Z6938,Z3524,Z3524⟩⟩,⟨⟨Z1333,Z4779,Z1333,Z1333⟩,⟨Z2162,Z5441,Z2162,Z2162⟩,⟨(R (R Z2968 u50 50) u57 57),Z6320,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩,⟨Z3756,(R Z7270 u74 74),Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z518,Z4027,(R Z7541 u118 118),Z518⟩,⟨(R u96 Z1556 96),Z5001,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2351 48),Z5658,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3165,Z6560,Z3165,Z3165⟩⟩,⟨⟨(R (R Z775 u71 71) u75 75),Z4335,Z7757,(R (R Z775 u71 71) u75 75)⟩,⟨(R u99 Z1799 99),Z5193,(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R u113 Z2512 113),Z5836,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3388,(R (R Z6762 u68 68) u74 74),Z3388,Z3388⟩⟩,⟨⟨(R u21 Z1161 21),Z4683,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨Z2017,Z5307,Z2017,Z2017⟩,⟨Z2821,(R Z6174 u74 74),Z2821,Z2821⟩,⟨Z3613,Z7010,Z3613,Z3613⟩⟩,⟨⟨Z1383,Z4814,Z1383,Z1383⟩,⟨(R Z2211 u35 35),Z5478,(R Z2211 u35 35),(R Z2211 u35 35)⟩,⟨Z2995,Z6364,Z2995,Z2995⟩,⟨Z3800,(R (R Z7322 u75 75) u83 83),Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z3849,(R Z7377 u75 75),Z161⟩,⟨(R u96 Z1450 96),Z4896,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2269 112),Z5524,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3047,(R Z6420 u83 83),Z3047,Z3047⟩⟩,⟨⟨(R (R Z617 u68 68) u74 74),Z4131,(R Z7595 u83 83),(R (R Z617 u68 68) u74 74)⟩,⟨(R u96 Z1606 96),Z5072,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2403 48),Z5731,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3229,Z6632,Z3229,Z3229⟩⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z4423,Z7806,(R (R Z932 u66 66) u81 81)⟩,⟨Z1873,Z5232,Z1873,Z1873⟩,⟨Z2648,Z5938,Z2648,Z2648⟩,⟨Z3446,(R Z6831 u68 68),Z3446,Z3446⟩⟩,⟨⟨(R u96 Z1235 96),Z4744,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2071 112),Z5371,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2864,(R Z6228 u74 74),Z2864,Z2864⟩,⟨Z3663,(R Z7192 u74 74),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z3869,Z7450,(R (R Z294 u66 66) u69 69)⟩,⟨(R u21 Z1484 21),Z4932,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨Z2312,Z5562,Z2312,Z2312⟩,⟨Z3103,Z6508,Z3103,Z3103⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z4203,Z7689,(R (R Z669 u69 69) u73 73)⟩,⟨(R u96 Z1652 96),Z5116,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2436 112),Z5770,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z6670,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R (R Z1036 u68 68) u83 83),Z4539,(R Z7825 u118 118),(R (R Z1036 u68 68) u83 83)⟩,⟨Z1931,Z5255,Z1931,Z1931⟩,⟨Z2677,(R Z6008 u68 68),Z2677,Z2677⟩,⟨Z3500,(R Z6863 u68 68),Z3500,Z3500⟩⟩,⟨⟨(R Z1302 u81 81),Z4764,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨(R (R Z2134 u73 73) u97 97),Z5412,(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨(R u113 Z2933 113),(R Z6280 u75 75),(R u113 Z2933 113),(R u113 Z2933 113)⟩,⟨Z3708,(R Z7249 u74 74),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R (R Z400 u68 68) u71 71),Z3975,(R Z7494 u83 83),(R (R Z400 u68 68) u71 71)⟩,⟨(R u32 Z1521 32),Z4973,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2339,Z5585,Z2339,Z2339⟩,⟨Z3146,Z6540,Z3146,Z3146⟩⟩,⟨⟨(R u7 Z735 7),Z4275,(R Z7743 u118 118),(R u7 Z735 7)⟩,⟨Z1749,Z5146,Z1749,Z1749⟩,⟨(R u112 Z2480 112),Z5812,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3331,Z6704,Z3331,Z3331⟩⟩,⟨⟨(R u21 Z1105 21),Z4623,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R Z1974 u118 118),Z5287,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2787,Z6062,Z2787,Z2787⟩,⟨Z3553,Z6952,Z3553,Z3553⟩⟩,⟨⟨(R Z1354 u74 74),Z4785,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨Z2168,Z5456,Z2168,Z2168⟩,⟨Z2979,(R Z6330 u118 118),Z2979,Z2979⟩,⟨Z3761,(R Z7275 u74 74),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R (R Z533 u3 3) u9 9),Z4043,Z7545,(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1561 96),Z5043,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2361 48),Z5686,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3180,Z6566,Z3180,Z3180⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4359,(R Z7762 u118 118),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u99 (R u67 Z1809 67) 99),Z5202,(R u99 (R u67 Z1809 67) 99),(R u99 (R u67 Z1809 67) 99)⟩,⟨(R u113 Z2551 113),Z5848,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3397,(R (R Z6777 u68 68) u75 75),Z3397,Z3397⟩⟩,⟨⟨(R (R Z1196 u83 83) u85 85),Z4699,(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,⟨(R u48 Z2032 48),Z5312,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2828,(R (R Z6184 u74 74) u83 83),Z2828,Z2828⟩,⟨Z3617,Z7014,Z3617,Z3617⟩⟩,⟨⟨(R Z1409 u75 75),Z4822,(R Z1409 u75 75),(R Z1409 u75 75)⟩,⟨(R u99 Z2223 99),Z5486,(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨Z2999,Z6376,Z2999,Z2999⟩,⟨Z3816,(R Z7345 u75 75),Z3816,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨Z247,Z3855,(R Z7381 u75 75),Z247⟩,⟨(R u96 Z1457 96),Z4904,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2279 112),Z5530,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3051,(R Z6428 u83 83),Z3051,Z3051⟩⟩,⟨⟨Z628,Z4147,(R (R Z7607 u83 83) u118 118),Z628⟩,⟨(R u32 Z1629 32),Z5083,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2408 48),Z5743,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3236,Z6640,Z3236,Z3236⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z4475,Z7812,(R (R Z957 u3 3) u17 17)⟩,⟨(R (R Z1897 u5 5) u53 53),Z5238,(R (R Z1897 u5 5) u53 53),(R (R Z1897 u5 5) u53 53)⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z5954 u68 68),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3455,(R (R Z6843 u68 68) u118 118),Z3455,Z3455⟩⟩,⟨⟨(R u96 Z1242 96),Z4749,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2083,Z5381,Z2083,Z2083⟩,⟨Z2873,(R (R Z6242 u75 75) u83 83),Z2873,Z2873⟩,⟨Z3675,(R (R Z7202 u74 74) u83 83),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3874,Z7462,(R Z299 u66 66)⟩,⟨Z1499,Z4936,Z1499,Z1499⟩,⟨Z2318,Z5569,Z2318,Z2318⟩,⟨Z3109,(R Z6516 u118 118),Z3109,Z3109⟩⟩,⟨⟨Z677,Z4219,Z7696,Z677⟩,⟨(R u96 Z1656 96),Z5125,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2458 48),Z5785,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z6678 u118 118),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R (R Z1040 u68 68) u83 83),Z4559,Z7829,(R (R Z1040 u68 68) u83 83)⟩,⟨Z1945,Z5260,Z1945,Z1945⟩,⟨(R u113 Z2718 113),(R Z6018 u68 68),(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3506,(R Z6867 u68 68),Z3506,Z3506⟩⟩,⟨⟨Z1307,Z4768,Z1307,Z1307⟩,⟨Z2142,Z5422,Z2142,Z2142⟩,⟨(R u113 Z2939 113),(R Z6292 u75 75),(R u113 Z2939 113),(R u113 Z2939 113)⟩,⟨Z3719,(R Z7253 u74 74),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R Z405 u68 68),Z3991,Z7523,(R Z405 u68 68)⟩,⟨(R u32 Z1532 32),Z4984,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2343,Z5603,Z2343,Z2343⟩,⟨Z3152,Z6544,Z3152,Z3152⟩⟩,⟨⟨(R u7 Z741 7),Z4299,Z7747,(R u7 Z741 7)⟩,⟨(R Z1759 u97 97),Z5164,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u112 Z2484 112),Z5816,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3339,(R Z6723 u68 68),Z3339,Z3339⟩⟩,⟨⟨(R (R Z1143 u85 85) u118 118),Z4639,(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨Z1980,Z5293,Z1980,Z1980⟩,⟨Z2807,(R Z6082 u118 118),Z2807,Z2807⟩,⟨Z3560,Z6985,Z3560,Z3560⟩⟩,⟨⟨(R Z1358 u74 74),Z4802,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨Z2183,Z5462,Z2183,Z2183⟩,⟨Z2986,Z6338,Z2986,Z2986⟩,⟨Z3765,(R (R Z7285 u74 74) u118 118),Z3765,Z3765⟩⟩⟩,⟨⟨⟨Z567,Z4063,Z7549,Z567⟩,⟨(R u32 Z1576 32),Z5057,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2375 112),Z5697,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3190,Z6604,Z3190,Z3190⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4375,Z7766,(R u112 (R u96 Z822 96) 112)⟩,⟨Z1818,Z5208,Z1818,Z1818⟩,⟨(R u113 Z2558 113),Z5861,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3417,(R Z6791 u68 68),Z3417,Z3417⟩⟩,⟨⟨(R (R (R Z1200 u71 71) u83 83) u85 85),Z4715,(R (R (R Z1200 u71 71) u83 83) u85 85),(R (R (R Z1200 u71 71) u83 83) u85 85)⟩,⟨(R u48 Z2041 48),Z5330,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2834,(R Z6202 u74 74),Z2834,Z2834⟩,⟨Z3632,Z7019,Z3632,Z3632⟩⟩,⟨⟨(R u32 Z1418 32),Z4848,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u99 Z2232 99),Z5492,(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨Z3018,(R Z6384 u118 118),Z3018,Z3018⟩,⟨Z3823,(R (R Z7357 u75 75) u118 118),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨Z267,Z3859,(R Z7415 u83 83),Z267⟩,⟨(R u21 Z1474 21),Z4916,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨(R u112 Z2286 112),Z5538,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3075,(R Z6440 u83 83),Z3075,Z3075⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4171,(R Z7611 u83 83),(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1644 96),Z5095,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2428 112),Z5747,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3259,(R Z6654 u118 118),Z3259,Z3259⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4495,Z7817,(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1911,Z5242,Z1911,Z1911⟩,⟨Z2668,(R (R Z5978 u68 68) u83 83),Z2668,Z2668⟩,⟨Z3467,(R Z6847 u68 68),Z3467,Z3467⟩⟩,⟨⟨Z1254,Z4754,Z1254,Z1254⟩,⟨(R (R Z2108 u9 9) u57 57),Z5393,(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨(R Z2890 u118 118),(R Z6262 u75 75),(R Z2890 u118 118),(R Z2890 u118 118)⟩,⟨Z3684,(R Z7209 u74 74),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u7 Z320 7),Z3879,(R Z7469 u118 118),(R u7 Z320 7)⟩,⟨(R Z1513 u85 85),Z4946,(R Z1513 u85 85),(R Z1513 u85 85)⟩,⟨Z2329,Z5574,Z2329,Z2329⟩,⟨(R (R Z3131 u53 53) u57 57),Z6524,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z695,Z4235,Z7709,Z695⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5138,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u112 Z2472 112),Z5794,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3320,(R Z6686 u118 118),Z3320,Z3320⟩⟩,⟨⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),Z4575,(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨Z1954,Z5265,Z1954,Z1954⟩,⟨Z2748,(R Z6034 u74 74),Z2748,Z2748⟩,⟨Z3517,(R Z6924 u75 75),Z3517,Z3517⟩⟩,⟨⟨Z1316,Z4772,Z1316,Z1316⟩,⟨Z2156,Z5430,Z2156,Z2156⟩,⟨Z2959,Z6306,Z2959,Z2959⟩,⟨Z3735,(R Z7266 u74 74),Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z478,Z4011,Z7528,Z478⟩,⟨(R u96 Z1546 96),Z4989,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2347,Z5624,Z2347,Z2347⟩,⟨Z3156,(R Z6550 u118 118),Z3156,Z3156⟩⟩,⟨⟨(R (R Z771 u71 71) u75 75),Z4315,Z7751,(R (R Z771 u71 71) u75 75)⟩,⟨(R (R Z1763 u66 66) u97 97),Z5184,(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨(R u113 Z2506 113),Z5831,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3375,(R (R (R Z6751 u68 68) u74 74) u83 83),Z3375,Z3375⟩⟩,⟨⟨(R Z1147 u118 118),Z4663,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R u99 Z2004 99),Z5303,(R u99 Z2004 99),(R u99 Z2004 99)⟩,⟨(R (R Z2813 u51 51) u53 53),Z6092,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,⟨Z3572,Z6997,Z3572,Z3572⟩⟩,⟨⟨Z1375,Z4807,Z1375,Z1375⟩,⟨Z2189,Z5471,Z2189,Z2189⟩,⟨Z2991,Z6348,Z2991,Z2991⟩,⟨Z3773,(R (R Z7302 u75 75) u118 118),Z3773,Z3773⟩⟩⟩,⟨⟨⟨Z580,Z4083,(R Z7582 u83 83),Z580⟩,⟨(R u32 Z1582 32),Z5062,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2385 112),Z5707,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨(R Z3208 u118 118),(R Z6612 u118 118),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4391,(R Z7798 u118 118),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1844,Z5219,Z1844,Z1844⟩,⟨(R u113 (R u99 Z2604 99) 113),Z5867,(R u113 (R u99 Z2604 99) 113),(R u113 (R u99 Z2604 99) 113)⟩,⟨Z3430,(R Z6799 u68 68),Z3430,Z3430⟩⟩,⟨⟨(R u32 Z1212 32),Z4731,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2048 48),Z5337,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2838,(R Z6210 u74 74),Z2838,Z2838⟩,⟨Z3639,(R (R (R Z7175 u74 74) u75 75) u83 83),Z3639,Z3639⟩⟩,⟨⟨(R u32 Z1426 32),Z4858,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2247 48),Z5501,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R (R Z3025 u51 51) u57 57),Z6392,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,⟨Z3827,(R Z7361 u75 75),Z3827,Z3827⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z158,Z3832,(R Z7374 u75 75),Z158⟩,⟨(R u96 Z1444 96),Z4878,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2259 48),Z5514,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3042,(R Z6408 u83 83),Z3042,Z3042⟩⟩,⟨⟨(R (R (R Z613 u68 68) u74 74) u75 75),Z4115,(R (R Z7592 u83 83) u118 118),(R (R (R Z613 u68 68) u74 74) u75 75)⟩,⟨(R u96 Z1603 96),Z5069,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2390 112),Z5724,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3225,Z6624,Z3225,Z3225⟩⟩,⟨⟨Z927,Z4411,(R Z7803 u118 118),Z927⟩,⟨Z1858,Z5229,Z1858,Z1858⟩,⟨Z2645,Z5895,Z2645,Z2645⟩,⟨Z3439,(R (R Z6814 u68 68) u83 83),Z3439,Z3439⟩⟩,⟨⟨(R u32 Z1221 32),Z4737,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2065 112),Z5360,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2844,(R Z6222 u74 74),Z2844,Z2844⟩,⟨Z3656,(R (R (R Z7183 u74 74) u75 75) u118 118),Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z287,Z3864,Z7446,Z287⟩,⟨(R u21 Z1481 21),Z4926,(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨Z2305,Z5557,Z2305,Z2305⟩,⟨Z3092,Z6494,Z3092,Z3092⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z4191,(R Z7616 u83 83),(R (R Z665 u69 69) u73 73)⟩,⟨(R u96 Z1649 96),Z5106,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2433 112),Z5759,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z6664,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z1005,Z4519,Z7822,Z1005⟩,⟨(R (R Z1923 u69 69) u97 97),Z5250,(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨Z2674,(R Z6002 u68 68),Z2674,Z2674⟩,⟨Z3495,(R Z6860 u68 68),Z3495,Z3495⟩⟩,⟨⟨Z1284,Z4761,Z1284,Z1284⟩,⟨(R Z2130 u97 97),Z5408,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨(R u113 Z2927 113),(R (R Z6274 u75 75) u118 118),(R u113 Z2927 113),(R u113 Z2927 113)⟩,⟨Z3703,(R (R Z7221 u74 74) u83 83),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u7 Z357 7),Z3884,(R Z7490 u83 83),(R u7 Z357 7)⟩,⟨(R Z1518 u85 85),Z4961,(R Z1518 u85 85),(R Z1518 u85 85)⟩,⟨Z2335,Z5581,Z2335,Z2335⟩,⟨Z3141,Z6537,Z3141,Z3141⟩⟩,⟨⟨Z721,Z4255,Z7717,Z721⟩,⟨(R (R Z1735 u2 2) u50 50),Z5143,(R (R Z1735 u2 2) u50 50),(R (R Z1735 u2 2) u50 50)⟩,⟨(R u112 Z2477 112),Z5809,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3326,Z6696,Z3326,Z3326⟩⟩,⟨⟨(R u21 Z1101 21),Z4611,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z1968,Z5280,Z1968,Z1968⟩,⟨(R (R Z2756 u50 50) u53 53),Z6048,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩,⟨Z3525,Z6939,Z3525,Z3525⟩⟩,⟨⟨Z1335,Z4780,Z1335,Z1335⟩,⟨Z2164,Z5452,Z2164,Z2164⟩,⟨(R (R Z2970 u50 50) u57 57),Z6322,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,⟨Z3758,(R Z7271 u74 74),Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z519,Z4031,Z7542,Z519⟩,⟨(R u96 Z1558 96),Z5007,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2352 48),Z5661,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3167,Z6562,Z3167,Z3167⟩⟩,⟨⟨Z777,Z4339,(R Z7759 u118 118),Z777⟩,⟨(R u99 (R u67 Z1800 67) 99),Z5194,(R u99 (R u67 Z1800 67) 99),(R u99 (R u67 Z1800 67) 99)⟩,⟨(R u113 Z2515 113),Z5837,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3393,(R (R Z6769 u68 68) u75 75),Z3393,Z3393⟩⟩,⟨⟨(R u21 (R u7 Z1164 7) 21),Z4687,(R u21 (R u7 Z1164 7) 21),(R u21 (R u7 Z1164 7) 21)⟩,⟨(R u99 Z2020 99),Z5308,(R u99 Z2020 99),(R u99 Z2020 99)⟩,⟨Z2822,(R Z6178 u74 74),Z2822,Z2822⟩,⟨Z3614,(R Z7011 u118 118),Z3614,Z3614⟩⟩,⟨⟨Z1385,Z4816,Z1385,Z1385⟩,⟨Z2212,Z5479,Z2212,Z2212⟩,⟨Z2996,Z6370,Z2996,Z2996⟩,⟨Z3810,(R (R Z7324 u75 75) u83 83),Z3810,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3852,(R (R Z7378 u75 75) u118 118),(R (R Z163 u2 2) u3 3)⟩,⟨(R u96 Z1451 96),Z4897,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2273 112),Z5526,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3048,(R Z6422 u83 83),Z3048,Z3048⟩⟩,⟨⟨Z618,Z4135,(R Z7596 u83 83),Z618⟩,⟨(R u96 Z1607 96),Z5075,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2404 48),Z5733,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3233,(R Z6634 u118 118),Z3233,Z3233⟩⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z4455,Z7807,(R (R Z933 u66 66) u81 81)⟩,⟨(R Z1892 u53 53),Z5233,(R Z1892 u53 53),(R Z1892 u53 53)⟩,⟨(R (R Z2649 u50 50) u51 51),Z5942,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3447,(R Z6832 u68 68),Z3447,Z3447⟩⟩,⟨⟨(R u96 Z1236 96),Z4745,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2073 112),Z5372,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2865,(R Z6232 u74 74),Z2865,Z2865⟩,⟨Z3665,(R Z7194 u74 74),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3870,Z7451,(R (R Z295 u66 66) u69 69)⟩,⟨Z1485,Z4933,Z1485,Z1485⟩,⟨Z2313,Z5563,Z2313,Z2313⟩,⟨Z3104,Z6510,Z3104,Z3104⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z4207,Z7690,(R (R Z670 u69 69) u73 73)⟩,⟨(R u96 Z1653 96),Z5122,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2437 112),Z5771,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z6672,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R Z1037 u83 83),Z4543,(R Z7826 u118 118),(R Z1037 u83 83)⟩,⟨Z1934,Z5256,Z1934,Z1934⟩,⟨Z2678,(R (R Z6010 u68 68) u118 118),Z2678,Z2678⟩,⟨Z3501,(R (R Z6864 u68 68) u118 118),Z3501,Z3501⟩⟩,⟨⟨(R (R Z1304 u73 73) u81 81),Z4765,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨(R (R Z2135 u73 73) u97 97),Z5413,(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨(R u113 Z2934 113),(R Z6282 u75 75),(R u113 Z2934 113),(R u113 Z2934 113)⟩,⟨Z3710,(R Z7250 u74 74),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R (R Z401 u68 68) u71 71),Z3979,(R Z7497 u83 83),(R (R Z401 u68 68) u71 71)⟩,⟨(R u32 Z1522 32),Z4974,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2340,Z5586,Z2340,Z2340⟩,⟨Z3147,Z6541,Z3147,Z3147⟩⟩,⟨⟨Z737,Z4279,Z7744,Z737⟩,⟨Z1750,Z5147,Z1750,Z1750⟩,⟨(R u112 Z2481 112),Z5813,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3333,Z6708,Z3333,Z3333⟩⟩,⟨⟨Z1114,Z4627,Z1114,Z1114⟩,⟨(R Z1975 u118 118),Z5288,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z2795,Z6070,Z2795,Z2795⟩,⟨Z3555,(R Z6961 u83 83),Z3555,Z3555⟩⟩,⟨⟨Z1355,Z4797,Z1355,Z1355⟩,⟨Z2170,Z5459,Z2170,Z2170⟩,⟨Z2982,(R Z6332 u118 118),Z2982,Z2982⟩,⟨Z3762,(R Z7276 u74 74),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R (R Z534 u3 3) u9 9),Z4047,Z7546,(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1573 32),Z5046,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2362 48),Z5692,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3181,Z6567,Z3181,Z3181⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4363,Z7763,(R u48 (R u32 Z797 32) 48)⟩,⟨(R u99 (R u67 Z1810 67) 99),Z5203,(R u99 (R u67 Z1810 67) 99),(R u99 (R u67 Z1810 67) 99)⟩,⟨(R u113 Z2552 113),Z5850,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3412,(R Z6783 u68 68),Z3412,Z3412⟩⟩,⟨⟨(R (R (R Z1197 u71 71) u83 83) u85 85),Z4703,(R (R (R Z1197 u71 71) u83 83) u85 85),(R (R (R Z1197 u71 71) u83 83) u85 85)⟩,⟨(R u48 Z2035 48),Z5323,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2830,(R Z6190 u74 74),Z2830,Z2830⟩,⟨Z3618,Z7016,Z3618,Z3618⟩⟩,⟨⟨(R (R Z1410 u75 75) u83 83),Z4827,(R (R Z1410 u75 75) u83 83),(R (R Z1410 u75 75) u83 83)⟩,⟨(R u99 Z2226 99),Z5487,(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨Z3005,Z6378,Z3005,Z3005⟩,⟨Z3818,(R Z7354 u75 75),Z3818,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨Z261,Z3856,(R Z7382 u75 75),Z261⟩,⟨Z1466,Z4906,Z1466,Z1466⟩,⟨(R u112 Z2280 112),Z5531,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3052,(R (R Z6432 u83 83) u118 118),Z3052,Z3052⟩⟩,⟨⟨Z634,Z4151,(R Z7608 u83 83),Z634⟩,⟨(R u32 Z1631 32),Z5084,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u48 Z2409 48),Z5744,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3248,Z6644,Z3248,Z3248⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z4483,Z7813,(R (R Z958 u17 17) u51 51)⟩,⟨Z1899,Z5239,Z1899,Z1899⟩,⟨Z2660,(R (R Z5966 u68 68) u75 75),Z2660,Z2660⟩,⟨Z3456,(R Z6844 u68 68),Z3456,Z3456⟩⟩,⟨⟨(R u96 Z1244 96),Z4750,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2084,Z5386,Z2084,Z2084⟩,⟨Z2876,(R (R Z6244 u75 75) u83 83),Z2876,Z2876⟩,⟨Z3677,(R Z7205 u74 74),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u7 Z308 7),Z3875,Z7465,(R u7 Z308 7)⟩,⟨Z1504,Z4938,Z1504,Z1504⟩,⟨Z2319,Z5570,Z2319,Z2319⟩,⟨Z3115,Z6518,Z3115,Z3115⟩⟩,⟨⟨Z678,Z4223,Z7705,Z678⟩,⟨(R u96 Z1657 96),Z5127,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2461 48),Z5787,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3317,(R Z6680 u118 118),Z3317,Z3317⟩⟩,⟨⟨(R Z1041 u68 68),Z4563,Z7831,(R Z1041 u68 68)⟩,⟨Z1946,Z5262,Z1946,Z1946⟩,⟨(R u113 Z2719 113),(R Z6020 u68 68),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3510,(R Z6868 u68 68),Z3510,Z3510⟩⟩,⟨⟨Z1311,Z4769,Z1311,Z1311⟩,⟨Z2144,Z5423,Z2144,Z2144⟩,⟨Z2942,Z6294,Z2942,Z2942⟩,⟨Z3721,(R Z7254 u74 74),Z3721,Z3721⟩⟩⟩,⟨⟨⟨Z471,Z3995,Z7524,Z471⟩,⟨(R u32 Z1533 32),Z4985,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2344,Z5605,Z2344,Z2344⟩,⟨Z3153,Z6546,Z3153,Z3153⟩⟩,⟨⟨Z743,Z4303,Z7748,Z743⟩,⟨(R (R Z1760 u66 66) u97 97),Z5167,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u112 Z2485 112),Z5819,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3351,(R Z6729 u68 68),Z3351,Z3351⟩⟩,⟨⟨(R (R Z1144 u85 85) u118 118),Z4643,(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,⟨(R u7 Z1987 7),Z5298,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z2808 u51 51) u53 53),(R Z6084 u118 118),(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩,⟨Z3561,Z6993,Z3561,Z3561⟩⟩,⟨⟨(R Z1359 u74 74),Z4804,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R Z2184 u74 74),Z5463,(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨Z2988,Z6340,Z2988,Z2988⟩,⟨Z3767,(R Z7290 u74 74),Z3767,Z3767⟩⟩⟩,⟨⟨⟨Z573,Z4067,Z7550,Z573⟩,⟨(R u32 Z1578 32),Z5058,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2376 112),Z5704,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨(R Z3205 u118 118),Z6606,(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4379,Z7767,(R u112 (R u96 Z823 96) 112)⟩,⟨Z1834,Z5211,Z1834,Z1834⟩,⟨(R Z2574 u118 118),Z5863,(R Z2574 u118 118),(R Z2574 u118 118)⟩,⟨Z3424,(R (R Z6793 u68 68) u83 83),Z3424,Z3424⟩⟩,⟨⟨Z1201,Z4719,Z1201,Z1201⟩,⟨(R u48 Z2044 48),Z5332,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2835,(R Z6204 u74 74),Z2835,Z2835⟩,⟨Z3633,Z7020,Z3633,Z3633⟩⟩,⟨⟨(R u32 Z1419 32),Z4852,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R Z2238 u75 75),Z5495,(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨(R (R Z3020 u51 51) u57 57),Z6386,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩,⟨Z3824,(R Z7358 u75 75),Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z268 u2 2) u5 5),Z3860,(R Z7416 u83 83),(R (R Z268 u2 2) u5 5)⟩,⟨(R u21 Z1475 21),Z4921,(R u21 Z1475 21),(R u21 Z1475 21)⟩,⟨(R u112 Z2287 112),Z5540,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3077,(R Z6442 u83 83),Z3077,Z3077⟩⟩,⟨⟨Z647,Z4175,(R Z7612 u83 83),Z647⟩,⟨(R u96 Z1645 96),Z5097,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2429 112),Z5748,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3260,(R Z6656 u118 118),Z3260,Z3260⟩⟩,⟨⟨Z989,Z4499,(R Z7818 u118 118),Z989⟩,⟨(R Z1918 u97 97),Z5243,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨Z2670,(R (R Z5980 u68 68) u83 83),Z2670,Z2670⟩,⟨Z3488,(R Z6856 u68 68),Z3488,Z3488⟩⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z4755,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R (R Z2109 u9 9) u57 57),Z5394,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨Z2891,(R Z6264 u75 75),Z2891,Z2891⟩,⟨Z3686,(R Z7212 u74 74),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u7 (R (R Z323 u3 3) u5 5) 7),Z3880,Z7470,(R u7 (R (R Z323 u3 3) u5 5) 7)⟩,⟨(R Z1514 u85 85),Z4948,(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨Z2330,Z5576,Z2330,Z2330⟩,⟨Z3133,Z6526,Z3133,Z3133⟩⟩,⟨⟨Z697,Z4239,Z7710,Z697⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5139,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u112 Z2473 112),Z5798,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3321,(R Z6688 u118 118),Z3321,Z3321⟩⟩,⟨⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),Z4579,(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,⟨Z1955,Z5266,Z1955,Z1955⟩,⟨Z2749,(R Z6036 u74 74),Z2749,Z2749⟩,⟨Z3519,(R Z6925 u75 75),Z3519,Z3519⟩⟩,⟨⟨Z1317,Z4773,Z1317,Z1317⟩,⟨Z2157,Z5432,Z2157,Z2157⟩,⟨Z2962,Z6308,Z2962,Z2962⟩,⟨Z3737,(R (R Z7267 u74 74) u118 118),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R (R Z480 u2 2) u9 9),Z4015,Z7530,(R (R Z480 u2 2) u9 9)⟩,⟨(R u96 Z1547 96),Z4996,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2348,Z5634,Z2348,Z2348⟩,⟨Z3157,(R Z6552 u118 118),Z3157,Z3157⟩⟩,⟨⟨(R (R Z772 u71 71) u75 75),Z4323,Z7752,(R (R Z772 u71 71) u75 75)⟩,⟨(R u99 Z1796 99),Z5185,(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨(R u113 Z2507 113),Z5832,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3378,(R (R Z6754 u68 68) u74 74),Z3378,Z3378⟩⟩,⟨⟨Z1148,Z4671,Z1148,Z1148⟩,⟨(R u99 Z2009 99),Z5304,(R u99 Z2009 99),(R u99 Z2009 99)⟩,⟨Z2815,Z6096,Z2815,Z2815⟩,⟨Z3579,Z6999,Z3579,Z3579⟩⟩,⟨⟨Z1376,Z4808,Z1376,Z1376⟩,⟨Z2192,Z5475,Z2192,Z2192⟩,⟨Z2992,(R Z6350 u83 83),Z2992,Z2992⟩,⟨Z3774,(R Z7312 u75 75),Z3774,Z3774⟩⟩⟩,⟨⟨⟨Z588,Z4091,(R Z7585 u83 83),Z588⟩,⟨(R u96 Z1599 96),Z5064,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2386 112),Z5712,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨(R Z3210 u118 118),Z6614,(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4395,Z7799,(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u99 Z1845 99),Z5222,(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R u113 Z2612 113),Z5869,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3433,(R (R Z6807 u68 68) u83 83),Z3433,Z3433⟩⟩,⟨⟨(R u32 Z1215 32),Z4733,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2050 48),Z5339,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2839,(R Z6212 u74 74),Z2839,Z2839⟩,⟨Z3641,(R (R Z7178 u74 74) u75 75),Z3641,Z3641⟩⟩,⟨⟨(R u32 Z1430 32),Z4868,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2249 48),Z5502,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3031,Z6396,Z3031,Z3031⟩,⟨Z3828,(R Z7370 u75 75),Z3828,Z3828⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z159,Z3842,(R Z7375 u75 75),Z159⟩,⟨(R u96 Z1445 96),Z4887,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2260 48),Z5519,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3044,(R Z6412 u83 83),Z3044,Z3044⟩⟩,⟨⟨(R (R Z614 u74 74) u75 75),Z4119,(R Z7593 u83 83),(R (R Z614 u74 74) u75 75)⟩,⟨(R u96 Z1604 96),Z5070,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2401,Z5727,Z2401,Z2401⟩,⟨Z3226,Z6628,Z3226,Z3226⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z4415,Z7804,(R (R Z930 u66 66) u81 81)⟩,⟨(R Z1870 u68 68),Z5230,(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨Z2646,Z5930,Z2646,Z2646⟩,⟨Z3443,(R (R Z6815 u68 68) u83 83),Z3443,Z3443⟩⟩,⟨⟨(R u96 Z1229 96),Z4740,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2067 112),Z5362,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2852,(R Z6224 u74 74),Z2852,Z2852⟩,⟨Z3658,(R (R Z7185 u74 74) u75 75),Z3658,Z3658⟩⟩⟩,⟨⟨⟨Z289,Z3866,(R Z7448 u118 118),Z289⟩,⟨Z1482,Z4929,Z1482,Z1482⟩,⟨Z2306,Z5558,Z2306,Z2306⟩,⟨Z3099,Z6496,Z3099,Z3099⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z4195,(R Z7617 u83 83),(R (R Z666 u69 69) u73 73)⟩,⟨(R u96 Z1650 96),Z5107,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2434 112),Z5764,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z6666,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z1015,Z4523,(R Z7823 u118 118),Z1015⟩,⟨Z1924,Z5253,Z1924,Z1924⟩,⟨Z2675,(R Z6004 u68 68),Z2675,Z2675⟩,⟨Z3496,(R Z6861 u68 68),Z3496,Z3496⟩⟩,⟨⟨Z1287,Z4762,Z1287,Z1287⟩,⟨(R (R Z2131 u73 73) u97 97),Z5410,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨(R u113 Z2928 113),(R (R Z6276 u75 75) u118 118),(R u113 Z2928 113),(R u113 Z2928 113)⟩,⟨Z3704,(R (R Z7224 u74 74) u83 83),Z3704,Z3704⟩⟩⟩,⟨⟨⟨Z372,Z3885,(R Z7491 u83 83),Z372⟩,⟨Z1519,Z4969,Z1519,Z1519⟩,⟨Z2336,Z5582,Z2336,Z2336⟩,⟨Z3143,Z6538,Z3143,Z3143⟩⟩,⟨⟨(R Z723 u74 74),Z4259,Z7741,(R Z723 u74 74)⟩,⟨(R (R Z1736 u2 2) u50 50),Z5144,(R (R Z1736 u2 2) u50 50),(R (R Z1736 u2 2) u50 50)⟩,⟨(R u112 Z2478 112),Z5810,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3327,Z6698,Z3327,Z3327⟩⟩,⟨⟨(R u21 Z1102 21),Z4615,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R Z1971 u118 118),Z5284,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z6050 u83 83),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,⟨Z3528,Z6949,Z3528,Z3528⟩⟩,⟨⟨Z1338,Z4781,Z1338,Z1338⟩,⟨Z2165,Z5453,Z2165,Z2165⟩,⟨(R (R Z2971 u50 50) u57 57),Z6324,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,⟨Z3759,(R Z7272 u74 74),Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z522,Z4035,Z7543,Z522⟩,⟨(R u96 Z1559 96),Z5028,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2359 48),Z5671,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3175,Z6564,Z3175,Z3175⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4351,(R Z7760 u118 118),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u99 (R u67 Z1801 67) 99),Z5195,(R u99 (R u67 Z1801 67) 99),(R u99 (R u67 Z1801 67) 99)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z5846,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,⟨Z3394,(R (R Z6771 u68 68) u75 75),Z3394,Z3394⟩⟩,⟨⟨(R u7 Z1167 7),Z4691,(R u7 Z1167 7),(R u7 Z1167 7)⟩,⟨(R Z2027 u71 71),Z5309,(R Z2027 u71 71),(R Z2027 u71 71)⟩,⟨Z2823,(R Z6180 u74 74),Z2823,Z2823⟩,⟨Z3615,Z7012,Z3615,Z3615⟩⟩,⟨⟨(R (R Z1407 u75 75) u83 83),Z4817,(R (R Z1407 u75 75) u83 83),(R (R Z1407 u75 75) u83 83)⟩,⟨(R u99 Z2217 99),Z5480,(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨Z2997,Z6372,Z2997,Z2997⟩,⟨Z3811,(R (R Z7325 u75 75) u83 83),Z3811,Z3811⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3853,(R Z7379 u75 75),(R (R Z164 u2 2) u3 3)⟩,⟨(R u96 Z1452 96),Z4900,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2274 112),Z5528,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3049,(R Z6424 u83 83),Z3049,Z3049⟩⟩,⟨⟨Z621,Z4139,(R Z7605 u83 83),Z621⟩,⟨(R u96 Z1608 96),Z5076,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2405 48),Z5737,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3234,(R Z6636 u118 118),Z3234,Z3234⟩⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z4459,(R Z7809 u118 118),(R (R Z934 u66 66) u81 81)⟩,⟨(R (R Z1894 u5 5) u53 53),Z5234,(R (R Z1894 u5 5) u53 53),(R (R Z1894 u5 5) u53 53)⟩,⟨(R (R Z2650 u50 50) u51 51),Z5946,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3451,(R Z6840 u68 68),Z3451,Z3451⟩⟩,⟨⟨(R u96 Z1238 96),Z4746,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2074 112),Z5374,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2866,(R Z6234 u75 75),Z2866,Z2866⟩,⟨Z3668,(R Z7195 u74 74),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3871,Z7452,(R (R Z296 u66 66) u69 69)⟩,⟨(R u21 Z1486 21),Z4934,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨Z2314,Z5564,Z2314,Z2314⟩,⟨Z3105,Z6512,Z3105,Z3105⟩⟩,⟨⟨Z671,Z4211,Z7693,Z671⟩,⟨(R u96 Z1654 96),Z5123,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2453,Z5772,Z2453,Z2453⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z6674 u118 118),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R (R Z1038 u68 68) u83 83),Z4547,Z7827,(R (R Z1038 u68 68) u83 83)⟩,⟨Z1943,Z5257,Z1943,Z1943⟩,⟨Z2679,(R (R Z6012 u68 68) u118 118),Z2679,Z2679⟩,⟨Z3503,(R Z6865 u68 68),Z3503,Z3503⟩⟩,⟨⟨(R (R Z1305 u73 73) u81 81),Z4766,(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨Z2136,Z5414,Z2136,Z2136⟩,⟨(R u113 Z2936 113),(R Z6286 u75 75),(R u113 Z2936 113),(R u113 Z2936 113)⟩,⟨Z3715,(R Z7251 u74 74),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R Z403 u71 71),Z3983,Z7514,(R Z403 u71 71)⟩,⟨(R u32 Z1523 32),Z4979,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2341,Z5592,Z2341,Z2341⟩,⟨Z3150,Z6542,Z3150,Z3150⟩⟩,⟨⟨(R u7 Z738 7),Z4283,Z7745,(R u7 Z738 7)⟩,⟨Z1752,Z5152,Z1752,Z1752⟩,⟨(R u112 Z2482 112),Z5814,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3335,Z6710,Z3335,Z3335⟩⟩,⟨⟨Z1121,Z4631,Z1121,Z1121⟩,⟨(R Z1976 u118 118),Z5289,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z2796,Z6074,Z2796,Z2796⟩,⟨Z3557,(R Z6963 u83 83),Z3557,Z3557⟩⟩,⟨⟨(R Z1356 u74 74),Z4799,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2176,Z5460,Z2176,Z2176⟩,⟨Z2984,Z6334,Z2984,Z2984⟩,⟨Z3763,(R Z7281 u74 74),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R (R Z536 u3 3) u9 9),Z4055,(R Z7547 u118 118),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1574 32),Z5053,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2363 48),Z5694,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3182,Z6568,Z3182,Z3182⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4367,Z7764,(R u112 (R u96 Z813 96) 112)⟩,⟨(R u99 (R u67 Z1811 67) 99),Z5204,(R u99 (R u67 Z1811 67) 99),(R u99 (R u67 Z1811 67) 99)⟩,⟨(R u113 Z2556 113),Z5851,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3413,(R Z6785 u68 68),Z3413,Z3413⟩⟩,⟨⟨(R (R Z1198 u71 71) u85 85),Z4707,(R (R Z1198 u71 71) u85 85),(R (R Z1198 u71 71) u85 85)⟩,⟨(R u48 Z2038 48),Z5324,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2831,(R Z6194 u74 74),Z2831,Z2831⟩,⟨Z3619,(R Z7017 u118 118),Z3619,Z3619⟩⟩,⟨⟨(R (R Z1411 u75 75) u83 83),Z4831,(R (R Z1411 u75 75) u83 83),(R (R Z1411 u75 75) u83 83)⟩,⟨Z2227,Z5490,Z2227,Z2227⟩,⟨Z3006,Z6380,Z3006,Z3006⟩,⟨Z3820,(R Z7355 u75 75),Z3820,Z3820⟩⟩⟩⟩,⟨⟨⟨⟨Z262,Z3857,(R Z7386 u75 75),Z262⟩,⟨(R u21 Z1471 21),Z4907,(R u21 Z1471 21),(R u21 Z1471 21)⟩,⟨(R u112 Z2281 112),Z5534,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3054,(R Z6434 u83 83),Z3054,Z3054⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4155,(R Z7609 u83 83),(R (R Z640 u5 5) u9 9)⟩,⟨(R u32 Z1642 32),Z5089,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2410 48),Z5745,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3252,Z6648,Z3252,Z3252⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4487,Z7815,(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1900,Z5240,Z1900,Z1900⟩,⟨Z2664,(R Z5970 u68 68),Z2664,Z2664⟩,⟨Z3458,(R Z6845 u68 68),Z3458,Z3458⟩⟩,⟨⟨(R u96 Z1245 96),Z4751,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R Z2105 u9 9),Z5388,(R Z2105 u9 9),(R Z2105 u9 9)⟩,⟨(R Z2887 u118 118),(R Z6250 u75 75),(R Z2887 u118 118),(R Z2887 u118 118)⟩,⟨Z3679,(R Z7207 u74 74),Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u7 Z309 7),Z3877,Z7466,(R u7 Z309 7)⟩,⟨Z1505,Z4939,Z1505,Z1505⟩,⟨Z2326,Z5571,Z2326,Z2326⟩,⟨Z3121,Z6520,Z3121,Z3121⟩⟩,⟨⟨Z679,Z4227,(R Z7707 u118 118),Z679⟩,⟨(R u96 Z1658 96),Z5133,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2466 48),Z5788,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3318,(R Z6682 u118 118),Z3318,Z3318⟩⟩,⟨⟨(R u21 Z1044 21),Z4567,Z7832,(R u21 Z1044 21)⟩,⟨Z1950,Z5263,Z1950,Z1950⟩,⟨(R u113 Z2724 113),(R Z6022 u68 68),(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3512,(R Z6870 u68 68),Z3512,Z3512⟩⟩,⟨⟨Z1314,Z4770,Z1314,Z1314⟩,⟨Z2145,Z5427,Z2145,Z2145⟩,⟨Z2946,(R Z6298 u83 83),Z2946,Z2946⟩,⟨Z3724,(R Z7255 u74 74),Z3724,Z3724⟩⟩⟩,⟨⟨⟨Z472,Z3999,Z7525,Z472⟩,⟨(R u32 Z1534 32),Z4987,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2345,Z5606,Z2345,Z2345⟩,⟨Z3154,Z6548,Z3154,Z3154⟩⟩,⟨⟨Z747,Z4307,(R Z7749 u118 118),Z747⟩,⟨(R (R Z1761 u66 66) u97 97),Z5173,(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨(R u112 Z2487 112),Z5820,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3352,(R (R (R Z6748 u68 68) u74 74) u75 75),Z3352,Z3352⟩⟩,⟨⟨(R (R Z1145 u85 85) u118 118),Z4647,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨(R u7 Z1993 7),Z5299,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z2809 u51 51) u53 53),Z6086,(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩,⟨Z3564,Z6994,Z3564,Z3564⟩⟩,⟨⟨Z1360,Z4805,Z1360,Z1360⟩,⟨(R Z2185 u74 74),Z5469,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z2989,Z6342,Z2989,Z2989⟩,⟨Z3769,(R Z7297 u75 75),Z3769,Z3769⟩⟩⟩,⟨⟨⟨Z574,Z4071,(R Z7580 u83 83),Z574⟩,⟨(R u32 Z1580 32),Z5059,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2377 112),Z5705,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R Z3206 u118 118),Z6608,(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨Z883,Z4383,Z7768,Z883⟩,⟨(R Z1839 u35 35),Z5213,(R Z1839 u35 35),(R Z1839 u35 35)⟩,⟨(R u113 Z2602 113),Z5864,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3427,(R Z6796 u68 68),Z3427,Z3427⟩⟩,⟨⟨(R u32 Z1206 32),Z4723,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2045 48),Z5334,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2836,(R Z6206 u74 74),Z2836,Z2836⟩,⟨Z3635,Z7021,Z3635,Z3635⟩⟩,⟨⟨(R u32 Z1420 32),Z4854,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2242,Z5497,Z2242,Z2242⟩,⟨(R (R Z3021 u51 51) u57 57),Z6388,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩,⟨Z3825,(R Z7359 u75 75),Z3825,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z269 u2 2) u5 5),Z3861,Z7434,(R (R Z269 u2 2) u5 5)⟩,⟨Z1476,Z4922,Z1476,Z1476⟩,⟨Z2295,Z5541,Z2295,Z2295⟩,⟨Z3078,(R Z6444 u83 83),Z3078,Z3078⟩⟩,⟨⟨Z648,Z4179,(R (R Z7613 u83 83) u118 118),Z648⟩,⟨(R u96 Z1646 96),Z5100,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2430 112),Z5750,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3261,Z6658,Z3261,Z3261⟩⟩,⟨⟨Z992,Z4503,Z7819,Z992⟩,⟨(R (R Z1919 u69 69) u97 97),Z5244,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨Z2671,(R Z5986 u68 68),Z2671,Z2671⟩,⟨Z3489,(R Z6857 u68 68),Z3489,Z3489⟩⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z4756,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2110,Z5399,Z2110,Z2110⟩,⟨(R Z2892 u118 118),(R Z6266 u75 75),(R Z2892 u118 118),(R Z2892 u118 118)⟩,⟨Z3697,(R Z7213 u74 74),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u7 (R (R Z326 u3 3) u5 5) 7),Z3881,Z7472,(R u7 (R (R Z326 u3 3) u5 5) 7)⟩,⟨Z1515,Z4953,Z1515,Z1515⟩,⟨Z2332,Z5577,Z2332,Z2332⟩,⟨Z3134,Z6528,Z3134,Z3134⟩⟩,⟨⟨Z706,Z4243,Z7711,Z706⟩,⟨Z1712,Z5140,Z1712,Z1712⟩,⟨(R u112 Z2474 112),Z5801,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3322,Z6690,Z3322,Z3322⟩⟩,⟨⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),Z4583,(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,⟨Z1957,Z5267,Z1957,Z1957⟩,⟨Z2750,(R Z6038 u75 75),Z2750,Z2750⟩,⟨Z3521,(R (R Z6927 u75 75) u118 118),Z3521,Z3521⟩⟩,⟨⟨Z1327,Z4775,Z1327,Z1327⟩,⟨Z2158,Z5436,Z2158,Z2158⟩,⟨Z2965,Z6310,Z2965,Z2965⟩,⟨Z3739,(R Z7268 u74 74),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R (R Z483 u2 2) u9 9),Z4019,Z7539,(R (R Z483 u2 2) u9 9)⟩,⟨(R u96 Z1548 96),Z4998,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2349 48),Z5636,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3158,Z6554,Z3158,Z3158⟩⟩,⟨⟨(R Z773 u75 75),Z4327,Z7753,(R Z773 u75 75)⟩,⟨(R u99 Z1797 99),Z5186,(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨(R u113 Z2508 113),Z5833,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3384,(R (R Z6756 u68 68) u74 74),Z3384,Z3384⟩⟩,⟨⟨(R u21 Z1149 21),Z4675,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u99 Z2014 99),Z5305,(R u99 Z2014 99),(R u99 Z2014 99)⟩,⟨Z2817,Z6098,Z2817,Z2817⟩,⟨Z3589,Z7000,Z3589,Z3589⟩⟩,⟨⟨Z1378,Z4811,Z1378,Z1378⟩,⟨Z2205,Z5476,Z2205,Z2205⟩,⟨Z2993,(R Z6352 u83 83),Z2993,Z2993⟩,⟨Z3793,(R Z7313 u75 75),Z3793,Z3793⟩⟩⟩,⟨⟨⟨Z590,Z4099,(R Z7589 u83 83),Z590⟩,⟨(R u96 Z1600 96),Z5065,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2387 112),Z5720,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3211,Z6616,Z3211,Z3211⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4399,Z7800,(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u99 Z1846 99),Z5223,(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R u113 (R u99 Z2613 99) 113),Z5870,(R u113 (R u99 Z2613 99) 113),(R u113 (R u99 Z2613 99) 113)⟩,⟨Z3434,(R (R Z6808 u68 68) u83 83),Z3434,Z3434⟩⟩,⟨⟨(R u32 Z1216 32),Z4734,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2058 112),Z5340,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2840,(R (R Z6214 u74 74) u118 118),Z2840,Z2840⟩,⟨Z3652,(R (R Z7180 u74 74) u75 75),Z3652,Z3652⟩⟩,⟨⟨(R u32 Z1431 32),Z4874,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2253 48),Z5503,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3032,Z6398,Z3032,Z3032⟩,⟨Z3829,(R Z7371 u75 75),Z3829,Z3829⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z160,Z3848,(R Z7376 u75 75),Z160⟩,⟨(R u96 Z1446 96),Z4894,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2261 48),Z5521,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3046,(R Z6418 u83 83),Z3046,Z3046⟩⟩,⟨⟨(R (R Z616 u68 68) u75 75),Z4123,(R Z7594 u83 83),(R (R Z616 u68 68) u75 75)⟩,⟨(R u96 Z1605 96),Z5071,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2402 48),Z5728,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3228,Z6630,Z3228,Z3228⟩⟩,⟨⟨(R Z931 u81 81),Z4419,Z7805,(R Z931 u81 81)⟩,⟨Z1871,Z5231,Z1871,Z1871⟩,⟨Z2647,(R Z5934 u118 118),Z2647,Z2647⟩,⟨Z3445,(R Z6829 u68 68),Z3445,Z3445⟩⟩,⟨⟨(R u96 Z1232 96),Z4743,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2070 112),Z5368,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2853,(R Z6226 u74 74),Z2853,Z2853⟩,⟨Z3660,(R Z7188 u74 74),Z3660,Z3660⟩⟩⟩,⟨⟨⟨Z293,Z3868,Z7449,Z293⟩,⟨(R u21 Z1483 21),Z4931,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨Z2311,Z5561,Z2311,Z2311⟩,⟨Z3101,Z6504,Z3101,Z3101⟩⟩,⟨⟨(R Z668 u69 69),Z4199,(R Z7619 u83 83),(R Z668 u69 69)⟩,⟨(R u96 Z1651 96),Z5110,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2435 112),Z5765,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z6668,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z1028,Z4535,(R Z7824 u118 118),Z1028⟩,⟨Z1930,Z5254,Z1930,Z1930⟩,⟨Z2676,(R Z6006 u68 68),Z2676,Z2676⟩,⟨Z3498,(R Z6862 u68 68),Z3498,Z3498⟩⟩,⟨⟨(R (R Z1301 u73 73) u81 81),Z4763,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨(R (R Z2133 u73 73) u97 97),Z5411,(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨(R u113 Z2930 113),(R Z6278 u75 75),(R u113 Z2930 113),(R u113 Z2930 113)⟩,⟨Z3706,(R Z7240 u74 74),Z3706,Z3706⟩⟩⟩,⟨⟨⟨Z379,Z3886,(R Z7493 u83 83),Z379⟩,⟨(R u32 Z1520 32),Z4971,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2338,Z5584,Z2338,Z2338⟩,⟨Z3145,Z6539,Z3145,Z3145⟩⟩,⟨⟨Z724,Z4267,Z7742,Z724⟩,⟨(R (R Z1737 u2 2) u50 50),Z5145,(R (R Z1737 u2 2) u50 50),(R (R Z1737 u2 2) u50 50)⟩,⟨(R u112 Z2479 112),Z5811,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3328,Z6700,Z3328,Z3328⟩⟩,⟨⟨(R u21 Z1104 21),Z4619,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R Z1973 u118 118),Z5286,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R (R Z2759 u50 50) u53 53),Z6058,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,⟨Z3533,Z6951,Z3533,Z3533⟩⟩,⟨⟨Z1342,Z4782,Z1342,Z1342⟩,⟨Z2167,Z5455,Z2167,Z2167⟩,⟨Z2978,Z6326,Z2978,Z2978⟩,⟨Z3760,(R (R Z7273 u74 74) u118 118),Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z531,Z4039,Z7544,Z531⟩,⟨(R u96 Z1560 96),Z5030,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2360 48),Z5679,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3176,Z6565,Z3176,Z3176⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4355,(R Z7761 u118 118),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u99 Z1808 99),Z5196,(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨(R u113 Z2550 113),Z5847,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3395,(R (R Z6772 u68 68) u75 75),Z3395,Z3395⟩⟩,⟨⟨(R (R (R Z1195 u71 71) u83 83) u85 85),Z4695,(R (R (R Z1195 u71 71) u83 83) u85 85),(R (R (R Z1195 u71 71) u83 83) u85 85)⟩,⟨Z2030,Z5310,Z2030,Z2030⟩,⟨Z2827,(R (R Z6182 u74 74) u83 83),Z2827,Z2827⟩,⟨Z3616,Z7013,Z3616,Z3616⟩⟩,⟨⟨(R Z1408 u83 83),Z4821,(R Z1408 u83 83),(R Z1408 u83 83)⟩,⟨Z2218,Z5484,Z2218,Z2218⟩,⟨Z2998,Z6374,Z2998,Z2998⟩,⟨Z3813,(R Z7343 u75 75),Z3813,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3854,(R Z7380 u75 75),(R (R Z165 u2 2) u3 3)⟩,⟨(R u96 Z1456 96),Z4903,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2275 112),Z5529,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3050,(R Z6426 u83 83),Z3050,Z3050⟩⟩,⟨⟨Z622,Z4143,(R Z7606 u83 83),Z622⟩,⟨(R u32 Z1628 32),Z5077,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2407 48),Z5738,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3235,Z6638,Z3235,Z3235⟩⟩,⟨⟨Z941,Z4471,(R Z7810 u118 118),Z941⟩,⟨(R (R Z1896 u5 5) u53 53),Z5235,(R (R Z1896 u5 5) u53 53),(R (R Z1896 u5 5) u53 53)⟩,⟨(R (R Z2651 u50 50) u51 51),Z5951,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3452,(R Z6841 u68 68),Z3452,Z3452⟩⟩,⟨⟨(R u96 Z1241 96),Z4747,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2076 112),Z5375,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2872,(R Z6238 u75 75),Z2872,Z2872⟩,⟨Z3670,(R Z7199 u74 74),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3872,Z7461,(R (R Z298 u66 66) u69 69)⟩,⟨Z1489,Z4935,Z1489,Z1489⟩,⟨Z2316,Z5565,Z2316,Z2316⟩,⟨Z3108,(R Z6514 u118 118),Z3108,Z3108⟩⟩,⟨⟨Z676,Z4215,Z7695,Z676⟩,⟨(R u96 Z1655 96),Z5124,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2457 48),Z5779,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z6676 u118 118),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R (R Z1039 u68 68) u83 83),Z4551,Z7828,(R (R Z1039 u68 68) u83 83)⟩,⟨Z1944,Z5259,Z1944,Z1944⟩,⟨Z2680,(R Z6014 u68 68),Z2680,Z2680⟩,⟨Z3505,(R Z6866 u68 68),Z3505,Z3505⟩⟩,⟨⟨(R (R Z1306 u73 73) u81 81),Z4767,(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨Z2139,Z5416,Z2139,Z2139⟩,⟨(R u113 Z2937 113),(R Z6290 u75 75),(R u113 Z2937 113),(R u113 Z2937 113)⟩,⟨Z3716,(R (R Z7252 u74 74) u118 118),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R (R Z404 u68 68) u71 71),Z3987,Z7515,(R (R Z404 u68 68) u71 71)⟩,⟨(R u32 Z1531 32),Z4980,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2342,Z5597,Z2342,Z2342⟩,⟨Z3151,Z6543,Z3151,Z3151⟩⟩,⟨⟨(R u7 Z739 7),Z4287,Z7746,(R u7 Z739 7)⟩,⟨Z1755,Z5160,Z1755,Z1755⟩,⟨(R u112 Z2483 112),Z5815,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3337,Z6712,Z3337,Z3337⟩⟩,⟨⟨(R Z1142 u85 85),Z4635,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1977,Z5290,Z1977,Z1977⟩,⟨Z2797,Z6076,Z2797,Z2797⟩,⟨Z3559,(R Z6964 u83 83),Z3559,Z3559⟩⟩,⟨⟨(R Z1357 u74 74),Z4800,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2179,Z5461,Z2179,Z2179⟩,⟨Z2985,Z6336,Z2985,Z2985⟩,⟨Z3764,(R (R Z7284 u74 74) u118 118),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R (R Z538 u3 3) u9 9),Z4059,Z7548,(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1575 32),Z5056,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2364 48),Z5695,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3184,Z6602,Z3184,Z3184⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4371,Z7765,(R u112 (R u96 Z819 96) 112)⟩,⟨(R u99 (R Z1812 u97 97) 99),Z5207,(R u99 (R Z1812 u97 97) 99),(R u99 (R Z1812 u97 97) 99)⟩,⟨(R u113 Z2557 113),Z5860,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3415,(R Z6786 u68 68),Z3415,Z3415⟩⟩,⟨⟨(R (R Z1199 u71 71) u83 83),Z4711,(R (R Z1199 u71 71) u83 83),(R (R Z1199 u71 71) u83 83)⟩,⟨(R u48 Z2039 48),Z5325,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2833,(R Z6196 u74 74),Z2833,Z2833⟩,⟨Z3620,Z7018,Z3620,Z3620⟩⟩,⟨⟨(R (R Z1412 u75 75) u83 83),Z4832,(R (R Z1412 u75 75) u83 83),(R (R Z1412 u75 75) u83 83)⟩,⟨(R u99 Z2229 99),Z5491,(R u99 Z2229 99),(R u99 Z2229 99)⟩,⟨Z3009,(R Z6382 u118 118),Z3009,Z3009⟩,⟨Z3821,(R Z7356 u75 75),Z3821,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨Z263,Z3858,(R (R Z7389 u75 75) u118 118),Z263⟩,⟨Z1472,Z4910,Z1472,Z1472⟩,⟨(R u112 Z2285 112),Z5537,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3066,(R Z6436 u83 83),Z3066,Z3066⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4167,(R Z7610 u83 83),(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1643 96),Z5091,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2411 48),Z5746,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3258,Z6652,Z3258,Z3258⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4491,Z7816,(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1905,Z5241,Z1905,Z1905⟩,⟨Z2665,(R Z5974 u68 68),Z2665,Z2665⟩,⟨Z3460,(R Z6846 u68 68),Z3460,Z3460⟩⟩,⟨⟨(R u96 Z1247 96),Z4753,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R (R Z2107 u9 9) u57 57),Z5389,(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨(R Z2888 u118 118),(R Z6254 u75 75),(R Z2888 u118 118),(R Z2888 u118 118)⟩,⟨Z3680,(R Z7208 u74 74),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u7 Z310 7),Z3878,Z7468,(R u7 Z310 7)⟩,⟨Z1511,Z4940,Z1511,Z1511⟩,⟨Z2327,Z5573,Z2327,Z2327⟩,⟨(R (R Z3130 u53 53) u57 57),Z6522,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z694,Z4231,Z7708,Z694⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5137,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u48 Z2471 48),Z5792,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3319,(R Z6684 u118 118),Z3319,Z3319⟩⟩,⟨⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z4571,(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨Z1951,Z5264,Z1951,Z1951⟩,⟨(R (R Z2731 u85 85) u118 118),(R Z6026 u68 68),(R (R Z2731 u85 85) u118 118),(R (R Z2731 u85 85) u118 118)⟩,⟨Z3515,(R Z6909 u74 74),Z3515,Z3515⟩⟩,⟨⟨Z1315,Z4771,Z1315,Z1315⟩,⟨Z2146,Z5429,Z2146,Z2146⟩,⟨Z2958,(R Z6300 u83 83),Z2958,Z2958⟩,⟨Z3733,(R Z7265 u74 74),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z475,Z4003,(R Z7526 u118 118),Z475⟩,⟨(R u32 Z1535 32),Z4988,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2346,Z5615,Z2346,Z2346⟩,⟨Z3155,(R Z6549 u118 118),Z3155,Z3155⟩⟩,⟨⟨Z766,Z4311,Z7750,Z766⟩,⟨(R (R Z1762 u66 66) u97 97),Z5183,(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57),Z5828,(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57),(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57)⟩,⟨Z3357,(R (R Z6750 u68 68) u74 74),Z3357,Z3357⟩⟩,⟨⟨(R (R Z1146 u85 85) u118 118),Z4659,(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,⟨(R Z1998 u35 35),Z5302,(R Z1998 u35 35),(R Z1998 u35 35)⟩,⟨(R (R Z2810 u51 51) u53 53),Z6088,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,⟨Z3566,(R Z6996 u118 118),Z3566,Z3566⟩⟩,⟨⟨Z1374,Z4806,Z1374,Z1374⟩,⟨(R Z2188 u74 74),Z5470,(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z2990,Z6346,Z2990,Z2990⟩,⟨Z3771,(R Z7300 u75 75),Z3771,Z3771⟩⟩⟩,⟨⟨⟨Z579,Z4075,(R Z7581 u83 83),Z579⟩,⟨(R u32 Z1581 32),Z5060,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2378 112),Z5706,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3207,(R Z6610 u118 118),Z3207,Z3207⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4387,Z7797,(R (R Z905 u17 17) u50 50)⟩,⟨(R Z1841 u35 35),Z5217,(R Z1841 u35 35),(R Z1841 u35 35)⟩,⟨(R u113 Z2603 113),Z5866,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3428,(R Z6798 u68 68),Z3428,Z3428⟩⟩,⟨⟨(R u32 Z1209 32),Z4727,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2047 48),Z5336,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2837,(R Z6208 u74 74),Z2837,Z2837⟩,⟨Z3637,(R (R Z7174 u74 74) u75 75),Z3637,Z3637⟩⟩,⟨⟨(R u32 Z1425 32),Z4857,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2243 48),Z5499,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R (R Z3023 u51 51) u57 57),Z6390,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,⟨Z3826,(R Z7360 u75 75),Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3862,Z7437,(R (R Z270 u2 2) u5 5)⟩,⟨Z1479,Z4923,Z1479,Z1479⟩,⟨Z2303,Z5547,Z2303,Z2303⟩,⟨Z3080,(R Z6446 u83 83),Z3080,Z3080⟩⟩,⟨⟨Z654,Z4183,(R Z7614 u83 83),Z654⟩,⟨(R u96 Z1647 96),Z5101,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2431 112),Z5751,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3262,Z6660,Z3262,Z3262⟩⟩,⟨⟨Z993,Z4507,Z7820,Z993⟩,⟨(R (R Z1920 u69 69) u97 97),Z5245,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨Z2672,(R Z5998 u68 68),Z2672,Z2672⟩,⟨Z3491,(R (R Z6858 u68 68) u118 118),Z3491,Z3491⟩⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z4757,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2112,Z5400,Z2112,Z2112⟩,⟨(R u113 Z2921 113),(R Z6270 u75 75),(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z3699,(R (R Z7217 u74 74) u83 83),Z3699,Z3699⟩⟩⟩,⟨⟨⟨Z353,Z3882,Z7473,Z353⟩,⟨(R Z1516 u85 85),Z4955,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2333,Z5579,Z2333,Z2333⟩,⟨Z3138,Z6530,Z3138,Z3138⟩⟩,⟨⟨(R Z719 u74 74),Z4247,Z7712,(R Z719 u74 74)⟩,⟨Z1723,Z5141,Z1723,Z1723⟩,⟨(R u112 Z2475 112),Z5803,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3324,Z6692,Z3324,Z3324⟩⟩,⟨⟨Z1095,Z4587,Z1095,Z1095⟩,⟨Z1959,Z5272,Z1959,Z1959⟩,⟨Z2754,Z6042,Z2754,Z2754⟩,⟨Z3522,Z6936,Z3522,Z3522⟩⟩,⟨⟨Z1329,Z4777,Z1329,Z1329⟩,⟨Z2159,Z5440,Z2159,Z2159⟩,⟨(R (R Z2967 u50 50) u57 57),Z6318,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩,⟨Z3741,(R Z7269 u74 74),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R (R Z484 u2 2) u9 9),Z4023,Z7540,(R (R Z484 u2 2) u9 9)⟩,⟨(R u96 Z1549 96),Z4999,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2350 48),Z5648,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3163,Z6556,Z3163,Z3163⟩⟩,⟨⟨(R Z774 u71 71),Z4331,Z7756,(R Z774 u71 71)⟩,⟨(R u99 (R u67 Z1798 67) 99),Z5190,(R u99 (R u67 Z1798 67) 99),(R u99 (R u67 Z1798 67) 99)⟩,⟨(R u113 Z2511 113),Z5834,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3385,(R (R Z6758 u68 68) u74 74),Z3385,Z3385⟩⟩,⟨⟨(R u21 (R u7 Z1160 7) 21),Z4679,(R u21 (R u7 Z1160 7) 21),(R u21 (R u7 Z1160 7) 21)⟩,⟨(R u99 Z2015 99),Z5306,(R u99 Z2015 99),(R u99 Z2015 99)⟩,⟨Z2818,(R (R Z6170 u74 74) u75 75),Z2818,Z2818⟩,⟨Z3596,Z7009,Z3596,Z3596⟩⟩,⟨⟨Z1380,Z4812,Z1380,Z1380⟩,⟨(R Z2210 u35 35),Z5477,(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨Z2994,Z6358,Z2994,Z2994⟩,⟨Z3794,(R (R Z7315 u75 75) u118 118),Z3794,Z3794⟩⟩⟩,⟨⟨⟨Z591,Z4107,(R Z7590 u83 83),Z591⟩,⟨(R u96 Z1601 96),Z5066,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2388 112),Z5721,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3222,Z6620,Z3222,Z3222⟩⟩,⟨⟨Z920,Z4403,Z7801,Z920⟩,⟨(R u99 Z1847 99),Z5224,(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨(R u113 (R u99 Z2615 99) 113),Z5872,(R u113 (R u99 Z2615 99) 113),(R u113 (R u99 Z2615 99) 113)⟩,⟨Z3436,(R (R Z6810 u68 68) u83 83),Z3436,Z3436⟩⟩,⟨⟨(R u32 Z1218 32),Z4735,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2061 112),Z5345,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2841,(R (R Z6216 u74 74) u118 118),Z2841,Z2841⟩,⟨Z3653,(R (R Z7181 u74 74) u75 75),Z3653,Z3653⟩⟩,⟨⟨(R u32 Z1432 32),Z4875,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2254 48),Z5504,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3035,Z6400,Z3035,Z3035⟩,⟨Z3830,(R (R Z7372 u75 75) u118 118),Z3830,Z3830⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32533 ok32533)
